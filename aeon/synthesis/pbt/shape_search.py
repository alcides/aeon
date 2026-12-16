"""Experimental PBT policies over the same typed constructor grammar.

Search only chooses constructors. Keep scalar siblings symbolic and solve
them together after filling structural holes. TypeSampler checks every
returned term against its complete target and the executable context.
"""

from collections import deque
from dataclasses import replace
from random import Random

from aeon.core.terms import Application, Literal, Var
from aeon.core.liquid import LiquidApp, LiquidLiteralInt, LiquidVar
from aeon.core.types import RefinedType, t_int
from aeon.synthesis.constructors import is_constructor_term
from aeon.synthesis.modules.tdsyn.smt_solve import all_leaf_holes, solve_literals
from aeon.synthesis.modules.tdsyn.synthesizer import TDSynSynthesizer, _select_hole
from aeon.synthesis.modules.tdsyn.worklist import substitute_holes_map, term_at


class Grammar:
    def __init__(self, initial, skip, seed, limit):
        self.initial = initial
        self.skip = skip
        self.seed = seed
        self.rng = Random(seed)
        self.limit = limit
        self.engine = TDSynSynthesizer("enumerative", seed)
        self.edges = {}
        self.solutions = {}

    def expand(self, state):
        # Edges retain all child objects for the lifetime of this sampler.
        if id(state) not in self.edges:
            if len(self.edges) >= 2048:
                return []
            hole = _select_hole(state.holes)
            self.edges[id(state)] = list(
                self.engine._iter_expansions(state, hole, self.skip, self.limit, constructors_only=True)
            )
        return self.edges[id(state)]

    def solve(self, state):
        if id(state) not in self.solutions:
            models = solve_literals(state.holes) if state.holes else [{}]
            terms = [substitute_holes_map(state.term, m) for m in models]
            self.solutions[id(state)] = [t for t in terms if replace(state, term=t, holes=[]).qtt_feasible()]
        return self.solutions[id(state)]


def diverse(g):
    """Emit one model per unseen shape before reusing a shape in each batch."""
    todo = deque([g.initial])
    pending = []
    visited = 0
    while todo:
        state = todo.popleft()
        if all_leaf_holes(state.holes):
            visited += 1
            terms = list(g.solve(state))
            if terms:
                g.rng.shuffle(terms)
                yield terms[0]
                pending.append(terms[1:])
        else:
            children = list(g.expand(state))
            g.rng.shuffle(children)
            todo.extend(children)
        if not todo or len(pending) >= 8 or visited >= 64:
            while any(pending):
                for rest in pending:
                    if rest:
                        yield rest.pop()
            pending = []
            visited = 0


def genetic(g):
    """Evolve codons selecting feasible productions, rewarding new shapes."""
    from aeon.synthesis.modules import genetic_programming as gp

    rng = g.rng
    size = 8
    genomes = [gp._random_genome(rng, 2 * g.limit + 1) for _ in range(size)]
    found = set()
    batches = []
    for generation in range(32):
        population = []
        for genome in genomes:
            state = g.initial
            for i in range(128):
                if all_leaf_holes(state.holes):
                    break
                options = g.expand(state)
                if not options:
                    break
                state = options[genome[i % len(genome)] % len(options)]
            terms = g.solve(state) if all_leaf_holes(state.holes) else []
            novel = bool(terms) and id(state) not in found
            score = 2 if novel else int(bool(terms))
            population.append(gp.Individual(genome, fitness=[float(score)], valid=bool(terms)))
            if novel:
                found.add(id(state))
                batches.append(terms)
        # Breed before returning the first population so small PBT requests
        # can exercise crossover and mutation too.
        if generation:
            for batch in reversed(batches):
                yield from batch
            batches.clear()
            if all_leaf_holes(g.initial.holes) or (len(g.edges) == 1 and len(g.expand(g.initial)) == 1 and found):
                return
        genomes = []
        for _ in range(size // 2):
            a, b = (gp.tournament_select(rng, population, 3, [False]).genome for _ in range(2))
            for child in gp.one_point_crossover(rng, a, b):
                genomes.append(gp.mutate(rng, child, 0.2, 1))


def mcts(g):
    """Use Aeon's UCT search with default guidance and a novelty oracle."""
    from aeon.synthesis.modules.rl_mcts.search import search, SearchConfig
    from aeon.synthesis.modules.rl_mcts.features import syntax

    seen = set()
    for iteration in range(64):
        result = search(
            g.initial,
            syntax(g.initial.expected_type),
            lambda p: syntax(p.term),
            lambda p: sum(not all_leaf_holes([h]) for h in p.holes),
            g.expand,
            lambda p: id(p) not in seen and bool(g.solve(p)),
            config=SearchConfig(big_steps=1, rollouts=4096, max_nodes=4096),
            seed=g.seed + iteration,
        )
        if result.solution is None:
            return
        state = result.solution.state
        seen.add(id(state))
        yield from g.solve(state)


def tag(ty):
    """Recognize a unary measure fixed to an integer, ignoring binder IDs."""
    if isinstance(ty, RefinedType):
        match ty.refinement:
            case LiquidApp(op, [LiquidApp(measure, [LiquidVar(v)]), LiquidLiteralInt(value)]) if (
                op.name == "==" and v == ty.name
            ):
                return measure, value
    return None


def automaton(g, fun_name):
    """Build a bottom-up automaton over symbolic constructor skeletons."""
    from aeon.synthesis.modules.fta.synthesizer import FTASynthesizer
    from aeon.synthesis.modules.symetric.synthesizer import base_key, _peel

    fta = FTASynthesizer(seed=g.seed, enable_if=False, combo_cap=512)
    builders, atoms = fta._collect(g.initial.context, set(), fun_name)
    goal = base_key(g.initial.expected_type)
    bank = {k: [a for a in values if is_constructor_term(a) and not g.skip(a.name)] for k, values in atoms.items()}
    # A placeholder records the position of a symbolic field. It is never
    # evaluated or used as a model for the scalar.
    for key in ("Int", "Bool", "Float", "String"):
        bank[key] = [Literal(0, t_int)]
    components = [
        c
        for values in builders.values()
        for c in values
        if not c.type_apps and is_constructor_term(Var(c.name)) and not g.skip(c.name)
    ]
    # Prune incompatible transitions before they consume the finite bank.
    signatures = {name: _peel(ty) for name, ty in g.initial.context.concrete_vars() if is_constructor_term(Var(name))}

    def compatible(template):
        args = []
        while isinstance(template, Application):
            args.append(template.arg)
            template = template.fun
        for expected, arg in zip(signatures[template.name][0], reversed(args)):
            if not isinstance(head(arg), Var):
                continue
            actual = signatures[head(arg).name][1]
            a, b = tag(expected), tag(actual)
            if a and b and a[0] == b[0] and a[1] != b[1]:
                return False
        return True

    seen = {t for terms in bank.values() for t in terms}
    costs = {t: 0 for t in seen}

    def instantiate(template):
        state = g.initial
        while not all_leaf_holes(state.holes):
            path = _select_hole(state.holes).path
            desired = head(term_at(template, path))
            state = next((x for x in g.expand(state) if head(term_at(x.term, path)) == desired), None)
            if state is None:
                return
        yield from g.solve(state)

    def head(term):
        while isinstance(term, Application):
            term = term.fun
        return term

    for template in bank.get(goal, []):
        yield from instantiate(template)
    for _ in range(g.limit):
        added = []
        for c in components:
            for template in fta._combos(c, bank, float("inf"), g.rng):
                if template in seen or not compatible(template):
                    continue
                cur = template
                cost = 1
                while isinstance(cur, Application):
                    cost += costs[cur.arg]
                    cur = cur.fun
                if cost > g.limit:
                    continue
                seen.add(template)
                costs[template] = cost
                added.append((c.ret_key, template))
                if c.ret_key == goal:
                    yield from instantiate(template)
        if not added:
            return
        for key, template in added:
            pool = bank.setdefault(key, [])
            if len(pool) < fta.max_bank:
                pool.append(template)


def candidates(backend, initial, skip, seed, limit, fun_name):
    if not initial.qtt_feasible():
        return
    if all_leaf_holes(initial.holes):
        yield from TDSynSynthesizer("enumerative", seed).iter_input_candidates(
            initial.context, initial.expected_type, skip, limit, initial=initial
        )
        return
    g = Grammar(initial, skip, seed, limit)
    if backend == "pbt_fta":
        stream = automaton(g, fun_name)
    else:
        stream = {"pbt_gp": genetic, "pbt_mcts": mcts, "tdsyn_diverse": diverse}[backend](g)
    seen = set()
    for term in stream:
        if term not in seen:
            seen.add(term)
            yield term
