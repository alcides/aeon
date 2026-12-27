//! Test-only recording of name-sharing paths. Compare allocation partitions,
//! not addresses or just the serialized Name values.
use aeon_compiler::{name::Name, surface_ast::*};
use num_bigint::BigInt;

pub struct Graph<'a> {
    from: &'a BigInt,
    to: &'a BigInt,
    groups: Vec<(Name, Vec<String>)>,
    path: String,
}
impl<'a> Graph<'a> {
    pub fn new(from: &'a BigInt, to: &'a BigInt) -> Self {
        Self {
            from,
            to,
            groups: Vec::new(),
            path: String::new(),
        }
    }
    pub fn finish(self) -> Vec<Vec<String>> {
        let mut groups: Vec<_> = self
            .groups
            .into_iter()
            .map(|(_, mut paths)| {
                paths.sort();
                paths
            })
            .collect();
        groups.sort();
        groups
    }
    fn at(&mut self, field: &str, value: &impl Names) {
        let len = self.path.len();
        self.path.push('/');
        self.path.push_str(field);
        value.names(self);
        self.path.truncate(len);
    }
    fn name(&mut self, value: &Name) {
        if value.id() <= self.from || value.id() > self.to {
            return;
        }
        if let Some((_, paths)) = self.groups.iter_mut().find(|(n, _)| n.same_identity(value)) {
            paths.push(self.path.clone());
        } else {
            self.groups.push((value.clone(), vec![self.path.clone()]));
        }
    }
}
pub trait Names {
    fn names(&self, g: &mut Graph<'_>);
}
impl Names for Name {
    fn names(&self, g: &mut Graph<'_>) {
        g.name(self);
    }
}
impl<T: Names> Names for Vec<T> {
    fn names(&self, g: &mut Graph<'_>) {
        for (i, v) in self.iter().enumerate() {
            g.at(&i.to_string(), v);
        }
    }
}
impl<T: Names> Names for Option<T> {
    fn names(&self, g: &mut Graph<'_>) {
        if let Some(v) = self {
            v.names(g);
        }
    }
}
impl<A: Names, B: Names> Names for (A, B) {
    fn names(&self, g: &mut Graph<'_>) {
        g.at("0", &self.0);
        g.at("1", &self.1);
    }
}
impl Names for aeon_compiler::kind::Kind {
    fn names(&self, _: &mut Graph<'_>) {}
}

macro_rules! fields {
    ($g:ident; $($n:ident),* $(,)?) => {{ $( $g.at(stringify!($n), $n); )* }};
}
macro_rules! strukt {
    ($t:ty; $($field:ident),* $(,)?) => {
        impl Names for $t { fn names(&self,g:&mut Graph<'_>) { $(g.at(stringify!($field),&self.$field);)* } }
    };
}
impl Names for SType {
    fn names(&self, g: &mut Graph<'_>) {
        use STypeNode::*;
        match &*self.node {
            STypeVar { name } => fields!(g;name),
            STypeConstructor {
                name,
                args,
                refinements,
            } => fields!(g;name,args,refinements),
            SRefinedType {
                name,
                ty,
                refinement,
            } => {
                fields!(g;name,refinement);
                g.at("type", ty);
            }
            SAbstractionType {
                var_name,
                var_type,
                ty,
                ..
            } => {
                fields!(g;var_name,var_type);
                g.at("type", ty);
            }
            STypePolymorphism { name, body, .. } => fields!(g;name,body),
            SRefinementPolymorphism { name, sort, body } => fields!(g;name,sort,body),
        }
    }
}
impl Names for STerm {
    fn names(&self, g: &mut Graph<'_>) {
        use STermNode::*;
        match &*self.node {
            SLiteral { ty, .. } => g.at("type", ty),
            SVar { name }
            | SQualifiedVar { name, .. }
            | SHole { name }
            | SImplicitRefinementHole { name } => fields!(g;name),
            SMethodSelector { method } => fields!(g;method),
            SAnonConstructor { .. } | SBy { .. } => (),
            SAnnotation { expr, ty } => {
                fields!(g;expr);
                g.at("type", ty);
            }
            SInstanceHole { class_type } => fields!(g;class_type),
            SInduction {
                scrutinee,
                branches,
            } => fields!(g;scrutinee,branches),
            SApplication { fun, arg } => fields!(g;fun,arg),
            SAbstraction { var_name, body } => fields!(g;var_name,body),
            SLet {
                var_name,
                var_value,
                body,
                ..
            } => fields!(g;var_name,var_value,body),
            SRec {
                var_name,
                var_value,
                var_type,
                body,
                decreasing_by,
                companions,
                ..
            } => fields!(g;var_name,var_value,var_type,body,decreasing_by,companions),
            SIf {
                cond,
                then,
                otherwise,
            } => fields!(g;cond,then,otherwise),
            SMatch {
                scrutinee,
                branches,
            } => fields!(g;scrutinee,branches),
            STypeAbstraction { name, body, .. } => fields!(g;name,body),
            SRefinementAbstraction { name, sort, body } => fields!(g;name,sort,body),
            STypeApplication { body, ty } => {
                fields!(g;body);
                g.at("type", ty);
            }
            SRefinementApplication { body, refinement } => fields!(g;body,refinement),
        }
    }
}
strukt!(SMatchBranch;constructor,binders,body);
strukt!(TypeDecl;name,args,rforalls);
strukt!(InductiveDecl;name,args,rforalls,constructors,measures);
strukt!(Decorator;name,macro_args,named_args);
impl Names for Definition {
    fn names(&self, g: &mut Graph<'_>) {
        g.at("type", &self.ty);
        g.at("name", &self.name);
        g.at("foralls", &self.foralls);
        g.at("args", &self.args);
        g.at("body", &self.body);
        g.at("decorators", &self.decorators);
        g.at("rforalls", &self.rforalls);
        g.at("decreasing_by", &self.decreasing_by);
    }
}
impl Names for ClassMethod {
    fn names(&self, g: &mut Graph<'_>) {
        g.at("type", &self.ty);
        g.at("name", &self.name);
        g.at("args", &self.args);
        g.at("default", &self.default);
    }
}
strukt!(ClassDecl;name,type_params,supers,methods);
strukt!(InstanceMethod;name,args,body);
strukt!(InstanceDecl;class_name,type_args,constraints,methods,name);
strukt!(Program;type_decls,inductive_decls,definitions,class_decls,instance_decls);
pub fn encode(value: &impl Names, from: &BigInt, to: &BigInt) -> Vec<Vec<String>> {
    let mut g = Graph::new(from, to);
    value.names(&mut g);
    g.finish()
}
