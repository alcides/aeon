//! Source synthesis/scope.py: lexical grammar scope preprocessing only.
//! The program, original verifier and runtime environment remain untouched.
use crate::{
    ast::Type,
    bindings::BinderData,
    core_typing::TypingContext,
    decorators::{GoalKind, Metadata},
    name::Name,
};
use std::collections::BTreeSet;

pub const SYNTHESIS_EXCLUDED_NAMES: &[&str] =
    &["native", "native_import", "print", "$", "__index__"];

fn value_binder(data: &BinderData<Type>) -> bool {
    matches!(
        data,
        BinderData::Variable(_) | BinderData::Uninterpreted(_) | BinderData::Reflected { .. }
    )
}

/// Sorted name set, not metadata order nor bound identifiers. Size objectives
/// refer to the original user definition and must not hide that binding.
pub fn fitness_relevant_names(metadata: &Metadata) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for (_, entry) in &metadata.functions {
        for goal in entry.goals.iter().flatten() {
            if goal.kind != GoalKind::Size {
                names.insert(goal.function.pretty().to_owned());
            }
        }
        for example in entry.examples.iter().flatten() {
            names.insert(example.function.pretty().to_owned());
        }
        if let Some(cluster) = &entry.cluster {
            names.insert(cluster.pretty().to_owned());
        }
    }
    names
}
pub fn shadow_fitness_helpers(ctx: &TypingContext, metadata: &Metadata) -> TypingContext {
    let hidden = fitness_relevant_names(metadata);
    if hidden.is_empty() {
        return ctx.snapshot();
    }
    let present: BTreeSet<String> = ctx
        .scope
        .entries()
        .iter()
        .filter_map(|entry| {
            let n = entry.name().value();
            (value_binder(&entry.data()) && hidden.contains(n.pretty()))
                .then(|| n.pretty().to_owned())
        })
        .collect();
    let mut result = ctx.snapshot();
    for name in present {
        result = result.with_var(Name::new(&name, 0), Type::builtin("Unit"));
    }
    result
}
pub fn without_excluded_names(ctx: &TypingContext) -> TypingContext {
    let mut filtered = ctx.scope.entries();
    let original_len = filtered.len();
    filtered.retain(|entry| {
        !(value_binder(&entry.data())
            && SYNTHESIS_EXCLUDED_NAMES.contains(&entry.name().value().pretty()))
    });
    if filtered.len() == original_len {
        ctx.snapshot()
    } else {
        ctx.with_scope_entries(filtered)
    }
}
pub fn prepare_scope(ctx: &TypingContext, metadata: &Metadata) -> TypingContext {
    without_excluded_names(&shadow_fitness_helpers(ctx, metadata))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::DecimalInt,
        decorators::{Goal, GoalLength},
    };
    #[test]
    fn unchanged_scope_keeps_cache_identity() {
        let ctx = TypingContext::new(vec![]);
        let prepared = prepare_scope(&ctx, &Metadata::default());
        assert!(ctx.identity().ptr_eq(&prepared.identity()));
        let extended = ctx.with_var(Name::new("print", 42), Type::builtin("Int"));
        let filtered = prepare_scope(&extended, &Metadata::default());
        assert!(!extended.identity().ptr_eq(&filtered.identity()));
        assert!(filtered.concrete_vars().is_empty());
    }
    #[test]
    fn size_and_value_categories_respect_source_scope() {
        let hidden = Name::new("hidden", 11);
        let size = Name::new("size", 12);
        let print = Name::new("print", 13);
        let logical = Name::new("print", 14);
        let int = Type::builtin("Int");
        let ctx = TypingContext::new(vec![])
            .with_var(hidden.clone(), int.clone())
            .with_var(size.clone(), int.clone())
            .with_var(print.clone(), int.clone())
            .with_binding(logical.clone(), BinderData::Refinement(int.clone()));
        let mut metadata = Metadata::default();
        metadata.entry(&size).goals = Some(vec![
            Goal {
                minimize: true,
                length: GoalLength::Integer(DecimalInt(1.into())),
                function: hidden.clone(),
                kind: GoalKind::Expression,
            },
            Goal {
                minimize: true,
                length: GoalLength::Integer(DecimalInt(1.into())),
                function: size.clone(),
                kind: GoalKind::Size,
            },
        ]);
        let original = ctx.concrete_vars();
        let prepared = prepare_scope(&ctx, &metadata);
        assert_eq!(ctx.concrete_vars(), original);
        assert_eq!(prepared.scope.type_of(&hidden), Some(int.clone()));
        assert!(
            prepared
                .concrete_vars()
                .contains(&(Name::new("hidden", 0), Type::builtin("Unit")))
        );
        assert!(prepared.concrete_vars().contains(&(size, int)));
        assert!(prepared.scope.type_of(&print).is_none());
        assert!(
            prepared
                .scope
                .entries()
                .iter()
                .any(|e| e.name().value() == logical
                    && matches!(e.data(), BinderData::Refinement(_)))
        );
    }
}
