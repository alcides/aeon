//! Render fully resolved inference conflicts. Diagnostics that still carry
//! inference-internal types remain structured errors until the caller can
//! resolve/render them; this never turns an error into success.
use crate::{
    elaboration_types::{InferError, TypeGraph, TypeId},
    inference_resolution::Conflict,
    location::Location,
    surface_ast::STerm,
    surface_pretty::{pretty_term, pretty_type},
};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct Diagnostic {
    pub message: String,
    pub loc: Location,
}
fn type_text(g: &TypeGraph, ty: TypeId) -> Option<String> {
    g.export_surface(ty).ok().map(|t| pretty_type(&t))
}
fn expression_text(t: &STerm) -> String {
    let text = pretty_term(t, false);
    if text.chars().count() > 120 {
        format!("{}...", text.chars().take(117).collect::<String>())
    } else {
        text
    }
}
fn conflict_text(g: &TypeGraph, c: &Conflict) -> Option<String> {
    let types = [
        type_text(g, c.requirements[0].0)?,
        type_text(g, c.requirements[1].0)?,
    ];
    let mut lines = vec![
        if let Some(parameter) = c.parameter.as_ref().filter(|s| !s.is_empty()) {
            let function = c
                .function
                .as_ref()
                .map(|f| format!(" in `{}`", expression_text(f)))
                .unwrap_or_default();
            format!(
                "Type parameter `{parameter}`{function} must be both {} and {}.",
                types[0], types[1]
            )
        } else {
            format!(
                "Conflicting type requirements: {} and {}.",
                types[0], types[1]
            )
        },
    ];
    for ((_, source), ty) in c.requirements.iter().zip(types) {
        if let Some(s) = source
            && let Location::File { file, start, .. } = &s.loc
            && start.line > 0
        {
            let filename = std::path::Path::new(file).file_name()?.to_str()?;
            lines.push(format!(
                "- {ty} required by `{}` at {filename}:{}:{}.",
                expression_text(&s.to_surface(g).ok()?),
                start.line,
                start.column
            ));
        } else {
            lines.push(format!(
                "- {ty} required by the surrounding type constraints."
            ));
        }
    }
    lines.push("A type parameter must have one consistent type within an application. Check the argument types, type annotations, and explicit type arguments.".into());
    Some(lines.join("\n"))
}
impl TypeGraph {
    pub fn render_inference_error(&self, error: &InferError) -> Option<Diagnostic> {
        match error {
            InferError::Subtyping {
                sub,
                sup,
                source,
                context,
            } => {
                let loc = source.as_ref().map(|s| s.loc.clone()).unwrap_or_else(|| {
                    Location::Synthesized {
                        reason: "type unification".into(),
                    }
                });
                let message = if let Some(c) = context {
                    conflict_text(self, c)?
                } else {
                    let expected = type_text(self, *sup)?;
                    let actual = type_text(self, *sub)?;
                    let where_ = if let Some(s) = source {
                        format!(" in `{}`", expression_text(&s.to_surface(self).ok()?))
                    } else {
                        String::new()
                    };
                    format!("Type mismatch{where_}: expected {expected}, got {actual}.")
                };
                Some(Diagnostic { message, loc })
            }
            InferError::Conflict {
                first,
                second,
                resolved,
                context,
                source,
            } => {
                let loc = if let Some(s) = source {
                    s.loc.clone()
                } else if matches!(self.node(*second).loc, Some(Location::File { .. })) {
                    self.node(*second).loc.clone()?
                } else {
                    self.node(*first).loc.clone()?
                };
                let message = if let Some(c) = context {
                    conflict_text(self, c)?
                } else {
                    let left = type_text(self, resolved[0])?;
                    let right = type_text(self, resolved[1])?;
                    let where_ = if let Some(s) = source {
                        format!(" in `{}`", expression_text(&s.to_surface(self).ok()?))
                    } else {
                        String::new()
                    };
                    format!(
                        "Conflicting types{where_}: {left} and {right}.\nAll uses of an inferred type must agree. Check the argument types, type annotations, and explicit type arguments."
                    )
                };
                Some(Diagnostic { message, loc })
            }
            _ => None,
        }
    }
}
