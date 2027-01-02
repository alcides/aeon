use aeon_compiler::{
    ast::Liquid, location::Location, name::FreshCounter, vc_display as d, vcs::Constraint,
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Expr {
        expr: Liquid,
    },
    Prepare {
        vc: Constraint,
        preserve: bool,
    },
    Render {
        vc: Constraint,
    },
    Pretty {
        vc: Constraint,
        preserve: bool,
    },
    Steps {
        vc: Constraint,
        max_steps: usize,
    },
    Excerpt {
        location: Location,
        source: String,
        filename: String,
    },
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    let result = match req {
        Request::Expr { expr } => {
            d::simplify_expr(&expr).map(|e| json!({"expr":e,"text":e.to_string()}))
        }
        Request::Prepare { vc, preserve } => d::prepare_vc_for_display(&vc, preserve, &mut fresh)
            .map(|c| json!({"vc":c,"goal":d::constraint_goal(&c)})),
        Request::Render { vc } => {
            d::render_constraint_for_display(&vc, &mut fresh).map(|text| json!({"text":text}))
        }
        Request::Pretty { vc, preserve } => {
            d::pretty_print_constraint(&vc, preserve, &mut fresh).map(|text| json!({"text":text}))
        }
        Request::Steps { vc, max_steps } => d::vc_simplification_steps(&vc, max_steps, &mut fresh)
            .map(|steps| json!({"steps":steps})),
        Request::Excerpt {
            location,
            source,
            filename,
        } => {
            let excerpt = d::source_excerpt(&location, &source, &filename);
            return json!({"excerpt":excerpt,"short":excerpt.as_deref().map(d::shorten_excerpt),"repr":d::location_repr(&location)});
        }
    };
    match result {
        Ok(value) => json!({"value":value,"fresh":fresh.count().to_string()}),
        Err(e) => {
            json!({"error":match e {d::DisplayError::MalformedApplication=>"IndexError",d::DisplayError::ResourceLimit=>"ResourceLimit",_=>"AssertionError"},"fresh":fresh.count().to_string()})
        }
    }
}
