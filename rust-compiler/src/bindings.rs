//! Shared binder identities and persistent lexical scopes. Structural edits
//! affect the edited list only; edits of a shared binder are live across
//! captured child scopes. Index keys are immutable snapshots, not mutable
//! handles. The compiler's binding contexts are local to a compilation thread.
use crate::{
    ast::Liquid,
    kind::Kind,
    name::Name,
    persistent::{PersistentMap, PersistentSequence},
};
use std::{
    cell::{Cell, RefCell},
    rc::Rc,
};

thread_local! {
    static NAME_EPOCH: Cell<u64> = const { Cell::new(0) };
}
fn epoch() -> u64 {
    NAME_EPOCH.with(Cell::get)
}
fn invalidate() {
    NAME_EPOCH.with(|e| e.set(e.get().checked_add(1).expect("name epoch exhausted")));
}

/// A mutable name cell can be shared by independent binders. Its value is
/// never used as a mutable hash key.
#[derive(Clone, Debug)]
pub struct SharedName(Rc<RefCell<Name>>);
impl SharedName {
    pub fn new(name: Name) -> Self {
        Self(Rc::new(RefCell::new(name)))
    }
    pub fn value(&self) -> Name {
        self.0.borrow().clone()
    }
    pub fn rename(&self, name: Name) {
        *self.0.borrow_mut() = name;
        invalidate();
    }
    pub fn same_identity(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

#[derive(Clone, Debug)]
pub enum BinderData<T> {
    Variable(T),
    Uninterpreted(T),
    Refinement(T),
    Reflected {
        ty: T,
        params: Vec<SharedName>,
        body: Liquid,
    },
    TypeVariable(Kind),
    TypeConstructor {
        args: Vec<SharedName>,
        rforalls: Vec<(SharedName, T)>,
        linear: bool,
        arg_kinds: Vec<Kind>,
        is_typeclass: bool,
    },
}
impl<T> BinderData<T> {
    fn lookup_type(&self) -> Option<&T> {
        match self {
            Self::Variable(t) | Self::Uninterpreted(t) | Self::Reflected { ty: t, .. } => Some(t),
            _ => None,
        }
    }
    fn elab_type(&self) -> Option<&T> {
        match self {
            Self::Variable(t) | Self::Uninterpreted(t) => Some(t),
            _ => None,
        }
    }
}
#[derive(Clone, Debug)]
struct BinderValue<T> {
    name: SharedName,
    data: BinderData<T>,
}

#[derive(Clone, Debug)]
pub struct Binder<T>(Rc<RefCell<BinderValue<T>>>);
impl<T> Binder<T> {
    pub fn new(name: SharedName, data: BinderData<T>) -> Self {
        Self(Rc::new(RefCell::new(BinderValue { name, data })))
    }
    pub fn name(&self) -> SharedName {
        self.0.borrow().name.clone()
    }
    /// Replacing the binder's name does not mutate the previously shared name.
    pub fn replace_name(&self, name: SharedName) {
        self.0.borrow_mut().name = name;
        invalidate();
    }
    pub fn same_identity(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
    pub fn replace_type(&self, ty: T) -> bool {
        let mut b = self.0.borrow_mut();
        match &mut b.data {
            BinderData::Variable(t)
            | BinderData::Uninterpreted(t)
            | BinderData::Refinement(t)
            | BinderData::Reflected { ty: t, .. } => {
                *t = ty;
                true
            }
            _ => false,
        }
    }
}
impl<T: Clone> Binder<T> {
    pub fn data(&self) -> BinderData<T> {
        self.0.borrow().data.clone()
    }
    fn ty(&self) -> Option<T> {
        self.0.borrow().data.lookup_type().cloned()
    }
}

/// A caller-owned raw entries list, like a source root list. A scope extension
/// captures its structure while sharing the actual binder objects.
#[derive(Clone, Debug)]
pub struct RawEntries<T>(Rc<RefCell<Vec<Binder<T>>>>);
impl<T> RawEntries<T> {
    pub fn new(entries: Vec<Binder<T>>) -> Self {
        Self(Rc::new(RefCell::new(entries)))
    }
    pub fn edit(&self, f: impl FnOnce(&mut Vec<Binder<T>>)) {
        f(&mut self.0.borrow_mut());
    }
}
#[derive(Clone, Debug)]
struct Index<T> {
    epoch: u64,
    length: usize,
    entries: PersistentMap<Name, Binder<T>>,
}
enum Entries<T> {
    Raw(RawEntries<T>),
    Snapshot(PersistentSequence<Binder<T>>),
}
pub struct Scope<T> {
    entries: Entries<T>,
    index: RefCell<Option<Index<T>>>,
}
impl<T: Clone> Scope<T> {
    pub fn from_raw(entries: RawEntries<T>) -> Self {
        Self {
            entries: Entries::Raw(entries),
            index: RefCell::new(None),
        }
    }
    pub fn new(entries: Vec<Binder<T>>) -> Self {
        Self::from_raw(RawEntries::new(entries))
    }
    pub fn entries(&self) -> Vec<Binder<T>> {
        match &self.entries {
            Entries::Raw(list) => list.0.borrow().clone(),
            Entries::Snapshot(list) => list.iter().cloned().collect(),
        }
    }
    /// Edit this scope's structure without affecting already captured children.
    pub fn edit_entries(&mut self, f: impl FnOnce(&mut Vec<Binder<T>>)) {
        if let Entries::Snapshot(list) = &self.entries {
            self.entries = Entries::Raw(RawEntries::new(list.iter().cloned().collect()));
        }
        let Entries::Raw(raw) = &self.entries else {
            unreachable!("materialized entries")
        };
        raw.edit(f);
        *self.index.borrow_mut() = None;
    }
    pub fn snapshot(&self) -> Self {
        let snapshot = match &self.entries {
            Entries::Raw(raw) => raw
                .0
                .borrow()
                .iter()
                .cloned()
                .collect::<PersistentSequence<_>>(),
            Entries::Snapshot(list) => list.clone(),
        };
        Self {
            entries: Entries::Snapshot(snapshot),
            index: RefCell::new(None),
        }
    }
    pub fn with_binding(&self, binder: Binder<T>) -> Self {
        let (snapshot, index) = match &self.entries {
            Entries::Raw(raw) => (
                raw.0
                    .borrow()
                    .iter()
                    .cloned()
                    .collect::<PersistentSequence<_>>()
                    .append(binder),
                None,
            ),
            Entries::Snapshot(list) => (list.append(binder), self.index.borrow().clone()),
        };
        Self {
            entries: Entries::Snapshot(snapshot),
            index: RefCell::new(index),
        }
    }
    /// Core type_of: first exact name match; refinements are not executable
    /// bindings. Index only the missing suffix and avoid work on prefix hits.
    pub fn type_of(&self, name: &Name) -> Option<T> {
        let Entries::Snapshot(list) = &self.entries else {
            return self
                .entries()
                .iter()
                .find_map(|b| (b.name().value() == *name).then(|| b.ty()).flatten());
        };
        let mut cache = self.index.borrow_mut();
        let now = epoch();
        if cache.as_ref().is_none_or(|i| i.epoch != now) {
            *cache = Some(Index {
                epoch: now,
                length: 0,
                entries: PersistentMap::default(),
            });
        }
        let index = cache.as_mut().expect("index initialized");
        if let Some(b) = index.entries.get(name) {
            return b.ty();
        }
        if index.length < list.len() {
            for b in list.iter().skip(index.length) {
                if b.0.borrow().data.lookup_type().is_some() {
                    let key = b.name().value();
                    if !index.entries.contains_key(&key) {
                        index.entries = index.entries.set(key, b.clone());
                    }
                }
            }
            index.length = list.len();
        }
        index.entries.get(name).and_then(Binder::ty)
    }
    /// Elaboration type_of intentionally differs: newest *text* match.
    pub fn elab_type_of(&self, name: &Name) -> Option<T> {
        self.entries().iter().rev().find_map(|b| {
            let b = b.0.borrow();
            (b.name.value().pretty() == name.pretty())
                .then(|| b.data.elab_type().cloned())
                .flatten()
        })
    }
    pub fn resolve_method(&self, method: &str, type_name: &str) -> Option<SharedName> {
        let dotted = format!("{type_name}.{method}");
        let underscored = format!("{type_name}_{method}");
        self.entries().iter().rev().find_map(|b| {
            let b = b.0.borrow();
            let n = b.name.value();
            (b.data.elab_type().is_some() && (n.pretty() == dotted || n.pretty() == underscored))
                .then(|| b.name.clone())
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    fn binder(n: &str, id: i32, ty: &str) -> Binder<String> {
        Binder::new(
            SharedName::new(Name::new(n, id)),
            BinderData::Variable(ty.into()),
        )
    }
    #[test]
    fn shared_names_and_live_types_invalidate_stale_positive_lookups() {
        let first = binder("old", 1, "Int");
        let second = binder("new", 2, "Bool");
        let parent =
            Scope::new(vec![first.clone(), second.clone()]).with_binding(binder("a", -1, "Int"));
        let child = parent.with_binding(binder("b", -1, "Int"));
        let key = Name::new("new", 2);
        assert_eq!(parent.type_of(&key).as_deref(), Some("Bool"));
        assert_eq!(child.type_of(&key).as_deref(), Some("Bool"));
        first.replace_name(SharedName::new(key.clone()));
        assert_eq!(parent.type_of(&key).as_deref(), Some("Int"));
        assert_eq!(child.type_of(&key).as_deref(), Some("Int"));
        first.name().rename(Name::new("renamed", 3));
        assert_eq!(child.type_of(&key).as_deref(), Some("Bool"));
        let renamed = Name::new("renamed", 3);
        assert_eq!(child.type_of(&renamed).as_deref(), Some("Int"));
        assert_eq!(child.type_of(&Name::new("old", 1)), None);
        first.replace_type("Float".into());
        assert_eq!(child.type_of(&renamed).as_deref(), Some("Float"));
    }

    #[test]
    fn structure_snapshots_and_elaboration_shadowing() {
        let x = binder("x", -1, "Int");
        let raw = RawEntries::new(vec![x]);
        let root = Scope::from_raw(raw.clone());
        let mut child = root.with_binding(binder("y", -1, "Int"));
        let key = Name::unresolved("x");
        assert_eq!(child.type_of(&key).as_deref(), Some("Int"));
        raw.edit(|ls| ls.insert(0, binder("x", -1, "Bool")));
        assert_eq!(root.type_of(&key).as_deref(), Some("Bool"));
        assert_eq!(root.elab_type_of(&key).as_deref(), Some("Int"));
        assert_eq!(child.type_of(&key).as_deref(), Some("Int"));
        let grandchild = child.with_binding(binder("z", -1, "Bool"));
        child.edit_entries(Vec::clear);
        assert_eq!(child.type_of(&key), None);
        assert_eq!(grandchild.type_of(&key).as_deref(), Some("Int"));
    }
}
