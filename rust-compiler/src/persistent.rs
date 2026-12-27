//! Insertion-ordered persistent collections. Structure is shared; values are
//! cloned according to the caller's ownership choice (Arc for shared objects).
use std::collections::hash_map::RandomState;
use std::{
    array,
    collections::HashMap,
    hash::{BuildHasher, Hash},
    sync::Arc,
};

const CHUNK: usize = 32;

#[derive(Clone, Debug)]
pub struct PersistentSequence<T> {
    blocks: Arc<Vec<Arc<Vec<T>>>>,
    tail: Vec<T>,
    len: usize,
}
impl<T> Default for PersistentSequence<T> {
    fn default() -> Self {
        Self {
            blocks: Arc::new(Vec::new()),
            tail: Vec::new(),
            len: 0,
        }
    }
}
impl<T: Clone> PersistentSequence<T> {
    #[must_use]
    pub fn append(&self, value: T) -> Self {
        let mut tail = self.tail.clone();
        tail.push(value);
        let blocks = if tail.len() == CHUNK {
            let mut blocks = (*self.blocks).clone();
            blocks.push(Arc::new(std::mem::take(&mut tail)));
            Arc::new(blocks)
        } else {
            Arc::clone(&self.blocks)
        };
        Self {
            blocks,
            tail,
            len: self.len + 1,
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.blocks
            .iter()
            .flat_map(|b| b.iter())
            .chain(self.tail.iter())
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}
impl<T: Clone> FromIterator<T> for PersistentSequence<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut blocks = Vec::new();
        let mut tail = Vec::new();
        let mut len = 0;
        for value in iter {
            len += 1;
            tail.push(value);
            if tail.len() == CHUNK {
                blocks.push(Arc::new(std::mem::take(&mut tail)));
            }
        }
        Self {
            blocks: Arc::new(blocks),
            tail,
            len,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PersistentMap<K, V> {
    buckets: [Arc<HashMap<K, V>>; CHUNK],
    keys: PersistentSequence<K>,
    bucketer: RandomState,
}
impl<K: Eq + Hash + Clone, V: Clone> Default for PersistentMap<K, V> {
    fn default() -> Self {
        Self {
            buckets: array::from_fn(|_| Arc::new(HashMap::new())),
            keys: PersistentSequence::default(),
            bucketer: RandomState::new(),
        }
    }
}
impl<K: Eq + Hash + Clone, V: Clone> PersistentMap<K, V> {
    fn bucket(&self, key: &K) -> usize {
        (self.bucketer.hash_one(key) % CHUNK as u64) as usize
    }
    #[must_use]
    pub fn set(&self, key: K, value: V) -> Self {
        let i = self.bucket(&key);
        let mut buckets = self.buckets.clone();
        let mut bucket = (*buckets[i]).clone();
        let keys = if bucket.contains_key(&key) {
            self.keys.clone()
        } else {
            self.keys.append(key.clone())
        };
        bucket.insert(key, value);
        buckets[i] = Arc::new(bucket);
        Self {
            buckets,
            keys,
            bucketer: self.bucketer.clone(),
        }
    }
    pub fn get(&self, key: &K) -> Option<&V> {
        self.buckets[self.bucket(key)].get(key)
    }
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.keys.iter()
    }
    pub fn len(&self) -> usize {
        self.keys.len()
    }
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }
}
impl<K: Eq + Hash + Clone, V: Clone> FromIterator<(K, V)> for PersistentMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut map = Self::default();
        let mut keys = Vec::new();
        for (key, value) in iter {
            let i = map.bucket(&key);
            let bucket = Arc::make_mut(&mut map.buckets[i]);
            if !bucket.contains_key(&key) {
                keys.push(key.clone());
            }
            bucket.insert(key, value);
        }
        map.keys = keys.into_iter().collect();
        map
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preserves_ancestors_and_update_order() {
        let original: PersistentMap<_, _> = (0..70).map(|i| (i, i)).collect();
        let changed = original.set(3, 100).set(80, 2);
        assert_eq!(original.get(&3), Some(&3));
        assert_eq!(changed.get(&3), Some(&100));
        assert_eq!(original.get(&80), None);
        assert_eq!(
            changed.keys().copied().collect::<Vec<_>>(),
            (0..70).chain([80]).collect::<Vec<_>>()
        );
    }
}
