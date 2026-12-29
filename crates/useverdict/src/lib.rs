//! Verdict policy compilation and embedded evaluation.
extern crate self as useverdict;
mod value;
pub use value::*;
#[cfg(feature = "macros")]
mod macros;
#[cfg(feature = "macros")]
pub use useverdict_macros::{VerdictId, VerdictRow};
#[cfg(feature = "compiler")]
pub mod clause;
#[cfg(feature = "compiler")]
mod client;
#[cfg(feature = "compiler")]
mod emit;
#[cfg(feature = "compiler")]
pub mod language;
#[cfg(feature = "compiler")]
pub mod plan;
#[cfg(feature = "aot")]
pub mod sqlite;
#[cfg(feature = "compiler")]
pub use client::*;
#[cfg(feature = "compiler")]
mod root;
#[cfg(feature = "compiler")]
pub mod source;
