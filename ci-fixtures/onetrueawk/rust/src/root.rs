#![allow(special_module_name)]
//! One True AWK — whole-tree Rust mirror of the C tree at commit
//! 8fd1d697664f ("version 20220530"). Modules mirror the C files of the onetrueawk source
//! tree; every ported C function keeps its exact C name (coverage oracles
//! match on names). See /tmp/chorus/awk-plan.md for the architecture contract.

pub mod awfile;
pub mod awkgram;
pub mod b;
pub mod g;
pub mod lex;
pub mod lib;
pub mod main;
pub mod parse;
pub mod printfmt;
pub mod run;
pub mod tables;
pub mod tran;
pub mod types;
