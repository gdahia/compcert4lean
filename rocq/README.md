# Rocq comparison

The port proves `transf_c_program_correct` in Lean. This directory checks, in Rocq, that the
statement of that theorem agrees with CompCert's. The compiler and the proofs are not
compared.

## Method

1. Export Lean definitions with `leanexport` and import them into Rocq with
   [rocq-lean-import](https://github.com/rocq-community/rocq-lean-import).
2. Relate each imported type to CompCert's. Most types get an isomorphism. Floats are
   related through their bit encodings. Memory and infinite traces get a relation instead;
   see the note on `SProp` below.
3. Show that `Csem` and `Asm` steps, initial and final states, and program behaviors
   correspond.
4. State correctness in Lean with the compiler as a parameter (`CorrectFor compile`, not
   written yet). In Rocq, prove it equivalent to CompCert's statement for every `compile`.

Lean proves `CorrectFor transf_c_program`; Rocq proves the equivalence. This relies on
Lean's kernel, Rocq's kernel, and the plugin translating `CorrectFor` faithfully.

The plugin maps Lean's `Prop` to `SProp`, and Rocq cannot turn an `SProp` proof into a `Prop`
proof (equality is the exception). So the final result reads "imported statement ↔ `Squash`
CompCert's statement", and types whose Lean version carries undecidable invariants, such as
`mem`, cannot be converted by a function. `Print Assumptions` at the end of each file lists
the axioms used: Lean's `propext` (and possibly `Quot.sound`, `Classical.choice`) as `SProp`
axioms, plus definitional UIP.

## Running

Needs elan and Docker (with colima: `colima start`). Then run `rocq/run.sh`.

It exports the constants listed in each `exports/NAME.txt` to `_build/NAME.ndjson`, then
builds the plugin and compiles `theories/` in a container named `c4l-rocq-…`. Versions:
Rocq image `rocq/rocq-prover@sha256:d96e6df5…` (`dev` tag, Rocq 9.4+alpha) and
rocq-lean-import `8a4b777`, which does not build on Rocq 9.3.

## Status

`theories/Positive.v` relates the imported `positive` to Rocq's, along with `Pos.succ` and
`Pos.pred_double`. As a check of the tooling, it also derives Stdlib's
`Pos.succ_pred_double` from the imported Lean proof.

Next is `Int`, the first type that carries a proof. Its range check is decidable, so an
isomorphism should still work. It is also where the import first fails: `omega` proofs
pull in `Acc`, and importing `Acc` crashes the plugin (an assertion in Rocq's
`kernel/uVars.ml`). The port's `Nat` and `Int` also become unary numbers in Rocq.
