# Notes for agents working in `rocq/`

Read `README.md` first. This file has the details it leaves out: where things are, what has
been tried, and the traps found so far. Line numbers were correct on 2026-12-18 and will drift.

## Ground rules

- The goal is statement equivalence, not carrying proofs across. Don't add Rocq theorems that
  just re-derive CompCert lemmas from imported Lean proofs, except as a tooling check (like
  `succ_pred_double` in `Positive.v`).
- Committed import files use `Set Lean Error Mode "Fail"`. Use `"Skip"` only in throwaway
  probes.
- `_build/`, `_deps/` and Rocq build outputs are git-ignored. Don't commit them.
- The user reviews every step. Keep steps small, one type or one function family at a time.

## Environment

- Rocq runs only in Docker. Native opam on this Mac failed: dune segfaulted (exit 139), even
  on trivial projects, with several OCaml versions. Don't retry it. There is no Mac installer
  for Rocq 9.3 or later.
- rocq-lean-import master needs Rocq dev. On 9.3.1 it fails with `Unbound module Summary.Ref`.
  Hence the `dev` image, pinned by digest in `run.sh`.
- Docker runs through colima. `run.sh` sets
  `DOCKER_HOST=unix://$HOME/.colima/default/docker.sock` if it is unset. In Claude Code's
  sandbox:
  - the socket is allowed, but `colima start` needs the sandbox off;
  - the warning about `~/.docker/config.json` is harmless.
- The container `c4l-rocq-d96e6df5` mounts `rocq/` at `/work`. It keeps the installed plugin
  and yojson between runs. Change its name when you change the image pin.
- Shell traps already hit in `run.sh`:
  - `set -e` does not fire inside `a && b` chains, so give each command its own line;
  - `opam list -i PKG` exits 0 even when PKG is missing, so use `ocamlfind query PKG`.

## Exporting from Lean

- `lake env leanexport MOD... -- CONST...` writes NDJSON format 3.1.0. The output includes
  every transitive dependency, so check its size and its axioms before importing.
- Private Lean names look like `_private.<Module>.0.<full name>`. To find one:
  ```lean
  import Lean
  import CompCert4Lean.Foundation.Numbers
  #eval show Lean.CoreM Unit from do
    for (n, _) in (← Lean.getEnv).constants.toList do
      if n.toString.endsWith "Pos.succ_pred_double" then IO.println n
  ```
- Lean reuses matchers across definitions. For example, `Pos.succ` uses `posToNat.match_1`.
  Expect such cross-references in exports.

## Importing into Rocq

- Rocq names: dots become underscores. A private name becomes `_private_<Module>0_<name>`.
  Instances get a suffix: Lean's `Option` arrives as `Option_inst1`, with constructors
  `Option_none_inst1` and `Option_some_inst1`.
- `Lean Import "path"` resolves the path against the current directory. `run.sh` compiles from
  `theories/`, hence `"../_build/NAME.ndjson"`.
- Other plugin options: `Set Lean Line Timeout N`, plus "Just Parsing" and "Upfront
  Instantiation" modes.
- `From LeanImport Require Import Lean` opens `lean_scope` and `Nat_scope`, where `=` is Lean's
  equality. Close both before stating Rocq theorems.
- Use `Abbreviation` for short names. `Notation` for this is deprecated on Rocq dev. Prefix
  imported names with `L` (`Lpos`, `Lsucc`).
- In patterns on imported constructors, write the type parameters explicitly, for example
  `| LN001 _ r =>`.
- To probe without editing committed files, put a `.v` in `_build/` and run:
  ```sh
  docker exec -w /work/theories c4l-rocq-d96e6df5 opam exec -- \
    rocq c -R . Transport ../_build/Probe.v
  ```

## Proof techniques that work

- `lean_eq_to_eq` in `Positive.v` turns the imported SProp `eq` into Rocq's `=`. It relies on
  the definitional UIP that the plugin turns on.
- Lean compiles structural recursion to `brecOn`. After `cbn`, the recursive call is unfolded
  too, so the induction hypothesis no longer matches. Close each case with `exact`, for
  example `exact (f_equal xO IH)`, and let the kernel check conversion. Constructors come in
  Lean's order: for `positive` that is `xH`, `xI`, `xO`.
- After rewriting with commutation lemmas, `to_rocq (LxO …)` may remain. Run
  `cbn [to_rocq] in H` before rewriting with `to_of`.
- Naming conventions:
  - `to_rocq`/`of_rocq` for the isomorphism;
  - `to_of`/`of_to` for the round trips;
  - `f_to_rocq` for "`f` commutes with the isomorphism".

## SProp

- An SProp inductive eliminates only into SProp. `eq` is the exception, through definitional
  UIP. So from an imported Lean proposition, Rocq cannot build a Prop proof or data.
- So the final statement is "imported ↔ `Squash` (CompCert's)". Check whether the Corelib in
  the image already has `Squash`; otherwise define it.
- Converting a Lean structure with proof fields into a CompCert record needs those proofs as
  Props:
  - if the property is decidable (an integer's range), recompute it on the Rocq side;
  - if not (`mem`'s invariants), use a relation instead of a function.

## The port, type by type

- **`positive`, `N`, `Z`:** `Foundation/Numbers.lean:44`. They mirror Rocq's `BinNums`
  constructor for constructor.
  - `Pos.succ`, `pred`, `pred_double` are structural.
  - `Pos.add`, `mul`, `sub`, `compare` and the `Z` operations go through Lean `Nat`/`Int`
    (`posOfNat`, `intOfZ`, around lines 330–530). So their imports pull in unary arithmetic
    and `omega` proofs.
- **Integers:** `Lib/Integers.lean`. `Word` is the structure at :101, `repr` is at :280, and
  `residue` (Lean `Nat %`) at :165. The range field's proof uses `omega`.
- **`PTree`:** `Lib/Maps.lean`. It matches CompCert's `Maps.v` clause for clause, and it
  imports cleanly.
- **Floats:** `Lib/Floats.lean:39`. `float` is `structure float where bits : BitVec 64`, over
  lean-hardware-float's `X86Float.F64`, and `float32` uses `BitVec 32`. CompCert's floats are
  Flocq `binary_float`. Relate them through CompCert's `Float.of_bits`/`Float.to_bits`
  (round-trip lemmas `Float.of_to_bits`, `Float.to_of_bits`). `to_bits` returns an
  `Int64.int` (`Float32.to_bits` an `Int.int`), so floats come after the integer
  isomorphisms. `BitVec` is built on `Fin` and `Nat`, so it becomes unary in Rocq.
- **Memory:** `mem'` at `Common/Memory.lean:153`, a record with invariant proof fields.
- **Infinite traces:**
  - `traceinf := Nat → event` (`Common/Events/Core.lean:67`);
  - `traceinf'` (`Common/Events.lean:68`) is a function from `Nat` to non-empty trace
    chunks;
  - CompCert's `traceinf` is a coinductive stream, so expect to compare up to `traceinf_sim`.
- **`forever`:** `Common/Smallstep.lean:256`, declared with Lean's `coinductive`. How the
  plugin imports that encoding is untested.
- **Values:** `Common/Values.lean:199`. `Vfloat` holds `float`.

## The statement

`transf_c_program_correctStatement` is at `Driver/Compiler.lean:697`; the theorem is at :1528.
It quantifies over more than the program:
- the compiler configuration and oracles: `cfg`, `selectionOracle`, `inlineCfg`,
  `regallocOracle`, `enumerationService`, `ctx`;
- two `Linker_program_obligations` and a `CompilerPassCertificates`. These are proved
  elsewhere: `compilerPassCertificates_proof` at :1388, and `linker_program_certificate_proof`
  at `Ctypes.lean:3085`.
- an `ExternalCalls` model `xi`.

`Asm.semantics` also takes `cfg`. CompCert instead fixes external calls as global
`Parameter`s and `Axiom`s in `Events.v`, and its `Csem.semantics` takes no such argument.

When writing `CorrectFor`:
- the certificate hypotheses should be discharged in Lean, not exported;
- how the Lean `xi` relates to CompCert's external-call parameters is an open design
  question. Settle it with the user before writing step 3.

## History

### Smoke test

The smoke test was run before this directory existed, in `.lake/rocq-smoke/`, which may since
have been deleted.

- **Export:** `Z`, `Int.repr`, `Int.unsigned`, `Int.add_commut_proof` and `PTree.gss`. That
  came to 1,689 declarations, using the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- **Import:** in Skip mode, about 6 s. 169 declarations were skipped, from three root
  errors:
  1. `Acc.recOn` raised a kernel anomaly: an assertion failure in `kernel/uVars.ml`, line 382.
  2. `UInt32.toBitVec`: a type mismatch between `Fin UInt32_size` and `BitVec 32`. It
     involves a large `Nat` that has to be checked by conversion.
  3. `isValidChar_UInt32.match_1` overflowed the stack.
- **How it spread:** every `omega` proof reaches `Nat.hasNotBit`, then `land`/`bitwise`,
  then `Nat.strongRecOn`, then `WellFounded.fix`, then `Acc`. So `Int.repr`, `Int.add` and
  `add_commut_proof` were skipped.
- **What imported:** `positive`, `Z`, `Word`, `PTree`, `PTree.gss`, `Int.unsigned` and
  `Option`. `PTree.gss` was carried across to CompCert's statement.
- **CompCert 3.17 subset**, built on Rocq dev for that test:
  - Flocq Core, Calc and IEEE754, and `Prop/Relative.v`;
  - `lib/` Coqlib, Zbits, Integers and Maps, plus `x86_64/Archi.v`.

  It needed one patch: add `Notation Zmod := Z.modulo (only parsing).` to
  `flocq/Core/Zaux.v`, because Stdlib dev dropped `Zmod`. `Flocq/Prop/Double_rounding.v`
  does not compile on dev, and it isn't needed.

### Floats before PR #29

PR #29 (commit `7656118`) replaced a line-by-line translation of Flocq with
lean-hardware-float. Before it, the headline theorem assumed four unproven float
certificates:
- `BinaryNormalizeCertificate` and `BexactInverseCertificate`, each for binary64 and
  binary32;
- the reals were an abstract interface.

PR #29 also proved bit-level agreement between the old model and lean-hardware-float, then
deleted those proofs before merging. They aren't in local git history; the PR branch on
GitHub may still have them. `Lib/FloatsBridgeBuiltins.lean` remains. `7656118^` has the old
translated Flocq, which could serve as a reference for float agreement lemmas.
