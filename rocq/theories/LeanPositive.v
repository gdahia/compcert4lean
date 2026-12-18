(** The declarations listed in [exports/positive.txt], with everything they depend on,
    exported from Lean by [run.sh] and imported here by rocq-lean-import. *)
From LeanImport Require Import Lean.

(* Fail on any declaration the plugin cannot translate. *)
Set Lean Error Mode "Fail".

(* Relative to [theories/], where [run.sh] compiles. *)
Lean Import "../_build/positive.ndjson".
