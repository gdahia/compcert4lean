(** Step 1: the Lean port's [positive] is isomorphic to Rocq's [positive] (the type
    CompCert uses), [Pos.succ] and [Pos.pred_double] commute with the isomorphism,
    and Stdlib's [Pos.succ_pred_double] follows from the imported Lean proof.
    Stdlib's own proof of it is never used. *)

From Stdlib Require Import PArith.
From LeanImport Require Import Lean.
Require Import Transport.LeanPositive.

(* Lean.v opens scopes in which [=] is Lean's equality; we want Rocq's. *)
Close Scope lean_scope.
Close Scope Nat_scope.

(** * Short names for the imported Lean declarations *)

Abbreviation Lpos := CompCert4Lean_Foundation_Numbers_Rocq_Coq_Numbers_BinNums_positive.
Abbreviation LxH := CompCert4Lean_Foundation_Numbers_Rocq_Coq_Numbers_BinNums_positive_xH.
Abbreviation LxI := CompCert4Lean_Foundation_Numbers_Rocq_Coq_Numbers_BinNums_positive_xI.
Abbreviation LxO := CompCert4Lean_Foundation_Numbers_Rocq_Coq_Numbers_BinNums_positive_xO.
Abbreviation Lsucc := CompCert4Lean_Foundation_Numbers_Rocq_Coq_PArith_BinPos_Pos_succ.
Abbreviation Lpred_double := CompCert4Lean_Foundation_Numbers_Rocq_Coq_PArith_BinPos_Pos_pred_double.
(* A [private] Lean theorem; the plugin keeps Lean's [_private] prefix. *)
Abbreviation Lsucc_pred_double :=
  _private_CompCert4Lean_Foundation_Numbers0_CompCert4Lean_Foundation_Numbers_Rocq_Coq_PArith_BinPos_Pos_succ_pred_double.

(** * Lean's equality gives Rocq's

    The plugin maps Lean's [Prop] to [SProp], so the imported [Eq] lives in [SProp].
    Lean's [Eq] eliminates into every sort, and with definitional UIP (which the plugin
    turns on) Rocq allows the same for the imported one. *)

Definition lean_eq_to_eq {A : Type} {a b : A} (h : LeanImport.Lean.eq a b) : a = b :=
  match h in LeanImport.Lean.eq _ b' return a = b' with
  | LeanImport.Lean.eq_refl _ => Logic.eq_refl
  end.

(** * The isomorphism *)

Fixpoint to_rocq (p : Lpos) : positive :=
  match p with
  | LxH => xH
  | LxI q => xI (to_rocq q)
  | LxO q => xO (to_rocq q)
  end.

Fixpoint of_rocq (p : positive) : Lpos :=
  match p with
  | xH => LxH
  | xI q => LxI (of_rocq q)
  | xO q => LxO (of_rocq q)
  end.

Lemma to_of (p : positive) : to_rocq (of_rocq p) = p.
Proof. induction p; cbn; congruence. Qed.

Lemma of_to (p : Lpos) : of_rocq (to_rocq p) = p.
Proof. induction p; cbn; congruence. Qed.

(** * The functions commute with it

    Lean compiles structural recursion to [brecOn], so [cbn] would also unfold the
    recursive call and the induction hypothesis would no longer match. Instead each
    case is closed with [exact]: the kernel checks that, say, [Lsucc (LxI q)] and
    [LxO (Lsucc q)] are convertible. Constructors come in Lean's order: xH, xI, xO. *)

Lemma succ_to_rocq (p : Lpos) : to_rocq (Lsucc p) = Pos.succ (to_rocq p).
Proof.
  induction p as [| q IH | q IH]; [reflexivity | exact (f_equal xO IH) | reflexivity].
Qed.

Lemma pred_double_to_rocq (p : Lpos) :
  to_rocq (Lpred_double p) = Pos.pred_double (to_rocq p).
Proof.
  induction p as [| q IH | q IH]; [reflexivity | reflexivity | exact (f_equal xI IH)].
Qed.

(** * Stdlib's statement, from the Lean proof *)

Theorem succ_pred_double (p : positive) : Pos.succ (Pos.pred_double p) = xO p.
Proof.
  pose proof (lean_eq_to_eq (Lsucc_pred_double (of_rocq p))) as H.
  apply (f_equal to_rocq) in H.
  rewrite succ_to_rocq, pred_double_to_rocq, to_of in H.
  cbn [to_rocq] in H.
  rewrite to_of in H.
  exact H.
Qed.

(* The statement is Stdlib's, word for word. *)
Check (Pos.succ_pred_double : forall p, Pos.succ (Pos.pred_double p) = xO p).

Print Assumptions succ_pred_double.
