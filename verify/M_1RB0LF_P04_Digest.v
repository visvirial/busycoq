(* Part 4 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: digestion visit rules (DIG-H/Q/C/E/P3O/P4O/P2rO, C-stage boundary rules).
   Lines 2214-2845 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P02_Rules.

Open Scope list.

(* ---- merged from scratch_deep_digest ---- *)


(* Digestion visit rules of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.

   Setting (same interface as VA / VB in the main file): the region of a
   digesting level starts right after the door segment door3 = 0 (10)^3,
   i.e. the door is seven cells left of the region.  A visit is two
   excursions through the door: type A = A excursion then B excursion,
   type B = B excursion then A excursion; both return in F one cell left of
   the door.  After the visit the door segment is door1 (the parent's last
   run took two pairs).

   Region heads: Pre_A = [0], Pre_B = [0] [1] [3] (= MID).
   For every rule the B excursion is the update; it maps a Pre_B head to a
   Pre_A head.  The A excursion is a local fix that maps Pre_A [1]^(1+n)
   to Pre_B [1]^n (locA), or an A-form delimiter to its B form (local_exc).

   Rules (token notation, [k] = 1^k 0):
     DIG-H   Pre [1]^a [0] [1] R  ->  Pre [1]^(a-2) [0] [1] [3]^2 R
             (A: a odd >= 3, B: a even >= 2; R arbitrary)
     DIG-Q   Pre [1]^q [3]^(3+y) R  ->  Pre [1]^(q+6) [3]^(1+y) R
             (A: q odd, B: q even)
     DIG-C   Pre [1]^a W [0] [1]^(6+2j) [0] [1] R
               ->  Pre [1]^(a+2) W [0] [1]^(2+2j) [0] [1] [3]^2 R
             (A: a even >= 2, B: a odd >= 1; W = any list of odd runs [0] [1]^(2w+1))
     DIG-P3O O [1]^(2k) [3]^(7+y) R  ->  E [1]^(2k+17) [3]^(1+y) R
     DIG-P4O O [1]^(2k+1) [0] [1]^q [3]^(9+y) R  ->  E [1]^(2k+4) [0] [1]^(q+18) [3]^(1+y) R
     DIG-P2rO O [1]^(2m+4) [0] [1] [3] [1]^q R  ->  E [1]^(2m+3) [0] [1] [3] [1]^(q+6) R
     DIG-E   E [1]^(1+p) R  ->  O [1]^p R   (covers P3E, P4E, P2rE)
   with E/O the delimiters DEL t true / DEL t false of the main file. *)

(* ---------------------------------------------------------------- *)
(* Visit predicates *)

Definition visA (P Q:side) : Prop :=
  exists M:side,
    (forall l, l {{A}}> door3 *> P -->+ l <{{F}} M) /\
    (forall l, l {{B}}> M -->+ l <{{F}} door1 *> Q).

Definition visB (P Q:side) : Prop :=
  exists M:side,
    (forall l, l {{B}}> door3 *> P -->+ l <{{F}} M) /\
    (forall l, l {{A}}> M -->+ l <{{F}} door1 *> Q).

(* local A excursion on a Pre_A head followed by a [1] *)
Lemma locA (l T:side):
  l {{A}}> door3 *> [0;1;0] *> T -->+ l <{{F}} door1 *> MID *> T.
Proof.
  unfold door3, door1. es.
Qed.

(* ---------------------------------------------------------------- *)
(* Tape helpers *)

Lemma rot01 k (r:side):
  [0;1;0;1]^^k *> 0 >> r = 0 >> W2^^k *> r.
Proof.
  induction k as [|k IH]; [ reflexivity | ].
  cbn [lpow]. rewrite Str_app_assoc, IH. cbn. f_equal.
Qed.

(* a list of odd runs [0] [1]^(2w+1) *)
Fixpoint Wl (W:list nat) (r:side) : side :=
  match W with
  | [] => r
  | w :: W' => [0;1;0] *> W2^^w *> Wl W' r
  end.

(* the same list after the head has passed it to the right in state B
   (every run shifted one cell to the left) *)
Fixpoint Wlr (W:list nat) (l:side) : side :=
  match W with
  | [] => l
  | w :: W' => Wlr W' (W2^^w *> [1;0;1] *> l)
  end.

Lemma passR (l r:side) w:
  l {{B}}> [0;1;0] *> W2^^w *> 0 >> r -->* W2^^w *> [1;0;1] *> l {{B}}> 0 >> r.
Proof.
  es.
Qed.

Lemma passL (l r:side) w:
  W2^^w *> [1;0;1] *> l <{{F}} r -->* l <{{F}} [0;1;0] *> W2^^w *> r.
Proof.
  es.
Qed.

Lemma Wl_head W (r:side): exists r', Wl W (0 >> r) = 0 >> r'.
Proof.
  destruct W as [|w W']; [ exists r; reflexivity | ].
  exists ([1;0] *> W2^^w *> Wl W' (0 >> r)). reflexivity.
Qed.

Lemma passRW W: forall (l r:side),
  l {{B}}> Wl W (0 >> r) -->* Wlr W l {{B}}> 0 >> r.
Proof.
  induction W as [|w W' IH]; intros l r; [ apply evstep_refl | ].
  cbn [Wl Wlr].
  destruct (Wl_head W' r) as [r' Hr]. rewrite Hr.
  eapply evstep_trans; [ apply passR | ].
  rewrite <- Hr. apply IH.
Qed.

Lemma passLW W: forall (l r:side),
  Wlr W l <{{F}} r -->* l <{{F}} Wl W r.
Proof.
  induction W as [|w W' IH]; intros l r; [ apply evstep_refl | ].
  cbn [Wl Wlr].
  eapply evstep_trans; [ apply IH | ].
  apply passL.
Qed.

(* ---------------------------------------------------------------- *)
(* DIG-H: a head pair becomes a [3]-pair *)

Lemma digH_upd1 (l R:side) k:
  l {{B}}> door1 *> MID *> W2^^(1+k) *> [0;1;0] *> R -->+
  l <{{F}} door1 *> [0;1;0] *> W2^^k *> [0;1;0] *> W3^^2 *> R.
Proof.
  unfold door1. es.
Qed.

Lemma digH_upd3 (l R:side) k:
  l {{B}}> door3 *> MID *> W2^^(1+k) *> [0;1;0] *> R -->+
  l <{{F}} door3 *> [0;1;0] *> W2^^k *> [0;1;0] *> W3^^2 *> R.
Proof.
  unfold door3. es.
Qed.

(* type A, a = 2k+3 *)
Lemma digH_A k (R:side):
  visA ([0;1;0] *> W2^^(1+k) *> [0;1;0] *> R)
       ([0;1;0] *> W2^^k *> [0;1;0] *> W3^^2 *> R).
Proof.
  eexists. split; intros l.
  - apply locA.
  - apply digH_upd1.
Qed.

(* type B, a = 2k+2 *)
Lemma digH_B k (R:side):
  visB (MID *> W2^^(1+k) *> [0;1;0] *> R)
       (MID *> W2^^k *> [0;1;0] *> W3^^2 *> R).
Proof.
  eexists. split; intros l.
  - apply digH_upd3.
  - apply locA.
Qed.

(* ---------------------------------------------------------------- *)
(* DIG-Q: two [3] of the first pair become six [1] of the head *)

Lemma digQ_upd1 (l R:side) k y:
  l {{B}}> door1 *> MID *> W2^^k *> W3^^(3+y) *> R -->+
  l <{{F}} door1 *> [0;1;0] *> W2^^(k+3) *> W3^^(1+y) *> R.
Proof.
  unfold door1. es.
Qed.

Lemma digQ_upd3 (l R:side) k y:
  l {{B}}> door3 *> MID *> W2^^k *> W3^^(3+y) *> R -->+
  l <{{F}} door3 *> [0;1;0] *> W2^^(k+3) *> W3^^(1+y) *> R.
Proof.
  unfold door3. es.
Qed.

(* type A, q = 2k+1 *)
Lemma digQ_A k y (R:side):
  visA ([0;1;0] *> W2^^k *> W3^^(3+y) *> R)
       ([0;1;0] *> W2^^(k+3) *> W3^^(1+y) *> R).
Proof.
  eexists. split; intros l.
  - apply locA.
  - apply digQ_upd1.
Qed.

(* type B, q = 2k *)
Lemma digQ_B k y (R:side):
  visB (MID *> W2^^k *> W3^^(3+y) *> R)
       (MID *> W2^^(k+3) *> W3^^(1+y) *> R).
Proof.
  eexists. split; intros l.
  - apply digQ_upd3.
  - apply locA.
Qed.

(* ---------------------------------------------------------------- *)
(* DIG-C: four [1] of the run in front of the first pair become a [3]-pair,
   two [1] go to the head.  W is passed twice (right in B, left in F). *)

Definition Cin j (R:side) : side := [0] *> W2^^(3+j) *> [0;1;0] *> R.
Definition Cout j (R:side) : side := [0] *> W2^^(1+j) *> [0;1;0] *> W3^^2 *> R.

(* es may undo its last symbolic execution when it finds no shift rule
   afterwards; ee then runs the plain execution once more *)
Ltac ee := es; try er.

Ltac digC_tac :=
  unfold Cin, Cout; ee;
  eapply evstep_trans; [ apply passRW | ]; ee;
  eapply evstep_trans; [ apply passLW | ]; cbn [Str_app]; try rewrite rot01; ee;
  eapply evstep_trans; [ apply passRW | ]; ee;
  eapply evstep_trans; [ apply passLW | ]; cbn [Str_app]; try rewrite rot01; ee.

Lemma digC_upd1 (l R:side) k W j:
  l {{B}}> door1 *> MID *> [1;0] *> W2^^(1+k) *> Wl W (Cin j R) -->+
  l <{{F}} door1 *> [0] *> W2^^(k+3) *> Wl W (Cout j R).
Proof.
  unfold door1. digC_tac.
Qed.

Lemma digC_upd3 (l R:side) k W j:
  l {{B}}> door3 *> MID *> [1;0] *> W2^^(1+k) *> Wl W (Cin j R) -->+
  l <{{F}} door3 *> [0] *> W2^^(k+3) *> Wl W (Cout j R).
Proof.
  unfold door3. digC_tac.
Qed.

Lemma digC_upd1_0 (l R:side) W j:
  l {{B}}> door1 *> MID *> [1;0] *> Wl W (Cin j R) -->+
  l <{{F}} door1 *> [0] *> W2^^2 *> Wl W (Cout j R).
Proof.
  unfold door1. digC_tac.
Qed.

Lemma digC_upd3_0 (l R:side) W j:
  l {{B}}> door3 *> MID *> [1;0] *> Wl W (Cin j R) -->+
  l <{{F}} door3 *> [0] *> W2^^2 *> Wl W (Cout j R).
Proof.
  unfold door3. digC_tac.
Qed.


(* type A, a = 2k+4 *)
Lemma digC_A k W j (R:side):
  visA ([0] *> W2^^(2+k) *> Wl W (Cin j R))
       ([0] *> W2^^(k+3) *> Wl W (Cout j R)).
Proof.
  eexists. split; intros l.
  - exact (locA l ([1;0] *> W2^^(1+k) *> Wl W (Cin j R))).
  - apply digC_upd1.
Qed.

(* type A, a = 2 *)
Lemma digC_A0 W j (R:side):
  visA ([0] *> W2 *> Wl W (Cin j R))
       ([0] *> W2^^2 *> Wl W (Cout j R)).
Proof.
  eexists. split; intros l.
  - exact (locA l ([1;0] *> Wl W (Cin j R))).
  - apply digC_upd1_0.
Qed.

(* type B, a = 2k+3 *)
Lemma digC_B k W j (R:side):
  visB (MID *> [1;0] *> W2^^(1+k) *> Wl W (Cin j R))
       (MID *> [1;0] *> W2^^(k+2) *> Wl W (Cout j R)).
Proof.
  eexists. split; intros l.
  - apply digC_upd3.
  - replace (k+3) with (S (k+2)) by lia.
    exact (locA l ([1;0] *> W2^^(k+2) *> Wl W (Cout j R))).
Qed.

(* type B, a = 1 *)
Lemma digC_B0 W j (R:side):
  visB (MID *> [1;0] *> Wl W (Cin j R))
       (MID *> [1;0] *> W2 *> Wl W (Cout j R)).
Proof.
  eexists. split; intros l.
  - apply digC_upd3_0.
  - exact (locA l ([1;0] *> W2 *> Wl W (Cout j R))).
Qed.

(* ---------------------------------------------------------------- *)
(* Delimited digest forms.  E = DEL t true, O = DEL t false.
   The A-type visit is local_exc (O form A to O form B) then the update,
   the B-type visit is the update then local_exc (E form A to E form B). *)

(* DIG-E: E -> O for any body with a first [1]; covers P3E, P4E, P2rE *)
Lemma digE_A (X:side):
  visA (DEL true true *> [1;0] *> X) (DEL true false *> X).
Proof.
  eexists. split; intros l.
  - apply LkEO_A1.
  - apply LkEO_A2.
Qed.

Lemma digE_B (X:side):
  visB (DEL false true *> [1;0] *> X) (DEL false false *> X).
Proof.
  eexists. split; intros l.
  - apply LkEO_B1.
  - apply LkEO_B2.
Qed.

(* DIG-P3O: O [1]^(2k) [3]^(7+y) R -> E [1]^(2k+17) [3]^(1+y) R *)
Lemma digP3O_upd1 (l R:side) k y:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^(7+y) *> R -->+
  l <{{F}} door1 *> DEL true true *> [1;0] *> W2^^(k+8) *> W3^^(1+y) *> R.
Proof.
  unfold door1, DEL. es.
Qed.

Lemma digP3O_upd3 (l R:side) k y:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^(7+y) *> R -->+
  l <{{F}} door3 *> DEL true true *> [1;0] *> W2^^(k+8) *> W3^^(1+y) *> R.
Proof.
  unfold door3, DEL. es.
Qed.

Lemma digP3O_A k y (R:side):
  visA (DEL true false *> W2^^k *> W3^^(7+y) *> R)
       (DEL true true *> [1;0] *> W2^^(k+8) *> W3^^(1+y) *> R).
Proof.
  eexists. split; intros l.
  - apply (local_exc l _ false).
  - apply digP3O_upd1.
Qed.

Lemma digP3O_B k y (R:side):
  visB (DEL false false *> W2^^k *> W3^^(7+y) *> R)
       (DEL false true *> [1;0] *> W2^^(k+8) *> W3^^(1+y) *> R).
Proof.
  eexists. split; intros l.
  - apply digP3O_upd3.
  - apply (local_exc l _ true).
Qed.

(* DIG-P4O: O [1]^(2k+1) [0] [1]^q [3]^(9+y) R
            -> E [1]^(2k+4) [0] [1]^(q+18) [3]^(1+y) R
   Q4 b q is the q-run with parity b: b = false: [1]^(2q), b = true: [1]^(2q+1). *)
Definition Q4 (b:bool) q (R:side) : side :=
  if b then [1;0] *> W2^^q *> R else W2^^q *> R.

Lemma digP4O_upd1 (l R:side) b k q y:
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^k *> [0] *> Q4 b q (W3^^(9+y) *> R) -->+
  l <{{F}} door1 *> DEL true true *> W2^^(k+2) *> [0] *> Q4 b (q+9) (W3^^(1+y) *> R).
Proof.
  destruct b; unfold Q4, door1, DEL; es.
Qed.

Lemma digP4O_upd3 (l R:side) b k q y:
  l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^k *> [0] *> Q4 b q (W3^^(9+y) *> R) -->+
  l <{{F}} door3 *> DEL true true *> W2^^(k+2) *> [0] *> Q4 b (q+9) (W3^^(1+y) *> R).
Proof.
  destruct b; unfold Q4, door3, DEL; es.
Qed.

Lemma digP4O_A b k q y (R:side):
  visA (DEL true false *> [1;0] *> W2^^k *> [0] *> Q4 b q (W3^^(9+y) *> R))
       (DEL true true *> W2^^(k+2) *> [0] *> Q4 b (q+9) (W3^^(1+y) *> R)).
Proof.
  eexists. split; intros l.
  - apply (local_exc l _ false).
  - apply digP4O_upd1.
Qed.

Lemma digP4O_B b k q y (R:side):
  visB (DEL false false *> [1;0] *> W2^^k *> [0] *> Q4 b q (W3^^(9+y) *> R))
       (DEL false true *> W2^^(k+2) *> [0] *> Q4 b (q+9) (W3^^(1+y) *> R)).
Proof.
  eexists. split; intros l.
  - apply digP4O_upd3.
  - apply (local_exc l _ true).
Qed.

(* DIG-P2rO: the normal phase-II update with an arbitrary right part R
   after the q-run (q >= 1):
     O [1]^(2m+4) [0] [1] [3] [1]^(1+q) R -> E [1]^(2m+3) [0] [1] [3] [1]^(q+7) R *)
Lemma digP2rO_upd1 (l R:side) m q:
  l {{B}}> door1 *> DEL false false *> W2^^(2+m) *> MID *> [1;0]^^(1+q) *> R -->+
  l <{{F}} door1 *> DEL true true *> [1;0] *> W2^^(m+1) *> MID *> [1;0]^^(q+7) *> R.
Proof.
  unfold door1, DEL. es.
Qed.

Lemma digP2rO_upd3 (l R:side) m q:
  l {{B}}> door3 *> DEL false false *> W2^^(2+m) *> MID *> [1;0]^^(1+q) *> R -->+
  l <{{F}} door3 *> DEL true true *> [1;0] *> W2^^(m+1) *> MID *> [1;0]^^(q+7) *> R.
Proof.
  unfold door3, DEL. es.
Qed.

Lemma digP2rO_A m q (R:side):
  visA (DEL true false *> W2^^(2+m) *> MID *> [1;0]^^(1+q) *> R)
       (DEL true true *> [1;0] *> W2^^(m+1) *> MID *> [1;0]^^(q+7) *> R).
Proof.
  eexists. split; intros l.
  - apply (local_exc l _ false).
  - apply digP2rO_upd1.
Qed.

Lemma digP2rO_B m q (R:side):
  visB (DEL false false *> W2^^(2+m) *> MID *> [1;0]^^(1+q) *> R)
       (DEL false true *> [1;0] *> W2^^(m+1) *> MID *> [1;0]^^(q+7) *> R).
Proof.
  eexists. split; intros l.
  - apply digP2rO_upd3.
  - apply (local_exc l _ true).
Qed.

(* ---------------------------------------------------------------- *)
(* C-stage boundary rules (verified exactly on random synthetic regions,
   coqforms_check.py / bnd_check.py).  Let v be the run in front of the
   last run m (the last run of W, or the head when W is empty).
     C4  (m = 4):  ... [0] [1]^4 [0] [1] R  ->  ... [0]^2 [1] [3]^2 R     (head +2)
     C2W (m = 2):  W [0] [1]^(2w+1) [0] [1]^2 [0] [1] R
               ->  W [0] [1]^(2w) [0] [1] [2] [3] R                       (head +2)
     C0W (m = 0):  W [0] [1]^(2w+3) [0]^2 [1] R
               ->  W [0] [1]^(2w) [0] [1] [3] [2] R                       (head +2)
     C2h, C0h: the same with W empty, v = head: head +2-1 resp. +2-3.
   After C2W / C0W the run v is even and becomes the next m; after C2h / C0h
   the head has the parity of the DIG-H rule. *)

Definition dr (b:bool) : list Sym := if b then door1 else door3.

Ltac digW_tac :=
  ee;
  eapply evstep_trans; [ apply passRW | ]; ee;
  eapply evstep_trans; [ apply passLW | ]; ee;
  eapply evstep_trans; [ apply passRW | ]; ee;
  eapply evstep_trans; [ apply passLW | ]; ee.

(* turning an update excursion on a Pre_B head into a visit *)
Lemma mkA k (Tin Tout:side):
  (forall l, l {{B}}> door1 *> MID *> [1;0] *> W2^^(1+k) *> Tin -->+
             l <{{F}} door1 *> [0] *> W2^^(k+3) *> Tout) ->
  visA ([0] *> W2^^(2+k) *> Tin) ([0] *> W2^^(k+3) *> Tout).
Proof.
  intros H. eexists. split; intros l.
  - exact (locA l ([1;0] *> W2^^(1+k) *> Tin)).
  - apply H.
Qed.

Lemma mkA0 (Tin Tout:side):
  (forall l, l {{B}}> door1 *> MID *> [1;0] *> Tin -->+
             l <{{F}} door1 *> [0] *> W2^^2 *> Tout) ->
  visA ([0] *> W2 *> Tin) ([0] *> W2^^2 *> Tout).
Proof.
  intros H. eexists. split; intros l.
  - exact (locA l ([1;0] *> Tin)).
  - apply H.
Qed.

Lemma mkB k (Tin Tout:side):
  (forall l, l {{B}}> door3 *> MID *> [1;0] *> W2^^(1+k) *> Tin -->+
             l <{{F}} door3 *> [0] *> W2^^(k+3) *> Tout) ->
  visB (MID *> [1;0] *> W2^^(1+k) *> Tin) (MID *> [1;0] *> W2^^(k+2) *> Tout).
Proof.
  intros H. eexists. split; intros l.
  - apply H.
  - replace (k+3) with (S (k+2)) by lia.
    exact (locA l ([1;0] *> W2^^(k+2) *> Tout)).
Qed.

Lemma mkB0 (Tin Tout:side):
  (forall l, l {{B}}> door3 *> MID *> [1;0] *> Tin -->+
             l <{{F}} door3 *> [0] *> W2^^2 *> Tout) ->
  visB (MID *> [1;0] *> Tin) (MID *> [1;0] *> W2 *> Tout).
Proof.
  intros H. eexists. split; intros l.
  - apply H.
  - exact (locA l ([1;0] *> W2 *> Tout)).
Qed.

(* C4: m = 4 *)
Lemma digC4_upd (l R:side) b k W:
  l {{B}}> dr b *> MID *> [1;0] *> W2^^(1+k) *> Wl W ([0] *> W2^^2 *> [0;1;0] *> R) -->+
  l <{{F}} dr b *> [0] *> W2^^(k+3) *> Wl W ([0;0;1;0] *> W3^^2 *> R).
Proof.
  destruct b; unfold dr, door1, door3; digW_tac.
Qed.

Lemma digC4_upd0 (l R:side) b W:
  l {{B}}> dr b *> MID *> [1;0] *> Wl W ([0] *> W2^^2 *> [0;1;0] *> R) -->+
  l <{{F}} dr b *> [0] *> W2^^2 *> Wl W ([0;0;1;0] *> W3^^2 *> R).
Proof.
  destruct b; unfold dr, door1, door3; digW_tac.
Qed.

(* C2W: m = 2, v = 2w+1 is the last run of W ++ [w] *)
Lemma digC2W_upd (l R:side) b k W w:
  l {{B}}> dr b *> MID *> [1;0] *> W2^^(1+k) *> Wl W ([0;1;0] *> W2^^w *> [0] *> W2 *> [0;1;0] *> R) -->+
  l <{{F}} dr b *> [0] *> W2^^(k+3) *> Wl W ([0] *> W2^^w *> [0;1;0] *> [1;1;0] *> W3 *> R).
Proof.
  destruct b; unfold dr, door1, door3; digW_tac.
Qed.

Lemma digC2W_upd0 (l R:side) b W w:
  l {{B}}> dr b *> MID *> [1;0] *> Wl W ([0;1;0] *> W2^^w *> [0] *> W2 *> [0;1;0] *> R) -->+
  l <{{F}} dr b *> [0] *> W2^^2 *> Wl W ([0] *> W2^^w *> [0;1;0] *> [1;1;0] *> W3 *> R).
Proof.
  destruct b; unfold dr, door1, door3; digW_tac.
Qed.

(* C0W: m = 0, v = 2w+3 is the last run of W ++ [1+w] *)
Lemma digC0W_upd (l R:side) b k W w:
  l {{B}}> dr b *> MID *> [1;0] *> W2^^(1+k) *> Wl W ([0;1;0] *> W2^^(1+w) *> [0;0;1;0] *> R) -->+
  l <{{F}} dr b *> [0] *> W2^^(k+3) *> Wl W ([0] *> W2^^w *> [0;1;0] *> W3 *> [1;1;0] *> R).
Proof.
  destruct b; unfold dr, door1, door3; digW_tac.
Qed.

Lemma digC0W_upd0 (l R:side) b W w:
  l {{B}}> dr b *> MID *> [1;0] *> Wl W ([0;1;0] *> W2^^(1+w) *> [0;0;1;0] *> R) -->+
  l <{{F}} dr b *> [0] *> W2^^2 *> Wl W ([0] *> W2^^w *> [0;1;0] *> W3 *> [1;1;0] *> R).
Proof.
  destruct b; unfold dr, door1, door3; digW_tac.
Qed.

(* the visits *)
Lemma digC4_A k W (R:side):
  visA ([0] *> W2^^(2+k) *> Wl W ([0] *> W2^^2 *> [0;1;0] *> R))
       ([0] *> W2^^(k+3) *> Wl W ([0;0;1;0] *> W3^^2 *> R)).
Proof. apply mkA. intros l. exact (digC4_upd l R true k W). Qed.

Lemma digC4_A0 W (R:side):
  visA ([0] *> W2 *> Wl W ([0] *> W2^^2 *> [0;1;0] *> R))
       ([0] *> W2^^2 *> Wl W ([0;0;1;0] *> W3^^2 *> R)).
Proof. apply mkA0. intros l. exact (digC4_upd0 l R true W). Qed.

Lemma digC4_B k W (R:side):
  visB (MID *> [1;0] *> W2^^(1+k) *> Wl W ([0] *> W2^^2 *> [0;1;0] *> R))
       (MID *> [1;0] *> W2^^(k+2) *> Wl W ([0;0;1;0] *> W3^^2 *> R)).
Proof. apply mkB. intros l. exact (digC4_upd l R false k W). Qed.

Lemma digC4_B0 W (R:side):
  visB (MID *> [1;0] *> Wl W ([0] *> W2^^2 *> [0;1;0] *> R))
       (MID *> [1;0] *> W2 *> Wl W ([0;0;1;0] *> W3^^2 *> R)).
Proof. apply mkB0. intros l. exact (digC4_upd0 l R false W). Qed.

Lemma digC2W_A k W w (R:side):
  visA ([0] *> W2^^(2+k) *> Wl W ([0;1;0] *> W2^^w *> [0] *> W2 *> [0;1;0] *> R))
       ([0] *> W2^^(k+3) *> Wl W ([0] *> W2^^w *> [0;1;0] *> [1;1;0] *> W3 *> R)).
Proof. apply mkA. intros l. exact (digC2W_upd l R true k W w). Qed.

Lemma digC2W_A0 W w (R:side):
  visA ([0] *> W2 *> Wl W ([0;1;0] *> W2^^w *> [0] *> W2 *> [0;1;0] *> R))
       ([0] *> W2^^2 *> Wl W ([0] *> W2^^w *> [0;1;0] *> [1;1;0] *> W3 *> R)).
Proof. apply mkA0. intros l. exact (digC2W_upd0 l R true W w). Qed.

Lemma digC2W_B k W w (R:side):
  visB (MID *> [1;0] *> W2^^(1+k) *> Wl W ([0;1;0] *> W2^^w *> [0] *> W2 *> [0;1;0] *> R))
       (MID *> [1;0] *> W2^^(k+2) *> Wl W ([0] *> W2^^w *> [0;1;0] *> [1;1;0] *> W3 *> R)).
Proof. apply mkB. intros l. exact (digC2W_upd l R false k W w). Qed.

Lemma digC2W_B0 W w (R:side):
  visB (MID *> [1;0] *> Wl W ([0;1;0] *> W2^^w *> [0] *> W2 *> [0;1;0] *> R))
       (MID *> [1;0] *> W2 *> Wl W ([0] *> W2^^w *> [0;1;0] *> [1;1;0] *> W3 *> R)).
Proof. apply mkB0. intros l. exact (digC2W_upd0 l R false W w). Qed.

Lemma digC0W_A k W w (R:side):
  visA ([0] *> W2^^(2+k) *> Wl W ([0;1;0] *> W2^^(1+w) *> [0;0;1;0] *> R))
       ([0] *> W2^^(k+3) *> Wl W ([0] *> W2^^w *> [0;1;0] *> W3 *> [1;1;0] *> R)).
Proof. apply mkA. intros l. exact (digC0W_upd l R true k W w). Qed.

Lemma digC0W_A0 W w (R:side):
  visA ([0] *> W2 *> Wl W ([0;1;0] *> W2^^(1+w) *> [0;0;1;0] *> R))
       ([0] *> W2^^2 *> Wl W ([0] *> W2^^w *> [0;1;0] *> W3 *> [1;1;0] *> R)).
Proof. apply mkA0. intros l. exact (digC0W_upd0 l R true W w). Qed.

Lemma digC0W_B k W w (R:side):
  visB (MID *> [1;0] *> W2^^(1+k) *> Wl W ([0;1;0] *> W2^^(1+w) *> [0;0;1;0] *> R))
       (MID *> [1;0] *> W2^^(k+2) *> Wl W ([0] *> W2^^w *> [0;1;0] *> W3 *> [1;1;0] *> R)).
Proof. apply mkB. intros l. exact (digC0W_upd l R false k W w). Qed.

Lemma digC0W_B0 W w (R:side):
  visB (MID *> [1;0] *> Wl W ([0;1;0] *> W2^^(1+w) *> [0;0;1;0] *> R))
       (MID *> [1;0] *> W2 *> Wl W ([0] *> W2^^w *> [0;1;0] *> W3 *> [1;1;0] *> R)).
Proof. apply mkB0. intros l. exact (digC0W_upd0 l R false W w). Qed.

(* C2h / C0h: W empty, the head is the run in front of m *)
Lemma digC2h_upd (l R:side) b k:
  l {{B}}> dr b *> MID *> [1;0] *> W2^^k *> [0] *> W2 *> [0;1;0] *> R -->+
  l <{{F}} dr b *> [0;1;0] *> W2^^(k+1) *> [0;1;0] *> [1;1;0] *> W3 *> R.
Proof.
  destruct b; unfold dr, door1, door3; ee.
Qed.

Lemma digC0h_upd (l R:side) b k:
  l {{B}}> dr b *> MID *> [1;0] *> W2^^k *> [0;0;1;0] *> R -->+
  l <{{F}} dr b *> [0;1;0] *> W2^^k *> [0;1;0] *> W3 *> [1;1;0] *> R.
Proof.
  destruct b; unfold dr, door1, door3; ee.
Qed.

(* type A, a = 2k+2 -> 2k+3 *)
Lemma digC2h_A k (R:side):
  visA ([0] *> W2^^(1+k) *> [0] *> W2 *> [0;1;0] *> R)
       ([0;1;0] *> W2^^(k+1) *> [0;1;0] *> [1;1;0] *> W3 *> R).
Proof.
  eexists. split; intros l.
  - exact (locA l ([1;0] *> W2^^k *> [0] *> W2 *> [0;1;0] *> R)).
  - exact (digC2h_upd l R true k).
Qed.

(* type B, a = 2k+1 -> 2k+2 *)
Lemma digC2h_B k (R:side):
  visB (MID *> [1;0] *> W2^^k *> [0] *> W2 *> [0;1;0] *> R)
       (MID *> W2^^(k+1) *> [0;1;0] *> [1;1;0] *> W3 *> R).
Proof.
  eexists. split; intros l.
  - exact (digC2h_upd l R false k).
  - exact (locA l (W2^^(k+1) *> [0;1;0] *> [1;1;0] *> W3 *> R)).
Qed.

(* type A, a = 2k+2 -> 2k+1 *)
Lemma digC0h_A k (R:side):
  visA ([0] *> W2^^(1+k) *> [0;0;1;0] *> R)
       ([0;1;0] *> W2^^k *> [0;1;0] *> W3 *> [1;1;0] *> R).
Proof.
  eexists. split; intros l.
  - exact (locA l ([1;0] *> W2^^k *> [0;0;1;0] *> R)).
  - exact (digC0h_upd l R true k).
Qed.

(* type B, a = 2k+1 -> 2k *)
Lemma digC0h_B k (R:side):
  visB (MID *> [1;0] *> W2^^k *> [0;0;1;0] *> R)
       (MID *> W2^^k *> [0;1;0] *> W3 *> [1;1;0] *> R).
Proof.
  eexists. split; intros l.
  - exact (digC0h_upd l R false k).
  - exact (locA l (W2^^k *> [0;1;0] *> W3 *> [1;1;0] *> R)).
Qed.

(* ---------------------------------------------------------------- *)
