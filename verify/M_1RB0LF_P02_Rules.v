(* Part 2 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: Rules 0-14 (level-0 toggles, level-1 and level-k updates, level-1 runs, Rule 14).
   Lines 869-1483 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P01_Level1.

Open Scope list.

(* ---------------------------------------------------------------- *)
(* Rule 0: fixE: level-0 head toggle, level 1 in state E *)

(* fixE: <A [1]^3 [0] [1] [0] R  -->+  <A [1]^2 [0] [1] [3] [0] R, R arbitrary *)
Lemma fixE r:
  const 0 <{{A}} PRE *> r -->+ const 0 <{{A}} [1;0;1;0;0;1;0;1;1;1;0;0] *> r.
Proof.
  es.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 1: fixO: level-0 head toggle, level 1 in state O *)

(* fixO (level-0 head toggle, L1 in state O):
   <A [1]^3 [0]^2 [1] [5] r  -->  <A [1]^2 [0] [1] [2] [1] [5] r *)
Lemma fixO r:
  const 0 <{{A}} [1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> r -[ tm ]->+
  const 0 <{{A}} [1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> r.
Proof.
  es.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 2: L1 E->O (update record, the visit stops) *)

(* L1 E->O: <A [1]^2 [0] [1] [3] [0] [1]^p Y  -->  <A [1]^3 [0]^2 [1] [5] [1]^(p-1) Y,  p>=1, Y arbitrary *)
Lemma L1_EO_gen p (Y:side):
  const 0 <{{A}} [1;0;1;0;0;1;0;1;1;1;0;0] *> [1;0]^^(1+p) *> Y -->+
  const 0 <{{A}} [1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> [1;0]^^p *> Y.
Proof. es. Qed.

(* ---------------------------------------------------------------- *)
(* Rule 3: L1 O,P2 -> E (phase II update, stop) *)

(* <A [1]^2 [0] [1] [2] [1] [5] [1]^p [0] [1] [3] [1]^q [0] [1] [3] r,  p = 2(2+k) *)
Definition E0 k q (r:side) :=
  const 0 <{{A}} W2 *> [0] *> [1;0] *> [1;1;0] *> [1;0] *> [1;1;1;1;1;0]
    *> W2^^(2+k) *> MID *> [1;0]^^q *> MID *> r.

Lemma L1_OP2_E k q r:
  E0 k q r -->+ C2 (1+k) (q+6) r.
Proof.
  unfold E0, C2. es.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 4: L1 O,PD -> E,P2 (I->II second step, stop) *)

(* <A [1]^2 [0] [1] [2] [1] [5] [1]^p [0]^2 [1] [5] [1]^s X,  p = 2k+3
   --> <A [1]^3 [0] [1] [0] [1]^p [0] [1] [3] [1]^3 [0] [1] [3] [1]^s X *)
Lemma L1_OPD_E_P2 k s (X:side):
  const 0 <{{A}} W2 *> [0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^(1+k)
    *> [0;0;1;0;1;1;1;1;1;0] *> [1;0]^^s *> X
  -->+
  const 0 <{{A}} [1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(1+k)
    *> [0;1;0;1;1;1;0] *> [1;0;1;0;1;0] *> [0;1;0;1;1;1;0] *> [1;0]^^s *> X.
Proof.
  es.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 5: L1 O,P1 -> E (phase I update, passes one visit to level 2) *)

(* Rule L1 O,P1 -> E: level 1 in O form, phase I.
   <A [1]^2 [0][1][2][1][5] [1]^p [0] [1]^q [0][1][3]^2 [1]^s L2 X
   --> <A [1]^3 [0][1][0] [1]^(p+3) [0] [1]^(q-2) [0][1][3]^2 [1]^(s+2) visit(L2 X)
   The lemma parameters p q k encode p = 2p+1, q = 2q+3, s = 2k+4; level 2 is type A (A then B excursion). *)

Lemma L1_OP1_gen p q k (R1 R2 R3:side):
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  const 0 <{{A}} W2 *> DY1 *> [1;0] *> W2^^p *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^k *> [1] *> R1 -->+
  const 0 <{{A}} PRE *> W2^^(p+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(k+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  es.
  follow HA'.
  es.
  follow HB'.
  es.
Qed.

Definition L1Ocfg p q k (L:list lev) (R:side) :=
  const 0 <{{A}} W2 *> DY1 *> [1;0] *> W2^^p *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^k *> [1] *> door3 *> enc true L R.

(* any q >= 3: the result in explicit form *)
Lemma L1_OP1 p q k L R:
  ok L -> L1Ocfg p q k L R -->+
  const 0 <{{A}} PRE *> W2^^(p+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(k+1) *> [1] *> door3 *> enc true (visit L) R.
Proof.
  intros Hok.
  destruct (visit_spec L Hok R) as [[HA HB] _].
  unfold L1Ocfg.
  rewrite resplit_B.
  exact (L1_OP1_gen p q k _ _ _ HA HB).
Qed.

(* q >= 5: the result is the E form L1cfg of the main file *)
Lemma L1_OP1_cfg p q k L R:
  ok L -> L1Ocfg p (1+q) k L R -->+ L1cfg (1+p) q (k+1) (visit L) R.
Proof.
  intros Hok.
  unfold L1cfg.
  replace (1 + (1 + p)) with (p + 2) by lia.
  exact (L1_OP1 p (1+q) k L R Hok).
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 6: L1 O,P1(q=1) -> E,PD (I->II first step, passes) *)

Lemma L1x_group_gen m k (R1 R2 R3:side):
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  const 0 <{{A}} [1;0;1;0] *> [0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> W2^^k *> [1] *> R1 -->+
  const 0 <{{A}} PRE *> W2^^(m+2) *> DEG *> W2^^(k+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  es.
  follow HA'.
  es.
  follow HB'.
  es.
Qed.

(* L1 O,P1(q=1) -> E,PD:
   <A [1]^2 [0] [1] [2] [1] [5] [1]^(2m+1) [0] [1] [0] [1] [3]^2 [1]^(2k+4) L X
   --> <A [1]^3 [0] [1] [0] [1]^(2m+4) [0]^2 [1] [5] [1]^(2k+6) visit(L X) *)
Definition L1xcfg m k (L:list lev) (R:side) :=
  const 0 <{{A}} [1;0;1;0] *> DEL false false *> body (LO1x m k) false (door3 *> enc true L R).

Definition LDcfg m k (L:list lev) (R:side) :=
  const 0 <{{A}} PRE *> W2^^(m+2) *> DEG *> W2^^(k+1) *> [1] *> door3 *> enc true L R.

Lemma L1x_group m k L R:
  ok L -> L1xcfg m k L R -->+ LDcfg m k (visit L) R.
Proof.
  intros Hok.
  destruct (visit_spec L Hok R) as [[HA HB] _].
  unfold L1xcfg, LDcfg. cbn [DEL body lastrun].
  rewrite resplit_B.
  exact (L1x_group_gen m k _ _ _ HA HB).
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 7: Lk E->O (k>=2, one visit, stop) *)

(* Rule "Lk E->O" (k>=2, one visit, stop).  Level k in state E with first
   run [1]^p (p>=1, any parity), X = [1]^(p-1) REST arbitrary.
   Type A: A excursion then B excursion. *)
Lemma LkEO_A1 (l X:side):
  l {{A}}> door3 *> DEL true true *> [1;0] *> X -->+
  l <{{F}} door1 *> DEL false true *> [1;0] *> X.
Proof.
  unfold door3, door1, DEL. es.
Qed.

Lemma LkEO_A2 (l X:side):
  l {{B}}> door1 *> DEL false true *> [1;0] *> X -->+
  l <{{F}} door1 *> DEL true false *> X.
Proof.
  unfold door1, DEL. es.
Qed.

(* Type B: B excursion (the update) then A excursion (restores type B form). *)
Lemma LkEO_B1 (l X:side):
  l {{B}}> door3 *> DEL false true *> [1;0] *> X -->+
  l <{{F}} door3 *> DEL true false *> X.
Proof.
  unfold door3, DEL. es.
Qed.

Lemma LkEO_B2 (l X:side):
  l {{A}}> door3 *> DEL true false *> X -->+
  l <{{F}} door1 *> DEL false false *> X.
Proof.
  unfold door3, door1, DEL. es.
Qed.

(* The same rule at the level-list form: for an E level the visit stops,
   flips E to O and leaves the rest of the list unchanged. *)
Definition flipEO (x:lev) : lev :=
  match x with
  | LE1 a q s => LO1 a q s
  | LE2 m q r => LO2 m q r
  | LE1x a s => LO1x a s
  | LED a s => LOD a s
  | y => y
  end.

Lemma LkEO_visit x L R:
  isE x = true ->
  visit (x :: L) = flipEO x :: L /\ VA (x :: L) R /\ VB (x :: L) R.
Proof.
  intros H.
  destruct x; cbn in H; try discriminate;
    (split; [ reflexivity | apply visit_spec; exact I ]).
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 8: Lk O,P2 -> E (k>=2, stop) *)

(* Rule "Lk O,P2 -> E" (k >= 2): one visit to an O-state phase-II level
     DEL_t(O) [1]^p [0] [1] [3] [1]^q [0] [1] [3] R
       --> DEL_t(E) [1]^(p-1) [0] [1] [3] [1]^(q+6) [0] [1] [3] R
   with p = 2(2+m) even, p >= 4, q arbitrary (written [1;0]^^q, no parity split).
   A visit = two excursions through the door in front of the delimiter.
   The update excursion enters in B; the head never reads R. *)

Definition P2body m q (R:side) : side := W2^^(2+m) *> MID *> [1;0]^^q *> MID *> R.
Definition P2body' m q (R:side) : side := [1;0] *> W2^^(m+1) *> MID *> [1;0]^^(q+6) *> MID *> R.

(* type A: local A excursion first, then the B update excursion *)
Lemma r8_A_loc (l R:side) m q:
  l {{A}}> door3 *> DEL true false *> P2body m q R -->+
  l <{{F}} door1 *> DEL false false *> P2body m q R.
Proof.
  apply (local_exc l _ false).
Qed.

Lemma r8_A_upd (l R:side) m q:
  l {{B}}> door1 *> DEL false false *> P2body m q R -->+
  l <{{F}} door1 *> DEL true true *> P2body' m q R.
Proof.
  unfold door1, DEL, P2body, P2body'. es.
Qed.

(* type B: B update excursion first, then the local A excursion *)
Lemma r8_B_upd (l R:side) m q:
  l {{B}}> door3 *> DEL false false *> P2body m q R -->+
  l <{{F}} door3 *> DEL true true *> P2body' m q R.
Proof.
  unfold door3, DEL, P2body, P2body'. es.
Qed.

Lemma r8_B_loc (l R:side) m q:
  l {{A}}> door3 *> DEL true true *> P2body' m q R -->+
  l <{{F}} door1 *> DEL false true *> P2body' m q R.
Proof.
  apply (local_exc l _ true).
Qed.

(* the whole visit, in the VA / VB form of the main file *)
Lemma r8_visit m q r L R:
  VA (LO2 (1+m) q r :: L) R /\ VB (LO2 (1+m) q r :: L) R.
Proof.
  apply visit_spec. cbn. lia.
Qed.

(* n-fold version: the rule fires on every second visit of the level
   (the visits in between are the E -> O local visits), so 2n visits take
   p = 2m+2n+4 down to 2m+4 and q from 2q+1 to 2q+6n+1 (level coordinates). *)
Lemma r8_iter2 m q r L:
  Nat.iter 2 visit (LO2 (1+m) q r :: L) = LO2 m (q+3) r :: L.
Proof.
  cbn. f_equal. f_equal. lia.
Qed.

Lemma r8_run n m q r L:
  Nat.iter (2*n) visit (LO2 (n+m) q r :: L) = LO2 m (n*3+q) r :: L.
Proof.
  revert q. induction n as [|n IH]; intros q.
  - reflexivity.
  - replace (2 * S n) with (2*n + 2) by lia.
    rewrite PeanoNat.Nat.iter_add.
    replace (S n + m) with (1 + (n+m)) by lia.
    rewrite r8_iter2, IH.
    f_equal. f_equal. lia.
Qed.

(* every intermediate list satisfies ok, so visit_spec applies at each step *)
Lemma r8_run_ok n m q r L i:
  i < 2*n -> ok (Nat.iter i visit (LO2 (n+m) q r :: L)).
Proof.
  intros Hi.
  destruct (PeanoNat.Nat.Even_or_Odd i) as [[j ->]|[j ->]].
  - replace n with ((n-j) + j) in * by lia.
    replace (n - j + j + m) with (j + (n - j + m)) by lia.
    rewrite r8_run. cbn. lia.
  - replace (2*j+1) with (S (2*j)) by lia. rewrite PeanoNat.Nat.iter_succ.
    replace (n+m) with (j + (n - j + m)) by lia.
    rewrite r8_run. cbn. exact I.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 9: Lk O,PD -> E,P2 (k>=2, stop) *)

(* Rule "Lk O,PD -> E,P2" (level k >= 2, the visit stops at this level).
   before: DEL_t(O) [1]^p [0]^2 [1] [5] [1]^s X        p = 2m+3 odd, p >= 3
   after:  DEL_t(E) [1]^p [0] [1] [3] [1]^3 [0] [1] [3] [1]^s X
   A visit = two excursions through the door (door3 = 0 (10)^3 at rest)
   seven cells left of the delimiter; l (left of the door) and X are never read. *)

(* type-A level: the A excursion only flips the delimiter, the B excursion updates *)
Lemma rule9_A1 (l X:side) m:
  l {{A}}> door3 *> DEL true false *> [1;0] *> W2^^m *> DEG *> X -->+
  l <{{F}} door1 *> DEL false false *> [1;0] *> W2^^m *> DEG *> X.
Proof. unfold door3, door1, DEL. es. Qed.

Lemma rule9_A2 (l X:side) m:
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^(1+m) *> DEG *> X -->+
  l <{{F}} door1 *> DEL true true *> [1;0] *> W2^^(1+m) *> MID *> [1;0] *> W2 *> MID *> X.
Proof. unfold door1, DEL. es. Qed.

(* type-B level: the B excursion updates first, the A excursion restores the delimiter *)
Lemma rule9_B1 (l X:side) m:
  l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^(1+m) *> DEG *> X -->+
  l <{{F}} door3 *> DEL true true *> [1;0] *> W2^^(1+m) *> MID *> [1;0] *> W2 *> MID *> X.
Proof. unfold door3, DEL. es. Qed.

Lemma rule9_B2 (l X:side) m:
  l {{A}}> door3 *> DEL true true *> [1;0] *> W2^^(1+m) *> MID *> [1;0] *> W2 *> MID *> X -->+
  l <{{F}} door1 *> DEL false true *> [1;0] *> W2^^(1+m) *> MID *> [1;0] *> W2 *> MID *> X.
Proof. unfold door3, door1, DEL. es. Qed.

(* the same rule in the level-list interface: one visit turns LOD (2+m) s
   into LE2 m 1 s, for any list L behind it and any R *)
Lemma rule9_visit m s L R:
  VA (LOD (2+m) s :: L) R /\ VB (LOD (2+m) s :: L) R /\
  visit (LOD (2+m) s :: L) = LE2 m 1 s :: L.
Proof.
  destruct (visit_spec (LOD (2+m) s :: L) ltac:(cbn; lia) R) as [HA HB].
  split; [exact HA|]. split; [exact HB|].
  cbn. f_equal. f_equal. lia.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 10: Lk O,P1 -> E (k>=2, passes to level k+1) *)

(* Rule: Lk O,P1 -> E (k>=2, passes to level k+1).
   DEL_t(O) [1]^p [0] [1]^q [0] [1] [3]^2 [1]^s L(k+1) X
   --> DEL_t(E) [1]^(p+3) [0] [1]^(q-2) [0] [1] [3]^2 [1]^(s+2) visit(L(k+1) X)
   with p = 2m+1, q = 2q'+3 >= 3;  s = 2s'+1 (A-type) or s = 2s' (B-type).
   The update excursion enters level k in state B; inside it the head makes
   the whole visit of level k+1 (two excursions, given as hypotheses). *)

(* A-type level (even k): p, q, s odd *)
Lemma rule10_A (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HB HA.
  assert (HB': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HB).
  assert (HA': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HA).
  es.
  follow HB'.
  es.
  follow HA'.
  es.
Qed.

(* B-type level (odd k): p, q odd, s even *)
Lemma rule10_B (l R1 R2 R3:side) m q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  es.
  follow HA'.
  es.
  follow HB'.
  es.
Qed.

(* The same rule at the level of the list encoding: the update excursion of
   an O-state phase-I level (q' >= 0, i.e. q >= 3), for any list L behind it
   on which a visit is valid.  The result is LE1 (q >= 5) or LE1x (q = 3). *)
Lemma rule10_enc_A m q s L R:
  VB L R ->
  forall l, l {{B}}> mid true (LO1 m q s :: L) R -->+
            l <{{F}} door1 *> enc true (visit (LO1 m q s :: L)) R.
Proof.
  intros [HB1 HB2] l.
  destruct q as [|q]; cbn [mid enc encD visit isE DEL body lastrun negb];
  replace (1 + (m + 1)) with (m + 2) by lia;
  rewrite resplit_A;
  [ exact (rule10_A l _ _ _ m 0 s HB1 HB2)
  | exact (rule10_A l _ _ _ m (S q) s HB1 HB2) ].
Qed.

Lemma rule10_enc_B m q s L R:
  VA L R ->
  forall l, l {{B}}> door3 *> enc false (LO1 m q s :: L) R -->+
            l <{{F}} mid false (LO1 m q s :: L) R.
Proof.
  intros [HA1 HA2] l.
  destruct q as [|q]; cbn [mid enc encD visit isE DEL body lastrun negb];
  replace (1 + (m + 1)) with (m + 2) by lia;
  rewrite resplit_B;
  [ exact (rule10_B l _ _ _ m 0 s HA1 HA2)
  | exact (rule10_B l _ _ _ m (S q) s HA1 HA2) ].
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 11: Lk O,P1(q=1) -> E,PD (k>=2, passes) *)

(* Rule: Lk O,P1(q=1) -> E,PD (k>=2, passes).
   DEL_t(O) [1]^p [0] [1] [0] [1] [3]^2 [1]^s L(k+1) X
     --> DEL_t(E) [1]^(p+3) [0]^2 [1] [5] [1]^(s+2) visit(L(k+1) X)
   p = 2m+1.  One visit = two excursions through the door in front of
   the level; the inner visit to L(k+1) is abstracted as hypotheses. *)

(* type A: p, s odd (last run [1]^(2s+1) ... written [1;0] W2^^s [1]) *)
Lemma rule11_A (R1 R2 R3:side) m s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  let T := [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 in
  (forall l, l {{A}}> door3 *> DEL true false *> T -->+ l <{{F}} door1 *> DEL false false *> T) /\
  (forall l, l {{B}}> door1 *> DEL false false *> T -->+
     l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> DEG *> [1;0] *> W2^^(s+2) *> [1] *> R3).
Proof.
  intros HB HA T. split; intros l.
  - apply local_exc.
  - unfold T. es.
    follow (fun l => progress_evstep _ _ _ (HB l)).
    es.
    follow (fun l => progress_evstep _ _ _ (HA l)).
    es.
Qed.

(* type B: p odd, s even (last run written W2^^s [1]) *)
Lemma rule11_B (R1 R2 R3:side) m s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  let T' := W2^^(m+2) *> DEG *> W2^^(s+2) *> [1] *> R3 in
  (forall l, l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> W2^^s *> [1] *> R1 -->+
     l <{{F}} door3 *> DEL true true *> T') /\
  (forall l, l {{A}}> door3 *> DEL true true *> T' -->+ l <{{F}} door1 *> DEL false true *> T').
Proof.
  intros HA HB T'. split; intros l.
  - unfold T'. es.
    follow (fun l => progress_evstep _ _ _ (HA l)).
    es.
    follow (fun l => progress_evstep _ _ _ (HB l)).
    es.
  - apply local_exc.
Qed.

(* the same rule in the level-list encoding: a visit to LO1x m s :: L
   produces LED (m+1) (s+1) :: visit L, for both types *)
Lemma rule11_list m s L R:
  ok L -> VA (LO1x m s :: L) R /\ VB (LO1x m s :: L) R.
Proof.
  intros Hok. apply visit_spec. exact Hok.
Qed.

Lemma rule11_visit m s L: visit (LO1x m s :: L) = LED (m+1) (s+1) :: visit L.
Proof. reflexivity. Qed.

(* ---------------------------------------------------------------- *)
(* Rule 12: L1 phase I per group (AE record to AE record) *)

(* Rule "L1 phase I per group": in [1]-counts
     <A PRE [1]^a [0] [1]^b [0] [1] [3]^2 [1]^c X
   with a = 2a'+2, b = 2b'+3 (b>=5 <-> 1 <= b'), c = 2k+4, X = enc true L R,
   goes to (a+2, b-2, c+2, X' = enc true (visit L) R).
   In L1cfg: W2^^(1+a') = [1]^a, [1;0] W2^^(1+b') = [1]^b,
   W2^^k [1] door3 = [1]^c followed by X. *)

Lemma rule12_step a b k L R:
  ok L -> L1cfg a (1+b) k L R -->+ L1cfg (1+a) b (k+1) (visit L) R.
Proof.
  intros Hok.
  destruct (visit_spec L Hok R) as [[HA HB] _].
  unfold L1cfg.
  replace (1 + (1 + a)) with (a + 2) by lia.
  rewrite resplit_B.
  exact (L1_group_gen a (1+b) k _ _ _ HA HB).
Qed.

Lemma rule12_step' a b k L R:
  ok L -> L1cfg a (1+b) k L R -->* L1cfg (1+a) b (k+1) (visit L) R.
Proof.
  intros Hok. apply progress_evstep, rule12_step, Hok.
Qed.

Lemma rule12_run n a b k L R:
  (forall i, i < n -> ok (Nat.iter i visit L)) ->
  L1cfg a (n+b) k L R -->* L1cfg (n+a) b (k+n) (Nat.iter n visit L) R.
Proof.
  revert a k L.
  induction n as [|n IH]; intros a k L Hok.
  - cbn. replace (k+0) with k by lia. finish.
  - replace (S n + b) with (1 + (n + b)) by lia.
    follow (rule12_step' a (n+b) k L R (Hok 0%nat ltac:(lia))).
    replace (S n + a) with (n + (1 + a)) by lia.
    replace (k + S n) with ((k+1) + n) by lia.
    replace (Nat.iter (S n) visit L) with (Nat.iter n visit (visit L))
      by (cbn; apply iter_shift).
    apply IH. intros i Hi.
    rewrite iter_shift.
    apply (Hok (S i)). lia.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 13: L1 phase II per group *)

(* a = 2k+5 >= 5 odd  -->  a-2 = 2k+3, b -> b+6 *)
Lemma L1_phaseII_step k b r:
  C2 (2+k) b r -->+ C2 (1+k) (6+b) r.
Proof. es. Qed.

Lemma L1_phaseII_step' k b r:
  C2 (2+k) b r -->* C2 (1+k) (6+b) r.
Proof. apply progress_evstep, L1_phaseII_step. Qed.

(* n-fold: a = 2(n+k)+3 --> a = 2k+3, b -> b+6n *)
Lemma L1_phaseII_run n k b r:
  C2 (1+n+k) b r -->* C2 (1+k) (n*6+b) r.
Proof.
  gen b. induction n; intros.
  - finish.
  - replace (1 + S n + k) with (2 + (n + k)) by lia.
    follow L1_phaseII_step'.
    replace (1 + (n + k)) with (1 + n + k) by lia.
    follow IHn.
    replace (n * 6 + (6 + b)) with (S n * 6 + b) by lia.
    finish.
Qed.

(* ---------------------------------------------------------------- *)
(* Rule 14: L1 phase II -> phase I transition (5 records) *)

(* Rule 14: level-1 phase II -> phase I transition (5 left-edge records).

     <A [1]^2 [0] [1] [2] [1] [5] [1]^2 [0] [1] [3] [1]^q [0] [1] [3] [1]^r L2 X
   --(5 records)-->
     <A [1]^3 [0] [1] [0] [1]^4 [0] [1]^(q+6) [0] [1] [3]^2 [1]^(r-2) X''

   q = 2q'+1 odd, r = 2k+4 even; [1]^r L2 X is written W2^^k [1] door3 DEL true e T
   (child of type A, e = E/O form of its delimiter, T = its body and everything behind).
   Record 1 is purely local (it reads only the child's delimiter); records 2-4 do not
   touch the child; record 5 makes two excursions into the child, both entering in B and
   returning in F.  These two excursions rebuild the child and depend on it, so they are
   hypotheses (HA, HB) of the generic lemmas, like L1_group_gen. *)

(* [1]^2 [0] [1] [2] [1] [5] [1]^2 [0] [1] [3] *)
Notation PRE2 := [1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0].
(* PRE [1]^2 [0] *)
Notation PRE3 := [1;0;1;0;1;0;0;1;0;0;1;0;1;0;0].
(* the door segment of the child after record 1 *)
Notation YE := [0;1;0;1;1;1;0;1;1;1;0;0].                    (* [0] [1] [3]^2 [0] *)
Notation YO := [0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0].        (* [0] [1] [3] [2] [1] [5] *)

Definition R14in (e:bool) q k (T:side) :=
  const 0 <{{A}} PRE2 *> [1;0] *> W2^^q *> MID *> W2^^k *> [1] *> door3 *> DEL true e *> T.

Definition R14out q k (Y:side) :=
  const 0 <{{A}} PRE *> W2^^2 *> [0] *> [1;0] *> W2^^(q+3) *> MID2 *> W2^^(k+1) *> Y.

(* record 1, child with E delimiter [0] [1] [0] *)
Lemma R14_first_E q k (T:side):
  R14in true q k T -->+
  const 0 <{{A}} PRE3 *> [1;0] *> W2^^(q+4) *> [0] *> [1;0] *> W2^^(k+1) *> YE *> T.
Proof. unfold R14in, DEL, door3. es. Qed.

(* record 1, child with O delimiter [0]^2 [1] [5] *)
Lemma R14_first_O q k (T:side):
  R14in false q k T -->+
  const 0 <{{A}} PRE3 *> [1;0] *> W2^^(q+4) *> [0] *> [1;0] *> W2^^(k+1) *> YO *> T.
Proof. unfold R14in, DEL, door3. es. Qed.

(* records 2-5, for any right part Y0 that answers two B-excursions *)
Lemma R14_rest q k (Y0 Y1 Y2:side):
  (forall l, l {{B}}> Y0 -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> Y1 -->+ l <{{F}} Y2) ->
  const 0 <{{A}} PRE3 *> [1;0] *> W2^^(q+4) *> [0] *> [1;0] *> W2^^(k+1) *> Y0 -->+
  R14out q k Y2.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{B}}> Y0 -->* l <{{F}} Y1) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> Y1 -->* l <{{F}} Y2) by (intros; apply progress_evstep, HB).
  unfold R14out.
  es.
  follow HA'.
  es.
  follow HB'.
  es.
Qed.

(* the whole transition *)
Lemma R14_E q k (T Y1 Y2:side):
  (forall l, l {{B}}> YE *> T -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> Y1 -->+ l <{{F}} Y2) ->
  R14in true q k T -->+ R14out q k Y2.
Proof.
  intros HA HB.
  eapply progress_trans; [ apply R14_first_E | exact (R14_rest q k _ _ _ HA HB) ].
Qed.

Lemma R14_O q k (T Y1 Y2:side):
  (forall l, l {{B}}> YO *> T -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> Y1 -->+ l <{{F}} Y2) ->
  R14in false q k T -->+ R14out q k Y2.
Proof.
  intros HA HB.
  eapply progress_trans; [ apply R14_first_O | exact (R14_rest q k _ _ _ HA HB) ].
Qed.

(* first excursion for an E child whose body starts with [1] (LE1, LE2, LE1x, LED):
   [0] [1] [3]^2 [0] [1]^(n+1) -> [0] [1]^3 [0] [1] [3] [1]^n *)
Lemma R14_excE1 (l T:side):
  l {{B}}> YE *> [1;0] *> T -->+ l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> T.
Proof. es. Qed.
