(* Part 10 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: lockstep lemmas (MG6 frontier family, slopes) and dual analysis track A (P0 absorption, POP, P2 cone).
   Lines 7315-8168 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P09_Good5.

Open Scope list.

(* Lockstep lemmas for the MG6 final-segment (frontier) family.

   Fin-family word (subtree right of a door, visited with first excursion
   type ta; ta = false is the B-first orbit):
     P0 level   O form  P0O ta o m q s J  = O [1]^(2m+1) [0] [1]^(2q+6) [0] [1]^(2s+4) J
                E form  P0E ta o m q s J  = E [1]^(2m+4) [0] [1]^(2q+4) [0] [1]^(2s+4) J
     final junk (type o, the parity of the P0 last run; o = false is the
     real B-type junk with delimiters h4 = [0][1][3][0], h5 = [0][1][2][1][5])
                h4 phase  P2rEf o mx y T = h4 [1]^(2mx+1) [0] [1] [3] [1]^(1+y) T
                h5 phase  P2rOf o mx y T = h5 [1]^(2mx+4) [0] [1] [3] [1]^(1+y) T
     T arbitrary (frozen tail).
   lockN_runs states the result in run lengths p = 2m+1, Q = 2q+6, r = 2s+4,
   x = 2mx+1, y = 1+y0 (O,h4 phase).  The analysis notes use q = Q-6 for the
   P0 q-parameter; their condition q >= 4 is the index condition q >= 2 here. *)

(* chains of visits of a fixed type *)
Inductive VnT (ta:bool) : nat -> side -> side -> Prop :=
| VnT0 X : VnT ta 0 X X
| VnTS n X Y Z : VisT ta X Y -> VnT ta n Y Z -> VnT ta (S n) X Z.

Lemma VnT_trans ta n k X Y Z : VnT ta n X Y -> VnT ta k Y Z -> VnT ta (n+k) X Z.
Proof.
  intros H1 H2. induction H1 as [X|n X Y' Z' H H1 IH].
  - exact H2.
  - cbn. eapply VnTS; [ exact H | exact (IH H2) ].
Qed.

(* ---------------------------------------------------------------- *)
(* Target 1: P0 lockstep, the four single visits *)

Lemma lock_v1 ta o m q s mx y (T:side):
  VisT ta (P0O ta o m (1+q) s (P2rEf o (2+mx) y T))
          (P0E ta o m (1+q) (s+1) (P2rOf o mx y T)).
Proof. apply P0O_visit. apply stepP2rE. Qed.

Lemma lock_v2 ta o m q s (J:side):
  VisT ta (P0E ta o m (1+q) s J) (P0O ta o (1+m) q s J).
Proof. apply P0E_visit. Qed.

Lemma lock_v3 ta o m q s mx y (T:side):
  VisT ta (P0O ta o m q s (P2rOf o mx y T))
          (P0E ta o m q (s+1) (P2rEf o (mx+1) (y+6) T)).
Proof. apply P0O_visit. apply stepP2rO. Qed.

(* the four visits (O,h4) -> (E,h5) -> (O,h5) -> (E,h4) -> (O,h4) *)
Lemma lock4 ta o m q s mx y (T:side):
  VnT ta 4 (P0O ta o m (2+q) s (P2rEf o (2+mx) y T))
           (P0O ta o (2+m) q (s+2) (P2rEf o (1+mx) (y+6) T)).
Proof.
  eapply VnTS. { exact (lock_v1 ta o m (1+q) s mx y T). }
  eapply VnTS. { exact (lock_v2 ta o m (1+q) (s+1) _). }
  eapply VnTS. { exact (lock_v3 ta o (1+m) (1+q) (s+1) mx y T). }
  eapply VnTS. { exact (lock_v2 ta o (1+m) q (s+1+1) _). }
  replace (1+(1+m)) with (2+m) by lia.
  replace (s+1+1) with (s+2) by lia.
  replace (mx+1) with (1+mx) by lia.
  apply VnT0.
Qed.

(* n-fold lockstep *)
Theorem lockN ta o n: forall m q s mx y (T:side),
  VnT ta (4*n) (P0O ta o m (2*n+q) s (P2rEf o (1+n+mx) y T))
               (P0O ta o (m+2*n) q (s+2*n) (P2rEf o (1+mx) (y+6*n) T)).
Proof.
  induction n as [|n IH]; intros m q s mx y T.
  - replace (m+2*0) with m by lia. replace (s+2*0) with s by lia.
    replace (y+6*0) with y by lia. replace (1+0+mx) with (1+mx) by lia.
    apply VnT0.
  - replace (4 * S n) with (4 + 4*n) by lia.
    replace (2 * S n + q) with (2 + (2*n+q)) by lia.
    replace (1 + S n + mx) with (2 + (n+mx)) by lia.
    eapply VnT_trans. { exact (lock4 ta o m (2*n+q) s (n+mx) y T). }
    replace (1 + (n+mx)) with (1+n+mx) by lia.
    replace (m + 2 * S n) with ((2+m) + 2*n) by lia.
    replace (s + 2 * S n) with ((s+2) + 2*n) by lia.
    replace (y + 6 * S n) with ((y+6) + 6*n) by lia.
    apply IH.
Qed.

(* the same statement in run lengths, with the conserved quantities *)
Definition finO ta o m q s mx y0 (T:side) : side := P0O ta o m q s (P2rEf o mx y0 T).

Theorem lockN_runs ta o n m q s mx y0 (T:side):
  let p := 2*m+1 in let Q := 2*(2*n+q)+6 in let r := 2*s+4 in
  let x := 2*(1+n+mx)+1 in let y := 1+y0 in
  let p' := 2*(m+2*n)+1 in let Q' := 2*q+6 in let r' := 2*(s+2*n)+4 in
  let x' := 2*(1+mx)+1 in let y' := 1+(y0+6*n) in
  VnT ta (4*n) (finO ta o m (2*n+q) s (1+n+mx) y0 T) (finO ta o (m+2*n) q (s+2*n) (1+mx) (y0+6*n) T) /\
  p' = p + 4*n /\ Q' + 4*n = Q /\ r' = r + 4*n /\ x' + 2*n = x /\ y' = y + 6*n /\
  p' + Q' = p + Q /\ r' + Q' = r + Q /\ 2*x' + Q = 2*x + Q' /\ 3*x' + y' = 3*x + y /\
  Q' mod 4 = Q mod 4.
Proof.
  intros p Q r x y p' Q' r' x' y'.
  split. { exact (lockN ta o n m q s mx y0 T). }
  subst p Q r x y p' Q' r' x' y'.
  repeat split; try lia.
  replace (2 * (2 * n + q) + 6) with ((2*q+6) + n*4) by lia.
  rewrite Nat.Div0.mod_add. reflexivity.
Qed.

(* ---------------------------------------------------------------- *)
(* Target 2 (level-list form): the clock of one normal level whose child is
   an arbitrary side C.  The level is visited with type ta; its child gets
   visits of type negb ta exactly at the passes, and these child visits are
   given as a chain hypothesis (any child behaviour).  Phase II freezes the
   child.  Counts in lev coordinates:
     LE1 a q s  = E [1]^(2a+2) [0] [1]^(2q+3) [0] [1] [3]^2 <last run s>
     LE2 m q r  = E [1]^(2m+5) [0] [1] [3] [1]^(2q+1) [0] [1] [3] <last run r>
     LO2 m q r  = O [1]^(2m+4) [0] [1] [3] [1]^(2q+1) [0] [1] [3] <last run r> *)

Definition lv (ta:bool) (x:lev) (C:side) : side := enc ta [x] C.

Lemma lv_visit ta x y C C':
  visit [x] = [y] -> okg [x] -> tailc ta [x] C C' -> VisT ta (lv ta x C) (lv ta y C').
Proof.
  intros Hv Hok Ht. unfold lv. rewrite <- Hv.
  exact (visit_gen [x] ta C C' Hok Ht).
Qed.

Lemma VnT_one ta X Y : VisT ta X Y -> VnT ta 1 X Y.
Proof. intros H. eapply VnTS; [ exact H | apply VnT0 ]. Qed.

(* phase I, one pass: E -> O (no pass), O -> E (pass to the child) *)
Lemma ph1_step ta a q s C C':
  VisT (negb ta) C C' ->
  VnT ta 2 (lv ta (LE1 a (S q) s) C) (lv ta (LE1 (a+1) q (s+1)) C').
Proof.
  intros HC.
  eapply VnTS. { eapply (lv_visit ta (LE1 a (S q) s) _ C C); [ reflexivity | exact I | reflexivity ]. }
  eapply VnTS. { eapply (lv_visit ta (LO1 a (S q) s) _ C C'); [ reflexivity | exact I | exact HC ]. }
  apply VnT0.
Qed.

Theorem ph1_run ta n: forall a q s C C',
  VnT (negb ta) n C C' ->
  VnT ta (2*n) (lv ta (LE1 a (n+q) s) C) (lv ta (LE1 (a+n) q (s+n)) C').
Proof.
  induction n as [|n IH]; intros a q s C C' HC.
  - inversion HC; subst. replace (a+0) with a by lia. replace (s+0) with s by lia. apply VnT0.
  - inversion HC as [|n' X Y Z H1 H2]; subst.
    replace (2 * S n) with (2 + 2*n) by lia.
    replace (S n + q) with (S (n+q)) by lia.
    eapply VnT_trans. { exact (ph1_step ta a (n+q) s C Y H1). }
    replace (a + S n) with ((a+1) + n) by lia.
    replace (s + S n) with ((s+1) + n) by lia.
    exact (IH (a+1) q (s+1) Y C' H2).
Qed.

(* end of phase I and the I->II transition: 6 visits, 2 passes *)
Theorem ph12 ta a s C C1 C2:
  VisT (negb ta) C C1 -> VisT (negb ta) C1 C2 ->
  VnT ta 6 (lv ta (LE1 a 0 s) C) (lv ta (LE2 a 1 (s+2)) C2).
Proof.
  intros H1 H2.
  eapply VnTS. { eapply (lv_visit ta (LE1 a 0 s) _ C C); [ reflexivity | exact I | reflexivity ]. }
  eapply VnTS. { eapply (lv_visit ta (LO1 a 0 s) _ C C1); [ reflexivity | exact I | exact H1 ]. }
  eapply VnTS. { eapply (lv_visit ta (LE1x (a+1) (s+1)) _ C1 C1); [ reflexivity | exact I | reflexivity ]. }
  eapply VnTS. { eapply (lv_visit ta (LO1x (a+1) (s+1)) _ C1 C2); [ reflexivity | exact I | exact H2 ]. }
  eapply VnTS. { eapply (lv_visit ta (LED (a+1+1) (s+1+1)) _ C2 C2); [ reflexivity | exact I | reflexivity ]. }
  eapply VnTS. { eapply (lv_visit ta (LOD (a+1+1) (s+1+1)) _ C2 C2); [ reflexivity | cbn; lia | reflexivity ]. }
  replace (a+1+1-2) with a by lia. replace (s+1+1) with (s+2) by lia.
  apply VnT0.
Qed.

(* phase II: the child is frozen *)
Theorem ph2_run ta n: forall m q r C,
  VnT ta (2*n) (lv ta (LE2 (n+m) q r) C) (lv ta (LE2 m (q+3*n) r) C).
Proof.
  induction n as [|n IH]; intros m q r C.
  - replace (q+3*0) with q by lia. apply VnT0.
  - replace (2 * S n) with (2 + 2*n) by lia.
    eapply VnTS. { eapply (lv_visit ta (LE2 (S n + m) q r) _ C C); [ reflexivity | exact I | reflexivity ]. }
    eapply VnTS. { eapply (lv_visit ta (LO2 (S n + m) q r) _ C C); [ reflexivity | cbn; lia | reflexivity ]. }
    replace (S n + m - 1) with (n+m) by lia.
    replace (q + 3 * S n) with ((q+3) + 3*n) by lia.
    apply IH.
Qed.

(* the whole clock from E,P1 to the last phase-II form O,P2 with m = 0 *)
Theorem level_clock ta a q s C C':
  VnT (negb ta) (q+2) C C' ->
  VnT ta (2*a + 4*q + 7) (lv ta (LE1 a q s) C) (lv ta (LO2 0 (1+3*(a+q)) (s+q+2)) C').
Proof.
  intros HC.
  replace (q+2) with (q+1+1) in HC by lia.
  (* split the child chain *)
  assert (Hsplit: forall k n X Z, VnT (negb ta) (n+k) X Z ->
            exists Y, VnT (negb ta) n X Y /\ VnT (negb ta) k Y Z).
  { intros k n. induction n as [|n IH]; intros X Z H.
    - exists X. split; [ apply VnT0 | exact H ].
    - inversion H as [|n' X' Y Z' H1 H2]; subst.
      destruct (IH Y Z H2) as [W [HW1 HW2]].
      exists W. split; [ eapply VnTS; [ exact H1 | exact HW1 ] | exact HW2 ]. }
  destruct (Hsplit 2 q C C') as [C0 [HA HB]]. { replace (q+2) with (q+1+1) by lia. exact HC. }
  inversion HB as [|n1 X1 C1 Z1 HB1 HB2]; subst.
  inversion HB2 as [|n2 X2 C2 Z2 HB3 HB4]; subst.
  inversion HB4; subst.
  replace (2*a + 4*q + 7) with (2*q + (6 + (2*(a+q) + 1))) by lia.
  eapply VnT_trans. { pose proof (ph1_run ta q a 0 s C C0 HA) as H1r. rewrite Nat.add_0_r in H1r. exact H1r. }
  eapply VnT_trans. { exact (ph12 ta (a+q) (s+q) C0 C1 C' HB1 HB3). }
  eapply VnT_trans. { pose proof (ph2_run ta (a+q) 0 1 (s+q+2) C') as H2r. rewrite Nat.add_0_r in H2r. exact H2r. }
  apply VnT_one.
  replace (s+q+2) with (s+q+2) by lia.
  eapply (lv_visit ta (LE2 0 (1+3*(a+q)) (s+q+2)) _ C' C'); [ reflexivity | exact I | reflexivity ].
Qed.

(* pure arithmetic: the top cycle map (Q,R) -> (3Q+8, R+Q-3) has
   Q_k + 4 = 3^k (Q_0 + 4).  (The map itself is verified data, not proven.) *)
Fixpoint topQ (k Q0:nat) : nat := match k with O => Q0 | S k' => 3 * topQ k' Q0 + 8 end.

Lemma topQ_closed k Q0 : topQ k Q0 + 4 = 3^k * (Q0 + 4).
Proof.
  induction k as [|k IH]; cbn [topQ Nat.pow].
  - lia.
  - nia.
Qed.

(* ---------------------------------------------------------------- *)
(* Target 5: pure arithmetic of the constant-free asymptotic slope maps
   s -> -3 (2B+s) / (A+s) for (A,B) in {(7,4), (9/2,23/12), (25/2,29/4)}. *)

Require Import QArith Qfield Lqa.
Section LockstepSlopes.
Local Open Scope Q_scope.

Lemma slope_gen (A B s : Q):
  -4 <= s <= 1 -> (9#2) <= A -> 6*B - 4*A <= -4 -> 16 <= 6*B + A ->
  -4 <= -3 * (2*B + s) / (A + s) <= 1.
Proof.
  intros [H1 H2] HA HB1 HB2.
  assert (Hd: 0 < A + s) by Lqa.lra.
  assert (Hn: ~ A + s == 0) by Lqa.lra.
  set (y := -3 * (2*B + s) / (A + s)).
  assert (Hy: y * (A + s) == -3 * (2*B + s)) by (unfold y; field; exact Hn).
  clearbody y.
  split.
  - destruct (Qlt_le_dec y (-4)) as [H|H]; [ exfalso | exact H ].
    assert (Hm: 0 < (-4 - y) * (A + s)) by (apply Qmult_lt_0_compat; Lqa.lra).
    assert (E: (-4 - y) * (A + s) == -4 * (A + s) - y * (A + s)) by ring.
    rewrite Hy in E. rewrite E in Hm. clear Hy E. Lqa.lra.
  - destruct (Qlt_le_dec 1 y) as [H|H]; [ exfalso | exact H ].
    assert (Hm: 0 < (y - 1) * (A + s)) by (apply Qmult_lt_0_compat; Lqa.lra).
    assert (E: (y - 1) * (A + s) == y * (A + s) - (A + s)) by ring.
    rewrite Hy in E. rewrite E in Hm. clear Hy E. Lqa.lra.
Qed.

Lemma slope_E (s:Q): -4 <= s <= 1 -> -4 <= -3 * (2*4 + s) / (7 + s) <= 1.
Proof. intros H. apply slope_gen; [ exact H | Lqa.lra | Lqa.lra | Lqa.lra ]. Qed.

Lemma slope_F45 (s:Q): -4 <= s <= 1 -> -4 <= -3 * (2*(23#12) + s) / ((9#2) + s) <= 1.
Proof. intros H. apply slope_gen; [ exact H | Lqa.lra | Lqa.lra | Lqa.lra ]. Qed.

Lemma slope_F125 (s:Q): -4 <= s <= 1 -> -4 <= -3 * (2*(29#4) + s) / ((25#2) + s) <= 1.
Proof. intros H. apply slope_gen; [ exact H | Lqa.lra | Lqa.lra | Lqa.lra ]. Qed.

End LockstepSlopes.


(* ================================================================ *)
(* Dual analysis, track A (merged from scratch_dual_A.v and P2cone.v). *)
(* ================================================================ *)
(* the QArith import of LockstepSlopes above opened Q_scope globally *)
Close Scope Q_scope.

(* TRACK A step 3.  Stage P0-absorption: a P0 level in O form whose last run
   is followed directly by a [3]-stack [3]^(4+n) absorbs the visit:
   [1]^(2m+1) [0] [1]^(2b+2) [0] <last s> [3]^(4+n)
   -> E [1]^(2m+4) [0] [1]^(2b) [0] <last s+12> [3]^n.  *)

Lemma p0a_upd1_o (l R:side) m b s n:
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^m *> [0] *> W2^^(3+b) *> [0] *> [1;0] *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> [0] *> W2^^(2+b) *> [0] *> [1;0] *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.
Lemma p0a_upd1_e (l R:side) m b s n:
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^m *> [0] *> W2^^(3+b) *> [0] *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> [0] *> W2^^(2+b) *> [0] *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.
Lemma p0a_upd3_o (l R:side) m b s n:
  l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^m *> [0] *> W2^^(3+b) *> [0] *> [1;0] *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(m+2) *> [0] *> W2^^(2+b) *> [0] *> [1;0] *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.
Lemma p0a_upd3_e (l R:side) m b s n:
  l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^m *> [0] *> W2^^(3+b) *> [0] *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(m+2) *> [0] *> W2^^(2+b) *> [0] *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

(* P0 absorption forms; o = parity of the last run *)
Definition P0AO (ta o:bool) m b s n (R:side) : side :=
  DEL ta false *> [1;0] *> W2^^m *> [0] *> W2^^(2+b) *> [0] *> lro o s (W3^^n *> R).
Definition P0AE (ta o:bool) a b s n (R:side) : side :=
  DEL ta true *> W2^^(1+a) *> [0] *> W2^^(2+b) *> [0] *> lro o s (W3^^n *> R).

Theorem P0abs_O ta o m b s n (R:side):
  VisT ta (P0AO ta o m (1+b) s (4+n) R) (P0AE ta o (m+1) b (s+6) n R).
Proof.
  unfold P0AO, P0AE, lro. replace (1+(m+1)) with (m+2) by lia.
  replace (2+(1+b)) with (3+b) by lia.
  destruct ta, o; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (p0a_upd1_o l R m b s n).
  - exact (local_exc l _ false).
  - exact (p0a_upd1_e l R m b s n).
  - exact (p0a_upd3_o l R m b s n).
  - exact (local_exc l _ true).
  - exact (p0a_upd3_e l R m b s n).
  - exact (local_exc l _ true).
Qed.

Theorem P0abs_E ta o a b s n (R:side):
  VisT ta (P0AE ta o a b s n R) (P0AO ta o a b s n R).
Proof.
  unfold P0AO, P0AE. change (W2^^(1+a)) with ([1;0] ++ ([1;0] ++ W2^^a)).
  rewrite !Str_app_assoc. exact (digE_T ta _).
Qed.

(* the P0-absorption loop: two visits, stack -4, middle run -2, last run +12 *)
Theorem P0abs_cycle ta o m b s n (R:side):
  VnT ta 2 (P0AO ta o m (1+b) s (4+n) R) (P0AO ta o (m+1) b (s+6) n R).
Proof.
  eapply VnTS. { exact (P0abs_O ta o m b s n R). }
  eapply VnTS. { exact (P0abs_E ta o (m+1) b (s+6) n R). }
  apply VnT0.
Qed.

Theorem P0abs_run ta o k: forall m b s n (R:side),
  VnT ta (2*k) (P0AO ta o m (k+b) s (4*k+n) R) (P0AO ta o (m+k) b (s+6*k) n R).
Proof.
  induction k as [|k IH]; intros m b s n R.
  - replace (m+0) with m by lia. replace (s+6*0) with s by lia. apply VnT0.
  - replace (2 * S k) with (2 + 2*k) by lia.
    replace (S k + b) with (1 + (k+b)) by lia.
    replace (4 * S k + n) with (4 + (4*k+n)) by lia.
    eapply VnT_trans. { exact (P0abs_cycle ta o m (k+b) s (4*k+n) R). }
    replace (m + S k) with ((m+1)+k) by lia.
    replace (s + 6 * S k) with ((s+6) + 6*k) by lia.
    apply IH.
Qed.


(* ---------------------------------------------------------------- *)
(* n-fold runs of the digestion stage loops of the main file, i.e. the stage
   rules of the step-1 analysis:
     PUSH   = DIG-C (stepC):   head +2, run in front of the stack -4, stack +2
     PUSH0  = DIG-H (stepH):   head -2, stack +2
     POP    = DIG-P3 (stepP3O/stepP3E): per 2 visits head +16, stack -6
     P1-head absorption = DIG-P4 (stepP4O/stepP4E): per 2 visits
              head +2, q-run +18, stack -8 (4q+9n conserved). *)

Theorem PUSH_run ta n: forall k W j (R:side),
  VnT ta n (Cform ta k W (2*n+j) R) (Cform ta (k+n) W j (W3^^(2*n) *> R)).
Proof.
  induction n as [|n IH]; intros k W j R.
  - replace (k+0) with k by lia. cbn. apply VnT0.
  - replace (2 * S n + j) with (2 + (2*n+j)) by lia.
    eapply VnTS. { exact (stepC ta k W (2*n+j) R). }
    replace (k + S n) with ((k+1)+n) by lia.
    replace (W3^^(2 * S n) *> R) with (W3^^(2*n) *> (W3^^2 *> R)).
    + apply IH.
    + rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia.
Qed.

Theorem PUSH0_run ta n: forall k (R:side),
  VnT ta n (Hform ta (n+k) R) (Hform ta k (W3^^(2*n) *> R)).
Proof.
  induction n as [|n IH]; intros k R.
  - cbn. apply VnT0.
  - replace (S n + k) with (1 + (n+k)) by lia.
    eapply VnTS. { exact (stepH ta (n+k) R). }
    replace (W3^^(2 * S n) *> R) with (W3^^(2*n) *> (W3^^2 *> R)).
    + apply IH.
    + rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia.
Qed.

Theorem POP_run ta n: forall k y (R:side),
  VnT ta (2*n) (P3Of ta k (6*n+y) R) (P3Of ta (k+8*n) y R).
Proof.
  induction n as [|n IH]; intros k y R.
  - replace (k+8*0) with k by lia. apply VnT0.
  - replace (2 * S n) with (2 + 2*n) by lia.
    eapply VnTS. { exact (stepP3O ta k (6*S n+y) R). }
    eapply VnTS. { replace (6 * S n + y) with (6 + (6*n+y)) by lia.
                   exact (stepP3E ta (k+8) (6*n+y) R). }
    replace (k + 8 * S n) with ((k+8) + 8*n) by lia.
    apply IH.
Qed.

Theorem P4_run ta b n: forall k q y (R:side),
  VnT ta (2*n) (P4Of ta b k q (8*n+y) R) (P4Of ta b (k+n) (q+9*n) y R).
Proof.
  induction n as [|n IH]; intros k q y R.
  - replace (k+0) with k by lia. replace (q+9*0) with q by lia. apply VnT0.
  - replace (2 * S n) with (2 + 2*n) by lia.
    eapply VnTS. { exact (stepP4O ta b k q (8*S n+y) R). }
    eapply VnTS. { replace (8 * S n + y) with (8 + (8*n+y)) by lia.
                   exact (stepP4E ta b (k+1) (q+9) (8*n+y) R). }
    replace (k + S n) with ((k+1)+n) by lia.
    replace (q + 9 * S n) with ((q+9) + 9*n) by lia.
    apply IH.
Qed.


(* ---------------------------------------------------------------- *)
(* POP_END: the POP loop (P3Of) ends with c = 1..6 [3]s in front of the next
   stack separator [2]; the exit visit gives the head form of the table
   (one lemma per c, both level types; O head [1]^(2k)).
     c=1: E [1]^(2k+6) [0] [1]^14 [3]^x         (P4 head, consumes 6 of next entry)
     c=2: E [1]^(2k+7) [0] [1] [3] [1]^4 [3]^x  (P2r head)
     c=3: E [1]^(2k+12) [0] [1]^4 [3]^x
     c=4: E [1]^(2k+14) [0] [1]^2 [3]^x
     c=5: E [1]^(2k+16) [0] [3]^x
     c=6: E [1]^(2k+17) [2] [3]^x                                    *)

Lemma pe1_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^1 *> [1;1;0] *> W3^^(6+x) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(k+3) *> [0] *> W2^^7 *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.

Lemma pe1_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^1 *> [1;1;0] *> W3^^(6+x) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(k+3) *> [0] *> W2^^7 *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_1 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> W3^^1 *> [1;1;0] *> W3^^(6+x) *> R)
          (DEL ta true *> W2^^(k+3) *> [0] *> W2^^7 *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe1_upd1 l R k x).
  - exact (pe1_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

Lemma pe2_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^2 *> [1;1;0] *> W3^^(2+x) *> R -->+
  l <{{F}} door1 *> DEL true true *> [1;0] *> W2^^(k+3) *> MID *> [1;0]^^4 *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.

Lemma pe2_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^2 *> [1;1;0] *> W3^^(2+x) *> R -->+
  l <{{F}} door3 *> DEL true true *> [1;0] *> W2^^(k+3) *> MID *> [1;0]^^4 *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_2 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> W3^^2 *> [1;1;0] *> W3^^(2+x) *> R)
          (DEL ta true *> [1;0] *> W2^^(k+3) *> MID *> [1;0]^^4 *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe2_upd1 l R k x).
  - exact (pe2_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

Lemma pe3_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^3 *> [1;1;0] *> W3^^(2+x) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(k+6) *> [0] *> W2^^2 *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.

Lemma pe3_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^3 *> [1;1;0] *> W3^^(2+x) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(k+6) *> [0] *> W2^^2 *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_3 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> W3^^3 *> [1;1;0] *> W3^^(2+x) *> R)
          (DEL ta true *> W2^^(k+6) *> [0] *> W2^^2 *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe3_upd1 l R k x).
  - exact (pe3_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

Lemma pe4_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^4 *> [1;1;0] *> W3^^(1+x) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(k+7) *> [0] *> W2 *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.

Lemma pe4_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^4 *> [1;1;0] *> W3^^(1+x) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(k+7) *> [0] *> W2 *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_4 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> W3^^4 *> [1;1;0] *> W3^^(1+x) *> R)
          (DEL ta true *> W2^^(k+7) *> [0] *> W2 *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe4_upd1 l R k x).
  - exact (pe4_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

Lemma pe5_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^5 *> [1;1;0] *> W3^^x *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(k+8) *> [0] *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.

Lemma pe5_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^5 *> [1;1;0] *> W3^^x *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(k+8) *> [0] *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_5 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> W3^^5 *> [1;1;0] *> W3^^x *> R)
          (DEL ta true *> W2^^(k+8) *> [0] *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe5_upd1 l R k x).
  - exact (pe5_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

Lemma pe6_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> W3^^6 *> [1;1;0] *> W3^^x *> R -->+
  l <{{F}} door1 *> DEL true true *> [1;0] *> W2^^(k+8) *> [1;1;0] *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.

Lemma pe6_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> W3^^6 *> [1;1;0] *> W3^^x *> R -->+
  l <{{F}} door3 *> DEL true true *> [1;0] *> W2^^(k+8) *> [1;1;0] *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_6 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> W3^^6 *> [1;1;0] *> W3^^x *> R)
          (DEL ta true *> [1;0] *> W2^^(k+8) *> [1;1;0] *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe6_upd1 l R k x).
  - exact (pe6_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

(* ---------------------------------------------------------------- *)
(* P0 q-exhaustion (A-type P0 level, B-type child, even last run).
   The lockstep ends at P0E m 0 s (q-run [1]^4).  Then:
     E [1]^(2m+4) [0] [1]^4 [0] <s>           -> O (local)
     O [1]^(2m+3) [0] [1]^4 [0] <s>  (pass, child AB-order: B then A)
        -> E [1]^(2m+6) [0] [1] [0] <odd last run>
     E -> O (local)
     O [1]^(2m+5) [0] [1] [0] <odd>  (pass, child gets TWO B excursions)
        -> E,PD  [1]^(2m+8) [0]^2 [1] [5] <even last run>
   i.e. the P0 level becomes a PD level (cf. the P1 I->II transition). *)

Lemma exh_upd_v3 (l R1 R2 R3:side) m s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^m *> [0] *> W2^^2 *> [0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> [0] *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  unfold door1; cbn [DEL].
  es.
  follow H1'.
  es.
  follow H2'.
  es.
Qed.

Lemma exh_upd_v5 (l R1 R2 R3:side) m s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> [0] *> [1;0] *> W2^^s *> [1] *> door3 *> R1 -->+
  l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> DEG *> W2^^s *> [1] *> door3 *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  unfold door1, door3; cbn [DEL].
  es.
  follow H1'.
  es.
  follow H2'.
  es.
Qed.

Definition XO1 m s (C:side) : side := DEL true false *> [1;0] *> W2^^m *> [0] *> W2^^2 *> [0] *> W2^^s *> [1] *> door3 *> C.
Definition XE2 a s (C:side) : side := DEL true true *> W2^^(1+a) *> [0] *> [1;0] *> [0] *> [1;0] *> W2^^s *> [1] *> door3 *> C.
Definition XO2 m s (C:side) : side := DEL true false *> [1;0] *> W2^^m *> [0] *> [1;0] *> [0] *> [1;0] *> W2^^s *> [1] *> door3 *> C.
Definition XPD a s (C:side) : side := DEL true true *> W2^^(1+a) *> DEG *> W2^^s *> [1] *> door3 *> C.

Lemma exh_va m s (C:side): VisT true (P0E true false m 0 s C) (XO1 (1+m) s C).
Proof.
  unfold P0E, XO1, lr0. change (W2^^(2+m)) with ([1;0] ++ ([1;0] ++ W2^^(1+m))).
  rewrite !Str_app_assoc. exact (digE_T true _).
Qed.

Lemma exh_vb m s (C C1:side): VisT false C C1 -> VisT true (XO1 m s C) (XE2 (m+1) (s+1) C1).
Proof.
  intros HC. cbn [VisT] in HC |- *. destruct HC as [M [H1 H2]].
  eexists. split; intros l.
  - unfold XO1. exact (local_exc l _ false).
  - unfold XE2. replace (1+(m+1)) with (m+2) by lia.
    rewrite resplit_A.
    exact (exh_upd_v3 l _ _ _ m s H1 H2).
Qed.

Lemma exh_vc a s (C:side): VisT true (XE2 a s C) (XO2 a s C).
Proof.
  unfold XE2, XO2. change (W2^^(1+a)) with ([1;0] ++ ([1;0] ++ W2^^a)).
  rewrite !Str_app_assoc. exact (digE_T true _).
Qed.

Lemma exh_vd m s (C C2 C3:side):
  (forall l, l {{B}}> C -->+ l <{{F}} C2) ->
  (forall l, l {{B}}> C2 -->+ l <{{F}} C3) ->
  VisT true (XO2 m s C) (XPD (m+1) s C3).
Proof.
  intros H1 H2. cbn [VisT]. eexists. split; intros l.
  - unfold XO2. exact (local_exc l _ false).
  - unfold XPD. replace (1+(m+1)) with (m+2) by lia.
    exact (exh_upd_v5 l _ _ _ m s H1 H2).
Qed.

(* the whole exhaustion: 4 visits from the stuck lockstep form P0E m 0 s to an
   E,PD level; the child gets one ordinary B-type visit and then two
   B excursions (the type flip that rebuilds the junk). *)
Theorem P0_exhaust m s (C C1 C2 C3:side):
  VisT false C C1 ->
  (forall l, l {{B}}> C1 -->+ l <{{F}} C2) ->
  (forall l, l {{B}}> C2 -->+ l <{{F}} C3) ->
  VnT true 4 (P0E true false m 0 s C) (XPD (m+3) (s+1) C3).
Proof.
  intros HC H1 H2.
  eapply VnTS. { exact (exh_va m s C). }
  eapply VnTS. { exact (exh_vb (1+m) s C C1 HC). }
  eapply VnTS. { exact (exh_vc (1+m+1) (s+1) C1). }
  eapply VnTS. { exact (exh_vd (1+m+1) (s+1) C1 C2 C3 H1 H2). }
  replace (1+m+1+1) with (m+3) by lia.
  apply VnT0.
Qed.

(* The two B excursions of the junk child (B-type final junk in h5 phase,
   P2rOf false) during the exhaustion: the first turns the delimiter into
   type-A E form and moves 6 [1] into the y-run; the second (real-parity
   class: y-run even, a odd, bb even) merges y-run, [3] and a-run and shifts
   one [1]-pair of bb into the next [3]-pair. *)
Lemma junkB1 (l T:side) mx y:
  l {{B}}> DEL false false *> W2^^(2+mx) *> MID *> [1;0]^^(1+y) *> T -->+
  l <{{F}} DEL true true *> [1;0] *> W2^^(mx+1) *> MID *> [1;0]^^(y+7) *> T.
Proof. cbn [DEL]. es. Qed.

Lemma junkB2 (l T:side) k u a b:
  l {{B}}> DEL true true *> [1;0] *> W2^^k *> MID *> W2^^u *> W3 *> [1;0] *> W2^^a *> [0] *> W2^^(1+b) *> [0;1;0] *> W3 *> [1;0] *> [0] *> T -->+
  l <{{F}} DEL true true *> [1;0] *> W2^^k *> [0] *> W2^^(u+a+3) *> [0] *> W2^^b *> [0;1;0] *> W3^^2 *> [1;0] *> [0] *> T.
Proof. cbn [DEL]. es. Qed.


Lemma pow10_2 n: [1;0]^^(2*n) = W2^^n.
Proof.
  induction n as [|n IH]; [ reflexivity | ].
  replace (2 * S n) with (S (S (2*n))) by lia.
  cbn [lpow]. rewrite IH. reflexivity.
Qed.

(* the exhaustion with the concrete real-parity junk (h4 phase, y odd) and
   frozen tail [3] [1]^(2a+1) [0] [1]^(2b+2) [0] [1] [3] [1] [0] T *)
Definition finTail a b (T:side) : side :=
  W3 *> [1;0] *> W2^^a *> [0] *> W2^^(1+b) *> [0;1;0] *> W3 *> [1;0] *> [0] *> T.

Theorem P0_exhaust_real m s mx w a b (T:side):
  VnT true 4 (P0E true false m 0 s (P2rEf false (2+mx) (2*w+1) (finTail a b T)))
             (XPD (m+3) (s+1) (DEL true true *> [1;0] *> W2^^(mx+1) *> [0] *> W2^^(w+a+7) *> [0] *> W2^^b *> [0;1;0] *> W3^^2 *> [1;0] *> [0] *> T)).
Proof.
  apply (P0_exhaust m s _ (P2rOf false mx (2*w+1) (finTail a b T))
           (DEL true true *> [1;0] *> W2^^(mx+1) *> MID *> [1;0]^^(2*w+1+7) *> finTail a b T)).
  - exact (stepP2rE false mx (2*w+1) (finTail a b T)).
  - intros l. unfold P2rOf. exact (junkB1 l _ mx (2*w+1)).
  - intros l. replace (2*w+1+7) with (2*(w+4)) by lia. rewrite pow10_2.
    unfold finTail. replace (w+a+7) with ((w+4)+a+3) by lia.
    exact (junkB2 l T (mx+1) (w+4) a b).
Qed.

(* POP from its E form down to the exit: the full POP + POP_END formula.
   Start: E [1]^(2k+1) [3]^(6n+c) [2] <next entry>; after 2n+2 visits the
   head form of row c with k replaced by k+8n. *)
Theorem POP_runE ta n: forall k y (R:side),
  VnT ta (2*n) (P3Ef ta k (6*n+y) R) (P3Ef ta (k+8*n) y R).
Proof.
  induction n as [|n IH]; intros k y R.
  - replace (k+8*0) with k by lia. apply VnT0.
  - replace (2 * S n) with (2 + 2*n) by lia.
    replace (6 * S n + y) with (6 + (6*n+y)) by lia.
    eapply VnTS. { exact (stepP3E ta k (6*n+y) R). }
    eapply VnTS. { exact (stepP3O ta k (6*n+y) R). }
    replace (k + 8 * S n) with ((k+8) + 8*n) by lia.
    apply IH.
Qed.

Theorem POP_full_1 ta n k x (R:side):
  VnT ta (2*n+2) (P3Ef ta k (6*n+0) ([1;1;0] *> W3^^(6+x) *> R))
                 (DEL ta true *> W2^^(k+8*n+3) *> [0] *> W2^^7 *> W3^^x *> R).
Proof.
  replace (2*n+2) with (2*n+2) by lia.
  eapply VnT_trans. { exact (POP_runE ta n k 0 _). }
  eapply VnTS. { unfold P3Ef. exact (digE_T ta _). }
  eapply VnTS. { replace (k+8*n) with (k+8*n) by lia. exact (POPEND_1 ta (k+8*n) x R). }
  apply VnT0.
Qed.

Theorem POP_full_2 ta n k x (R:side):
  VnT ta (2*n+2) (P3Ef ta k (6*n+1) ([1;1;0] *> W3^^(2+x) *> R))
                 (DEL ta true *> [1;0] *> W2^^(k+8*n+3) *> MID *> [1;0]^^4 *> W3^^x *> R).
Proof.
  replace (2*n+2) with (2*n+2) by lia.
  eapply VnT_trans. { exact (POP_runE ta n k 1 _). }
  eapply VnTS. { unfold P3Ef. exact (digE_T ta _). }
  eapply VnTS. { replace (k+8*n) with (k+8*n) by lia. exact (POPEND_2 ta (k+8*n) x R). }
  apply VnT0.
Qed.

Theorem POP_full_3 ta n k x (R:side):
  VnT ta (2*n+2) (P3Ef ta k (6*n+2) ([1;1;0] *> W3^^(2+x) *> R))
                 (DEL ta true *> W2^^(k+8*n+6) *> [0] *> W2^^2 *> W3^^x *> R).
Proof.
  replace (2*n+2) with (2*n+2) by lia.
  eapply VnT_trans. { exact (POP_runE ta n k 2 _). }
  eapply VnTS. { unfold P3Ef. exact (digE_T ta _). }
  eapply VnTS. { replace (k+8*n) with (k+8*n) by lia. exact (POPEND_3 ta (k+8*n) x R). }
  apply VnT0.
Qed.

Theorem POP_full_4 ta n k x (R:side):
  VnT ta (2*n+2) (P3Ef ta k (6*n+3) ([1;1;0] *> W3^^(1+x) *> R))
                 (DEL ta true *> W2^^(k+8*n+7) *> [0] *> W2 *> W3^^x *> R).
Proof.
  replace (2*n+2) with (2*n+2) by lia.
  eapply VnT_trans. { exact (POP_runE ta n k 3 _). }
  eapply VnTS. { unfold P3Ef. exact (digE_T ta _). }
  eapply VnTS. { replace (k+8*n) with (k+8*n) by lia. exact (POPEND_4 ta (k+8*n) x R). }
  apply VnT0.
Qed.

Theorem POP_full_5 ta n k x (R:side):
  VnT ta (2*n+2) (P3Ef ta k (6*n+4) ([1;1;0] *> W3^^x *> R))
                 (DEL ta true *> W2^^(k+8*n+8) *> [0] *> W3^^x *> R).
Proof.
  replace (2*n+2) with (2*n+2) by lia.
  eapply VnT_trans. { exact (POP_runE ta n k 4 _). }
  eapply VnTS. { unfold P3Ef. exact (digE_T ta _). }
  eapply VnTS. { replace (k+8*n) with (k+8*n) by lia. exact (POPEND_5 ta (k+8*n) x R). }
  apply VnT0.
Qed.

Theorem POP_full_6 ta n k x (R:side):
  VnT ta (2*n+2) (P3Ef ta k (6*n+5) ([1;1;0] *> W3^^x *> R))
                 (DEL ta true *> [1;0] *> W2^^(k+8*n+8) *> [1;1;0] *> W3^^x *> R).
Proof.
  replace (2*n+2) with (2*n+2) by lia.
  eapply VnT_trans. { exact (POP_runE ta n k 5 _). }
  eapply VnTS. { unfold P3Ef. exact (digE_T ta _). }
  eapply VnTS. { replace (k+8*n) with (k+8*n) by lia. exact (POPEND_6 ta (k+8*n) x R). }
  apply VnT0.
Qed.

(* row c=0 (reached from row 6 by one E->O visit): O [1]^(2k) [2] [3]^(7+x)
   -> E [1]^(2k+4) [0] [1]^16 [3]^x  (P4 head) *)
Lemma pe0_upd1 (l R:side) k x:
  l {{B}}> door1 *> DEL false false *> W2^^k *> [1;1;0] *> W3^^(7+x) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(k+2) *> [0] *> W2^^8 *> W3^^x *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.
Lemma pe0_upd3 (l R:side) k x:
  l {{B}}> door3 *> DEL false false *> W2^^k *> [1;1;0] *> W3^^(7+x) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(k+2) *> [0] *> W2^^8 *> W3^^x *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Theorem POPEND_0 ta k x (R:side):
  VisT ta (DEL ta false *> W2^^k *> [1;1;0] *> W3^^(7+x) *> R)
          (DEL ta true *> W2^^(k+2) *> [0] *> W2^^8 *> W3^^x *> R).
Proof.
  destruct ta; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (pe0_upd1 l R k x).
  - exact (pe0_upd3 l R k x).
  - exact (local_exc l _ true).
Qed.

(* stack 6n+6 (r6 = 0): 2n+4 visits *)
Theorem POP_full_0 ta n k x (R:side):
  VnT ta (2*n+4) (P3Ef ta k (6*n+5) ([1;1;0] *> W3^^(7+x) *> R))
                 (DEL ta true *> W2^^(k+8*n+10) *> [0] *> W2^^8 *> W3^^x *> R).
Proof.
  replace (2*n+4) with ((2*n+2)+2) by lia.
  replace (k+8*n+10) with ((k+8*n+8)+2) by lia.
  eapply VnT_trans. { exact (POP_full_6 ta n k (7+x) R). }
  eapply VnTS. { exact (digE_T ta _). }
  eapply VnTS. { exact (POPEND_0 ta (k+8*n+8) x R). }
  apply VnT0.
Qed.

(* Track A step 2: P2+ cone closure (integer arithmetic). *)
Module DualP2Cone.
(* TRACK A step 2: closure of the P2+ cone D = 2q - N + 4p > 0 under the verified one-cycle child maps.
   Maps (verified exact per class on 1152 synthetic P2->P2 transitions + 18/19 real deep transitions):
     EP2 (A,E):  p' = 7p+2q-N+46,            q' = 3N-12p-3q+cq,   cq in {-81,-78}
     BO  (B,O):  p' = 7p+2q-N+52,            q' = 3N-12p-3q+cq,   cq in {-90,-87}
     F45 (A,O, p<>10 mod 12): 2p' = 9p+4q-2N+2c1, 4q' = -23p-12q+12N+c4, c1 in {27,29}, c4 in [-166,-132]
     F125(A,O, p=10 mod 12):  2p' = 25p+4q-2N+2c1, 4q' = -87p-12q+12N+c4, c1 in {81,83}, c4 in [-594,-570]
   next budget N2 = 3N+3.  D' = 2q'-N2+4p', U' = N2+p'-2q'. *)
Require Import ZArith.
Local Open Scope Z_scope.

Definition Dv (p q N : Z) := 2*q - N + 4*p.
Definition Uv (p q N : Z) := N + p - 2*q.

Lemma EP2_cone : forall p q N p' q' cq,
  0 <= p -> (cq = -81 \/ cq = -78) ->
  p' = 7*p+2*q-N+46 -> q' = 3*N-12*p-3*q+cq ->
  Dv p' q' (3*N+3) = Dv p q N + 19 + (cq + 81) * 2 /\
  (Dv p q N > 0 -> p' > 0 /\ Uv p' q' (3*N+3) >= 0 /\ Dv p' q' (3*N+3) > Dv p q N).
Proof. intros; unfold Dv, Uv in *; subst; destruct H0; subst; split; lia. Qed.

Lemma BO_cone : forall p q N p' q' cq,
  0 <= p -> (cq = -90 \/ cq = -87) ->
  p' = 7*p+2*q-N+52 -> q' = 3*N-12*p-3*q+cq ->
  Dv p' q' (3*N+3) = Dv p q N + 25 + (cq + 90) * 2 /\
  (Dv p q N > 0 -> p' > 0 /\ Uv p' q' (3*N+3) >= 0 /\ Dv p' q' (3*N+3) > Dv p q N).
Proof. intros; unfold Dv, Uv in *; subst; destruct H0; subst; split; lia. Qed.

Lemma F45_cone : forall p q N p' q' c1 c4,
  0 <= p -> 27 <= c1 <= 29 -> -166 <= c4 <= -132 ->
  2*p' = 9*p+4*q-2*N+2*c1 -> 4*q' = -23*p-12*q+12*N+c4 ->
  4 * Dv p' q' (3*N+3) = 4 * Dv p q N + 10*p + 2*c4 + 16*c1 - 12 /\
  (Dv p q N > 0 -> p' > 0 /\ Uv p' q' (3*N+3) >= 0 /\ Dv p' q' (3*N+3) > Dv p q N).
Proof. intros; unfold Dv, Uv in *; split; lia. Qed.

Lemma F125_cone : forall p q N p' q' c1 c4,
  0 <= p -> 81 <= c1 <= 83 -> -594 <= c4 <= -570 ->
  2*p' = 25*p+4*q-2*N+2*c1 -> 4*q' = -87*p-12*q+12*N+c4 ->
  4 * Dv p' q' (3*N+3) = 4 * Dv p q N + 10*p + 2*c4 + 16*c1 - 12 /\
  (Dv p q N > 0 -> p' > 0 /\ Uv p' q' (3*N+3) >= 0 /\ Dv p' q' (3*N+3) > Dv p q N).
Proof. intros; unfold Dv, Uv in *; split; lia. Qed.

(* EP2-form clock phase: I = 6p+2q-N scales exactly by 3 (+111 / +117) -> the child's clock phase relative to the parent is
   conserved (eigenvalue 1); D itself only grows by a constant, so D/N -> 0 (eigenvalue 1/3). *)
Lemma EP2_phase : forall p q N p' q' cq,
  (cq = -81 \/ cq = -78) -> p' = 7*p+2*q-N+46 -> q' = 3*N-12*p-3*q+cq ->
  6*p' + 2*q' - (3*N+3) = 3*(6*p+2*q-N) + 111 + 2*(cq+81).
Proof. intros; subst; destruct H; subst; lia. Qed.

(* exit criterion of the P2 regime (child still P2 at the next parent I->II iff q' > 0), in terms of D, U: *)
Lemma EP2_exit : forall p q N q' cq, q' = 3*N-12*p-3*q+cq ->
  (2*q' = 3*(N + Uv p q N) - 27*p + 2*cq).
Proof. intros; unfold Uv; subst; lia. Qed.
End DualP2Cone.
