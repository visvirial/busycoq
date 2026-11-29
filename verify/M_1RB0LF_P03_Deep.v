(* Part 3 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: bottom / right end, child rebuild excursions, II->I of a type-A parent, B E,P1 digestion.
   Lines 1484-2213 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P02_Rules.

Open Scope list.

(* ---- merged from scratch_deep_bottom ---- *)


(* BOTTOM / right end of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.
   Gateway lemmas: tape  l x1 x2 x3 0 1^(3+t) 0^inf, head on the 0 in state X.
   For every non-halting pair (X, x1x2x3) the machine leaves the window to the
   left (head on the last cell of l) with the window and the run rewritten as
   stated; the trailing run keeps a length t+c.  The excluded pairs halt
   (E: all; A: x3=1; C: 011,110,111; F: 010,110). *)

Lemma gw_A_000 (l:side) t:
  l <* <[0;0;0] {{A}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0] *> [1]^^(t+5) *> const 0.
Proof.
  es.
Qed.

Lemma gw_A_010 (l:side) t:
  l <* <[0;1;0] {{A}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

Lemma gw_A_100 (l:side) t:
  l <* <[1;0;0] {{A}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

Lemma gw_A_110 (l:side) t:
  l <* <[1;1;0] {{A}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_000 (l:side) t:
  l <* <[0;0;0] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_001 (l:side) t:
  l <* <[0;0;1] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{D}} [1;1;1;1;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_010 (l:side) t:
  l <* <[0;1;0] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_011 (l:side) t:
  l <* <[0;1;1] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_100 (l:side) t:
  l <* <[1;0;0] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_101 (l:side) t:
  l <* <[1;0;1] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_110 (l:side) t:
  l <* <[1;1;0] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_B_111 (l:side) t:
  l <* <[1;1;1] {{B}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_C_000 (l:side) t:
  l <* <[0;0;0] {{C}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{C}} [1]^^(t+7) *> const 0.
Proof.
  es.
Qed.

Lemma gw_C_001 (l:side) t:
  l <* <[0;0;1] {{C}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  es.
Qed.

Lemma gw_C_010 (l:side) t:
  l <* <[0;1;0] {{C}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

Lemma gw_C_100 (l:side) t:
  l <* <[1;0;0] {{C}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{D}} [1]^^(t+7) *> const 0.
Proof.
  es.
Qed.

Lemma gw_C_101 (l:side) t:
  l <* <[1;0;1] {{C}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_000 (l:side) t:
  l <* <[0;0;0] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_001 (l:side) t:
  l <* <[0;0;1] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{D}} [1;1;1;1;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_010 (l:side) t:
  l <* <[0;1;0] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_011 (l:side) t:
  l <* <[0;1;1] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_100 (l:side) t:
  l <* <[1;0;0] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_101 (l:side) t:
  l <* <[1;0;1] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_110 (l:side) t:
  l <* <[1;1;0] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_D_111 (l:side) t:
  l <* <[1;1;1] {{D}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  es.
Qed.

Lemma gw_F_000 (l:side) t:
  l <* <[0;0;0] {{F}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0] *> [1]^^(t+5) *> const 0.
Proof.
  es.
Qed.

Lemma gw_F_001 (l:side) t:
  l <* <[0;0;1] {{F}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  es.
Qed.

Lemma gw_F_011 (l:side) t:
  l <* <[0;1;1] {{F}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

Lemma gw_F_100 (l:side) t:
  l <* <[1;0;0] {{F}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0] *> [1]^^(t+5) *> const 0.
Proof.
  es.
Qed.

Lemma gw_F_101 (l:side) t:
  l <* <[1;0;1] {{F}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

Lemma gw_F_111 (l:side) t:
  l <* <[1;1;1] {{F}}> [0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;0] *> [1]^^(t+4) *> const 0.
Proof.
  es.
Qed.

(* ---- merged from scratch_deep_rebuild ---- *)

(* Child rebuild excursions of Rule 14 (child of type A).
   E child: HA = R14_excE1 (main file), HB below.  O child: HA below, HB = HB_O. *)

(* HB, E,P2 child [1]^(2m+5) [0] [1] [3] ...:
   [0] [1]^3 [0] [1] [3] [1]^(2m+4) [0] [1] [3] R  -->  [0] [1]^3 [0] [1]^(2m+3) [0] [1] [3]^3 R *)
Lemma HB_EP2 (l R:side) m:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> W2^^(2+m) *> MID *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0] *> W2^^(m+1) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> R.
Proof. es. Qed.

(* HB, E,P1 child: the excursion crosses the whole child and makes one visit (B then A)
   to the next level through its door:
   [0] [1]^3 [0] [1] [3] [1]^(2a+1) [0] [1]^(2q+3) [0] [1] [3]^2 (10)^(2s+1) 1 R1
   --> [0] [1]^3 [0] [1]^(2a+4) [0] [1]^(2q+3) [0] (10)^(2s+6) 1 R3 *)
Lemma HB_EP1 (l R1 R2 R3:side) a q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0] *> W2^^(a+2) *> [0] *> [1;0] *> W2^^(1+q) *> [0] *> W2^^(s+3) *> [1] *> R3.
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


(* HA, O,P2 child [1]^(2m+4) [0] [1] [3] [1]^(2q+1) [0] [1] [3] R:
   YO [1]^(2m+4) [0] [1] [3] [1]^(2q+1) [0] [1] [3] R --> [0] [1]^4 [0] [1]^(2m+4) [0] [1]^(2q+8) [0] [1] [3] R *)
Lemma HA_OP2 (l R:side) m q:
  l {{B}}> YO *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> MID *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0] *> W2^^(2+m) *> [0] *> W2^^(q+4) *> MID *> R.
Proof. es. Qed.

(* HA, O,P1 child [1]^(2m+1) [0] [1]^(2q+3) [0] [1] [3]^2 (10)^(2s+1) 1 R1, with one visit (B then A) to the next level:
   --> [0] [1]^4 [0] [1]^(2m+3) [0] [1] [3] [1]^(2q+2) [0] (10)^(2s+6) 1 R3 *)
Lemma HA_OP1 (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> YO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> W2^^(q+1) *> [0] *> W2^^(s+3) *> [1] *> R3.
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

(* HB, O child: local 9-cell rewrite  [0] [1]^4 [0] [1] R --> [0] [1]^2 [0] [1] [3] R *)
Lemma HB_O (l R:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0] *> R -->+ l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0] *> R.
Proof. es. Qed.

(* Rule 14 with the child excursions discharged, for each child state *)
Lemma R14_EP2 q k m q' (R:side):
  R14in true q k ([1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R) -->+
  R14out q k ([0;1;0;1;0;1;0;0;1;0] *> W2^^(m+1) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> [1;0] *> W2^^q' *> MID *> R).
Proof.
  apply R14_E with (Y1 := [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R).
  - intros. apply R14_excE1.
  - intros. apply HB_EP2.
Qed.

Lemma R14_OP2 q k m q' (R:side):
  R14in false q k (W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R) -->+
  R14out q k ([0;1;0;1;0;0;1;0;1;1;1;0] *> [1;0] *> W2^^(1+m) *> [0] *> W2^^(q'+4) *> MID *> R).
Proof.
  apply R14_O with (Y1 := [0;1;0;1;0;1;0;1;0;0] *> W2^^(2+m) *> [0] *> W2^^(q'+4) *> MID *> R).
  - intros. apply HA_OP2.
  - intros. simpl. apply HB_O.
Qed.

Lemma R14_EP1 q k a q' s (R1 R2 R3:side):
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  R14in true q k ([1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> [1;0] *> W2^^s *> [1] *> R1) -->+
  R14out q k ([0;1;0;1;0;1;0;0] *> W2^^(a+2) *> [0] *> [1;0] *> W2^^(1+q') *> [0] *> W2^^(s+3) *> [1] *> R3).
Proof.
  intros HB HA.
  apply R14_E with (Y1 := [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> [1;0] *> W2^^s *> [1] *> R1).
  - intros. apply R14_excE1.
  - intros. apply (HB_EP1 l R1 R2 R3 a q' s HB HA).
Qed.

Lemma R14_OP1 q k m q' s (R1 R2 R3:side):
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  R14in false q k ([1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> [1;0] *> W2^^s *> [1] *> R1) -->+
  R14out q k ([0;1;0;1;0;0;1;0;1;1;1;0] *> W2^^(m+1) *> MID *> W2^^(q'+1) *> [0] *> W2^^(s+3) *> [1] *> R3).
Proof.
  intros HB HA.
  apply R14_O with (Y1 := [0;1;0;1;0;1;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> W2^^(q'+1) *> [0] *> W2^^(s+3) *> [1] *> R3).
  - intros. apply (HA_OP1 l R1 R2 R3 m q' s HB HA).
  - intros. simpl. apply HB_O.
Qed.

(* ---- digestion of an A-type child after Rule 14 (child region seen from its door, door3 in front).
   E,P1 and E,P2 children need three passes (visits, A excursion then B excursion):
     pass 0:  A: D0A_A           B: D0B_A
     pass 1:  A: excE_A1         B: excE_A2      (an ordinary E -> O visit of a degenerate body [1] [3]^2 ...)
     pass 2:  A: excE_B2         B: D2B_EP1 / D2B_EP2
   After pass 2 the child is the normal level E,P1(p+8,q-2,s+2) resp. E,P2(p+4,q+6,r). *)

Lemma D0A_A (l R:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0] *> R -->+ l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0] *> R.
Proof. es. Qed.

Lemma D0B_A (l R:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0] *> R -->+ l <{{F}} [0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0] *> R.
Proof. es. Qed.

Lemma D2B_EP1 (l R:side) a q s:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;1;1;0;1;1;1;0] *> [1;0] *> W2^^(a+1) *> [0] *> [1;0] *> W2^^(1+q) *> [0] *> W2^^(s+3) *> [1] *> R -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(a+5) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+2) *> [1] *> R.
Proof. es. Qed.

Lemma D2B_EP2 (l R:side) m q:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;1;1;0;1;1;1;0] *> W2^^(m+1) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> [1;0] *> W2^^q *> R -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0] *> W2^^(m+4) *> MID *> [1;0] *> W2^^(q+3) *> R.
Proof. es. Qed.


(* ================================================================ *)
(* II->I of a type-A parent at any level >= 2 (child of type B).
   Parent region from its door, O,P2(2,Q,R) with Q = 2q+1 and last run lastrun true s:
     X0 = DEL true false *> W2 *> MID *> [1;0] *> W2^^q *> MID *> [1;0] *> W2^^s *> [1] *> C0
   The three visits are excE_B2 / PA_v0B, excE_A1 / excE_A2, excE_B2 / PA_v2B_E or PA_v2B_O.
   The child region C is cut 7 cells left of the child delimiter (door3 position). *)

Lemma PA_v0B (l R1 R2 R3:side) q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> W2 *> MID *> [1;0] *> W2^^q *> MID *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2 *> [0] *> [1;0] *> W2^^(q+4) *> [0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es. follow H1'. es. follow H2'. es.
Qed.

Lemma PA_v2B_E (l R1 R2 R3:side) q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> [0] *> [1;0] *> W2^^(4+q) *> [0] *> W2^^(2+s) *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^2 *> [0] *> [1;0] *> W2^^(q+3) *> MID2 *> [1;0] *> W2^^(s+1) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es. follow H1'. es. follow H2'. es.
Qed.

(* O child: after the first visit its delimiter is the A-type E form; the last
   update excursion reads only the first cell of it *)
Lemma PA_v2B_O (l T:side) q s:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> [0] *> [1;0] *> W2^^(4+q) *> [0] *> W2^^(2+s) *> [1] *> [0;1;0;1;0;1;0;0;1;0;0] *> T -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^2 *> [0] *> [1;0] *> W2^^(q+3) *> MID2 *> [1;0] *> W2^^(s+1) *> [0;1;0;1;1;1;0;1;1;1;0;0] *> T.
Proof. es. Qed.

(* child excursions, child of type B *)
(* E child, visit 0: excE_B1 then CB_E0b *)
Lemma CB_E0b (l R:side):
  l {{B}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> R -->+ l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0] *> R.
Proof. es. Qed.

(* E,P2 child, visit 2 *)
Lemma CB_EP2_2a (l R:side) m:
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> R -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0] *> W2^^(2+m) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> R.
Proof. es. Qed.

Lemma CB_EP2_2b (l R:side) m:
  l {{A}}> [0;1;0;1;0;0;1;0;0] *> W2^^(2+m) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> R -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0] *> W2^^(1+m) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> R.
Proof. es. Qed.

(* O,P1 child, visit 0: excP1_B then CB_OP1_0b *)
Lemma CB_OP1_0b (l R:side) m q:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(2+m) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+1) *> MID *> W2^^(q+1) *> MID2 *> R.
Proof. es. Qed.

(* grandchild (type A) side of the O,P2 child's second excursion, cut 9 cells left of
   the grandchild delimiter: two local B excursions turn the delimiter into YE / YO,
   then an A excursion that is one B excursion on YE / YO *> T (the HA of Rule 14) *)
Lemma G1E (l T:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0] *> T -->+ l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0] *> T.
Proof. es. Qed.

Lemma G2E (l T:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;0] *> T -->+ l <{{F}} [0] *> YE *> T.
Proof. es. Qed.

Lemma G1O (l T:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> T -->+ l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> T.
Proof. es. Qed.

Lemma G2O (l T:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> T -->+ l <{{F}} [0] *> YO *> T.
Proof. es. Qed.

Lemma wrapA (Y0 Y1:side):
  (forall l, l {{B}}> Y0 -->+ l <{{F}} Y1) ->
  forall l, l {{A}}> [0] *> Y0 -->+ l <{{F}} [0] *> Y1.
Proof.
  intros H l.
  assert (H': forall l, l {{B}}> Y0 -->* l <{{F}} Y1) by (intros; apply progress_evstep, H).
  eapply progress_intro; [prove_step | simpl_tape].
  follow H'. execute.
Qed.


(* E,P1 child, visit 2: the first A excursion crosses the child and visits the grandchild (A then B),
   the second one crosses it again and makes one more B excursion into the grandchild *)
Lemma CB_EP1_2a (l R1 R2 R3:side) a q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(a+2) *> [0] *> [1;0] *> W2^^(1+q) *> [0] *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es. follow H1'. es. follow H2'. es.
Qed.

Lemma CB_EP1_2b (l R1 R2:side) a q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  l {{A}}> [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(1+q) *> [0] *> [1;0] *> W2^^(2+s) *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(1+q) *> [0] *> [1;0] *> W2^^(2+s) *> [1] *> R2.
Proof.
  intros H1.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  es. follow H1'. es.
Qed.

(* O,P2 child, visit 0: excP2_B_o then CB_OP2_0b; the grandchild excursions are cut 9 cells left of
   its delimiter (G1E/G2E or G1O/G2O, then wrapA of the Rule-14 HA) *)
Lemma CB_OP2_0b (l R1 R2 R3 R4:side) m q r:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  (forall l, l {{A}}> R3 -->+ l <{{F}} R4) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(1+m) *> MID *> [1;0] *> W2^^(3+q) *> MID *> [1;0] *> W2^^r *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(m+1) *> [0] *> W2^^(q+5) *> [0] *> W2^^(r+2) *> [1] *> R4.
Proof.
  intros H1 H2 H3.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  assert (H3': forall l, l {{A}}> R3 -->* l <{{F}} R4) by (intros; apply progress_evstep, H3).
  es. follow H1'. es. follow H2'. es. follow H3'. es.
Qed.

(* ---------------------------------------------------------------- *)
(* Composition: the three visits of a type-A parent's II->I, in the visit interface of
   visit_spec (A excursion through door3, B excursion back to door1).  PX0..PX3 are the
   parent region from its delimiter, C0..C3 the child region from the child cut.
   The result is the parent E,P1(4,Q+6,R-2) = LE1 1 (q+2) (s+1) followed by the rebuilt child. *)
Definition VisA (X M X':side) : Prop :=
  (forall l, l {{A}}> door3 *> X -->+ l <{{F}} M) /\
  (forall l, l {{B}}> M -->+ l <{{F}} door1 *> X').

Definition PX0 q s (C:side) : side := DEL true false *> W2 *> MID *> [1;0] *> W2^^q *> MID *> [1;0] *> W2^^s *> [1] *> C.
Definition PM0 q s (C:side) : side := [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> W2 *> MID *> [1;0] *> W2^^q *> MID *> [1;0] *> W2^^s *> [1] *> C.
Definition PX1 q s (C:side) : side := DEL true true *> W2 *> [0] *> [1;0] *> W2^^(q+4) *> [0] *> W2^^(s+2) *> [1] *> C.
Definition PM1 q s (C:side) : side := [0;1;0;0;1;0;1;1;1;0;0] *> W2 *> [0] *> [1;0] *> W2^^(q+4) *> [0] *> W2^^(s+2) *> [1] *> C.
Definition PX2 q s (C:side) : side := DEL true false *> [1;0] *> [0] *> [1;0] *> W2^^(q+4) *> [0] *> W2^^(s+2) *> [1] *> C.
Definition PM2 q s (C:side) : side := [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> [0] *> [1;0] *> W2^^(q+4) *> [0] *> W2^^(s+2) *> [1] *> C.
Definition PX3E q s (C:side) : side := DEL true true *> W2^^2 *> [0] *> [1;0] *> W2^^(q+3) *> MID2 *> [1;0] *> W2^^(s+1) *> [1] *> C.
Definition PX3O q s (T:side) : side := DEL true true *> W2^^2 *> [0] *> [1;0] *> W2^^(q+3) *> MID2 *> [1;0] *> W2^^(s+1) *> [0;1;0;1;1;1;0;1;1;1;0;0] *> T.

Lemma PIIA_v0 q s (C0 Ca C1:side):
  (forall l, l {{B}}> C0 -->+ l <{{F}} Ca) ->
  (forall l, l {{B}}> Ca -->+ l <{{F}} C1) ->
  VisA (PX0 q s C0) (PM0 q s C0) (PX1 q s C1).
Proof.
  intros H1 H2. unfold VisA, PX0, PM0, PX1, door3, door1, DEL. split; intros l.
  - exact (excE_B2 l _).
  - exact (PA_v0B l C0 Ca C1 q s H1 H2).
Qed.

Lemma PIIA_v1 q s (C:side):
  VisA (PX1 q s C) (PM1 q s C) (PX2 q s C).
Proof.
  unfold VisA, PX1, PM1, PX2, door3, door1, DEL. split; intros l.
  - exact (excE_A1 l _).
  - exact (excE_A2 l _).
Qed.

Lemma PIIA_v2E q s (C1 Cb C3:side):
  (forall l, l {{A}}> C1 -->+ l <{{F}} Cb) ->
  (forall l, l {{A}}> Cb -->+ l <{{F}} C3) ->
  VisA (PX2 q s C1) (PM2 q s C1) (PX3E q s C3).
Proof.
  intros H1 H2. unfold VisA, PX2, PM2, PX3E, door3, door1, DEL. split; intros l.
  - exact (excE_B2 l _).
  - replace (q+4) with (4+q) by lia. replace (s+2) with (2+s) by lia.
    exact (PA_v2B_E l C1 Cb C3 q s H1 H2).
Qed.

Lemma PIIA_v2O q s (T:side):
  VisA (PX2 q s ([0;1;0;1;0;1;0;0;1;0;0] *> T)) (PM2 q s ([0;1;0;1;0;1;0;0;1;0;0] *> T)) (PX3O q s T).
Proof.
  unfold VisA, PX2, PM2, PX3O, door3, door1, DEL. split; intros l.
  - exact (excE_B2 l _).
  - replace (q+4) with (4+q) by lia. replace (s+2) with (2+s) by lia.
    exact (PA_v2B_O l T q s).
Qed.

(* the whole II->I of a type-A parent, for a type-B child in each normal state *)
Lemma PIIA_EP2 q s m (T:side):
  let C0 := door3 *> DEL false true *> [1;0] *> W2^^(2+m) *> MID *> T in
  let C1 := [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> T in
  let C3 := [0;1;0;1;0;0;1;0;0] *> W2^^(1+m) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> T in
  VisA (PX0 q s C0) (PM0 q s C0) (PX1 q s C1) /\
  VisA (PX1 q s C1) (PM1 q s C1) (PX2 q s C1) /\
  VisA (PX2 q s C1) (PM2 q s C1) (PX3E q s C3).
Proof.
  intros C0 C1 C3. split; [|split].
  - apply PIIA_v0 with (Ca := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> T).
    + intros l. unfold C0, door3, DEL. exact (excE_B1 l _).
    + intros l. exact (CB_E0b l _).
  - apply PIIA_v1.
  - apply PIIA_v2E with (Cb := [0;1;0;1;0;0;1;0;0] *> W2^^(2+m) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> T).
    + intros l. exact (CB_EP2_2a l T m).
    + intros l. exact (CB_EP2_2b l T m).
Qed.

Lemma PIIA_EP1 q s a q' s' (R1 R2 R3 R4:side):
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  (forall l, l {{B}}> R3 -->+ l <{{F}} R4) ->
  let C0 := door3 *> DEL false true *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> W2^^s' *> [1] *> R1 in
  let C1 := [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> W2^^s' *> [1] *> R1 in
  let C3 := [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(1+q') *> [0] *> [1;0] *> W2^^(2+s') *> [1] *> R4 in
  VisA (PX0 q s C0) (PM0 q s C0) (PX1 q s C1) /\
  VisA (PX1 q s C1) (PM1 q s C1) (PX2 q s C1) /\
  VisA (PX2 q s C1) (PM2 q s C1) (PX3E q s C3).
Proof.
  intros HG1 HG2 HG3 C0 C1 C3. split; [|split].
  - apply PIIA_v0 with (Ca := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> W2^^s' *> [1] *> R1).
    + intros l. unfold C0, door3, DEL. exact (excE_B1 l _).
    + intros l. exact (CB_E0b l _).
  - apply PIIA_v1.
  - apply PIIA_v2E with (Cb := [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(1+q') *> [0] *> [1;0] *> W2^^(2+s') *> [1] *> R3).
    + intros l. pose proof (CB_EP1_2a l R1 R2 R3 a q' s' HG1 HG2) as H.
      replace (a+2) with (2+a) in H by lia. replace (s'+2) with (2+s') in H by lia. exact H.
    + intros l. exact (CB_EP1_2b l R3 R4 a q' s' HG3).
Qed.

Lemma PIIA_OP1 q s m q' s' (R1 R2 R3:side):
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  let C0 := door3 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(2+q') *> MID2 *> W2^^s' *> [1] *> R1 in
  let T := W2^^(m+1) *> MID *> W2^^(q'+1) *> MID2 *> W2^^(s'+2) *> [1] *> R3 in
  let C1 := [0;1;0;1;0;1;0;0;1;0;0] *> T in
  VisA (PX0 q s C0) (PM0 q s C0) (PX1 q s C1) /\
  VisA (PX1 q s C1) (PM1 q s C1) (PX2 q s C1) /\
  VisA (PX2 q s C1) (PM2 q s C1) (PX3O q s T).
Proof.
  intros HG1 HG2 C0 T C1. split; [|split].
  - apply PIIA_v0 with (Ca := [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> W2^^(s'+2) *> [1] *> R3).
    + intros l. unfold C0, door3, DEL. exact (excP1_B l R1 R2 R3 m (1+q') s' HG1 HG2).
    + intros l. replace (m+2) with (2+m) by lia. exact (CB_OP1_0b l _ m q').
  - apply PIIA_v1.
  - apply PIIA_v2O.
Qed.

Lemma shift10 r (X:side): [1;0] *> W2^^r *> X = W2^^r *> [1;0] *> X.
Proof.
  induction r as [|r IH]; [reflexivity|].
  change (W2^^(S r)) with (W2 ++ W2^^r). rewrite !Str_app_assoc. rewrite <- IH. reflexivity.
Qed.

(* O,P2 child; its last run lastrun false (1+r) is written with the cut 9 cells left of the
   grandchild delimiter: W2^^(1+r) *> [1] *> door3 *> G = [1;0] *> W2^^r *> [1] *> ([0;1] *> door3 *> G) *)
Lemma lastrun_cut9 r (G:side):
  W2^^(1+r) *> [1] *> door3 *> G = [1;0] *> W2^^r *> [1] *> [0;1] *> door3 *> G.
Proof.
  transitivity ([1;0] *> ([1;0] *> W2^^r *> [1] *> door3 *> G)).
  { change (W2^^(1+r)) with ([1;0;1;0] ++ W2^^r). rewrite Str_app_assoc. reflexivity. }
  rewrite shift10. reflexivity.
Qed.

Lemma PIIA_OP2 q s m q' r (R1 R2 R3 R4:side):
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  (forall l, l {{A}}> R3 -->+ l <{{F}} R4) ->
  let C0 := door3 *> DEL false false *> W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> [1;0] *> W2^^r *> [1] *> R1 in
  let T := [1;0] *> W2^^(m+1) *> [0] *> W2^^(q'+5) *> [0] *> W2^^(r+2) *> [1] *> R4 in
  let C1 := [0;1;0;1;0;1;0;0;1;0;0] *> T in
  VisA (PX0 q s C0) (PM0 q s C0) (PX1 q s C1) /\
  VisA (PX1 q s C1) (PM1 q s C1) (PX2 q s C1) /\
  VisA (PX2 q s C1) (PM2 q s C1) (PX3O q s T).
Proof.
  intros HG1 HG2 HG3 C0 T C1. split; [|split].
  - apply PIIA_v0 with (Ca := [0;1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> [1;0] *> W2^^(q'+3) *> MID *> [1;0] *> W2^^r *> [1] *> R1).
    + intros l. unfold C0, door3, DEL. exact (excP2_B_o l _ m q').
    + intros l. replace (m+1) with (1+m) by lia. replace (q'+3) with (3+q') by lia.
      exact (CB_OP2_0b l R1 R2 R3 R4 m q' r HG1 HG2 HG3).
  - apply PIIA_v1.
  - apply PIIA_v2O.
Qed.

(* grandchild side of PIIA_OP2 for an E / O grandchild (type A), from the Rule-14 HA *)
Lemma PIIA_OP2_gE (T Y1:side):
  (forall l, l {{B}}> YE *> T -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> [0;1] *> door3 *> DEL true true *> T -->+ l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0] *> T) /\
  (forall l, l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;0] *> T -->+ l <{{F}} [0] *> YE *> T) /\
  (forall l, l {{A}}> [0] *> YE *> T -->+ l <{{F}} [0] *> Y1).
Proof.
  intros HA. split; [|split]; intros l.
  - unfold door3, DEL. exact (G1E l T).
  - exact (G2E l T).
  - exact (wrapA _ _ HA l).
Qed.

Lemma PIIA_OP2_gO (T Y1:side):
  (forall l, l {{B}}> YO *> T -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> [0;1] *> door3 *> DEL true false *> T -->+ l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> T) /\
  (forall l, l {{B}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> T -->+ l <{{F}} [0] *> YO *> T) /\
  (forall l, l {{A}}> [0] *> YO *> T -->+ l <{{F}} [0] *> Y1).
Proof.
  intros HA. split; [|split]; intros l.
  - unfold door3, DEL. exact (G1O l T).
  - exact (G2O l T).
  - exact (wrapA _ _ HA l).
Qed.


(* ---------------------------------------------------------------- *)
(* Digestion of a type-B E,P1 child after PIIA_EP1 (child region C3 from the cut).
   Pass 1 is an ordinary O,P1 visit of the parent (excP1_A) whose two inner
   excursions are local (DB_EP1_1a / 1b).  Pass 2 is a parent O,P1 visit whose
   last run ends with [0;0]; its inner excursions (cut 2 cells later) are two B
   excursions DB_EP1_2a / 2b.  Afterwards the parent's last run has even length
   (its child is now A-aligned) and the child reads
     DEL true true, [1]^(2a+3) [0] [1] [3] [1]^(2q'+4) [0] [1] [3] [1]^(2s'+4) 1 R,
   an E,P2 level of the flipped type whose q-run is even. *)
Lemma DB_EP1_1a (l R:side) a:
  l {{B}}> [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(2+a) *> R -->+ l <{{F}} [0;0;1;0;1;1;1;0;0] *> [1;0] *> W2^^(a+2) *> R.
Proof. es. Qed.

Lemma DB_EP1_1b (l R:side) a:
  l {{A}}> [0;0;1;0;1;1;1;0;0] *> [1;0] *> W2^^(2+a) *> R -->+ l <{{F}} [0;0;0;1;0;1;1;1;1;1;0] *> W2^^(a+2) *> R.
Proof. es. Qed.

Lemma DB_EP1_2a (l R:side) a q s:
  l {{B}}> [0;1;0;1;1;1;1;1;0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(1+q) *> [0] *> [1;0] *> W2^^(2+s) *> [1] *> R -->+
  l <{{F}} [0] *> W2^^(a+2) *> [0] *> [1;0] *> W2^^(q+2) *> MID *> W2^^(s+2) *> [1] *> R.
Proof. es. Qed.

Lemma DB_EP1_2b (l R:side) a q s:
  l {{B}}> [0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(2+q) *> MID *> W2^^(2+s) *> [1] *> R -->+
  l <{{F}} [0] *> W2^^(a+1) *> MID *> W2^^(q+2) *> MID *> W2^^(s+2) *> [1] *> R.
Proof. es. Qed.

Lemma excP1_A00 (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^(1+s) *> [1] *> [0;0] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(s+3) *> [0;1;0;0;1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es. execute. follow H1'. es. execute. follow H2'. es.
Qed.

(* the two digestion passes of a type-B E,P1 child after PIIA_EP1, inside the parent's O,P1 visits *)
Lemma DigB_EP1_pass1 (l X:side) m q s a:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> [1] *>
           [0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(2+a) *> X -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+2) *> [1] *>
           [0;0;0;1;0;1;1;1;1;1;0] *> W2^^(a+2) *> X.
Proof.
  apply excP1_A with (R2 := [0;0;1;0;1;1;1;0;0] *> [1;0] *> W2^^(2+a) *> X).
  - intros l'. pose proof (DB_EP1_1a l' X a) as H. rewrite (Nat.add_comm a 2) in H. exact H.
  - intros l'. exact (DB_EP1_1b l' X a).
Qed.

Lemma DigB_EP1_pass2 (l R:side) m q s a q' s':
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^(1+s) *> [1] *>
           [0;0] *> [0;1;0;1;1;1;1;1;0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(1+q') *> [0] *> [1;0] *> W2^^(2+s') *> [1] *> R -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(s+3) *> [0;1;0;0;1] *>
           [0] *> W2^^(a+1) *> MID *> W2^^(q'+2) *> MID *> W2^^(s'+2) *> [1] *> R.
Proof.
  apply excP1_A00 with (R2 := [0] *> W2^^(2+a) *> [0] *> [1;0] *> W2^^(2+q') *> MID *> W2^^(2+s') *> [1] *> R).
  - intros l'. pose proof (DB_EP1_2a l' R a q' s') as H.
    rewrite (Nat.add_comm a 2), (Nat.add_comm q' 2), (Nat.add_comm s' 2) in H. exact H.
  - intros l'. exact (DB_EP1_2b l' R a q' s').
Qed.
