(* Part 5 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: right-end births, frontier orbit W0..W13, lifting, whole birth cycle.
   Lines 2846-3479 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P01_Level1.

Open Scope list.

(* ===== Right-end part merged from scratch_re_births.v ===== *)
(* Right-end births of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.

   P0 levels.  A level born at the right end has body
     P0(p,q,S) = [1]^p [0] [1]^q [0] [1]^S
   (no [0] [1] [3]^2 marker).  It is visited like a phase-I level:
   E -> O turns p into p-1 (local excursions excE_* of the main file,
   they read only the delimiter and the first pair of the body), and
   O,P0 with p odd and q even passes a visit to the next level:
     O,P0(p,q,S) -> E,P0(p+3,q-2,S+2).
   The next level's door is 7 cells left of the next delimiter, inside
   the S run.  For S even the last run is written W2^^s [1] R1 and the
   inner excursions are B then A; for S odd it is [1;0] W2^^s [1] R1 and
   the inner excursions are A then B.  p = 2m+1, q-run = 2(3+q') >= 6. *)

(* B-type level (O delimiter [0] [1] [2] [1] [5]), S even: inner B then A *)
Lemma excP0_B_e (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> W2^^(2+q) *> [0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es.
  follow H1'.
  es.
  follow H2'.
  es.
Qed.
(* B-type level, S odd: inner A then B *)
Lemma excP0_B_o (l R1 R2 R3:side) m q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> W2^^(2+q) *> [0] *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es.
  follow H1'.
  es.
  follow H2'.
  es.
Qed.
(* A-type level (O delimiter [0]^2 [1] [5], after its local A excursion excE_B2), S even *)
Lemma excP0_A_e (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> W2^^(2+q) *> [0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es.
  follow H1'.
  es.
  follow H2'.
  es.
Qed.
(* A-type level, S odd *)
Lemma excP0_A_o (l R1 R2 R3:side) m q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> W2^^(2+q) *> [0] *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros H1 H2.
  assert (H1': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, H1).
  assert (H2': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, H2).
  es.
  follow H1'.
  es.
  follow H2'.
  es.
Qed.

(* ---------------------------------------------------------------- *)
(* The universal post-birth frontier orbit W0..W13.
   The frontier is the last level; its last run is the trailing 1^t.
   It is a B-type level (door 7 cells left of its delimiter, inside the
   parent's last run); every visit is a B excursion then an A excursion,
   both return in F to the left of the door.  These lemmas are local:
   l is never read, t is arbitrary (written 4+t).  The tail offsets are
   0,-1,-1,-1,+1,+1,-1,... as in the real data.  fw13_A is the birth B2:
   W13 = O,[1] [0] [1]^23 [0]^2 [1] 1^t becomes a new level
   [0] [1]^4 [0] [1]^22 [0] [1]^2 (seen after door1) followed by a fresh W0 with t-2. *)

(* [0] [1] [3] 1^t *)
Notation FW0 := [0;1;0;1;1;1;0].
(* [0] [1] [3] [1]^2 [0] [1] 1^t *)
Notation FW1 := [0;1;0;1;1;1;0;1;0;1;0;0;1;0].
(* [0] [1] [3] [0] [1] [3]^2 1^t *)
Notation FW2 := [0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0].
(* [0] [1] [2] [1] [5] [3]^2 1^t *)
Notation FW3 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0].
(* [0] [1] [3] [0] [1]^8 [0]^2 [1] 1^t *)
Notation FW4 := [0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].
(* [0] [1] [2] [1] [5] [1]^7 [0]^2 [1] 1^t *)
Notation FW5 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].
(* [0] [1] [3] [0] [1]^7 [0] [1] [3] [1]^3 [0] [1] 1^t *)
Notation FW6 := [0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0].
(* [0] [1] [2] [1] [5] [1]^6 [0] [1] [3] [1]^3 [0] [1] 1^t *)
Notation FW7 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0].
(* [0] [1] [3] [0] [1]^5 [0] [1] [3] [1]^9 [0] [1] 1^t *)
Notation FW8 := [0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].
(* [0] [1] [2] [1] [5] [1]^4 [0] [1] [3] [1]^9 [0] [1] 1^t *)
Notation FW9 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].
(* [0] [1] [3] [0] [1]^3 [0] [1] [3] [1]^15 [0] [1] 1^t *)
Notation FW10 := [0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].
(* [0] [1] [2] [1] [5] [1]^2 [0] [1] [3] [1]^15 [0] [1] 1^t *)
Notation FW11 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].
(* [0] [1] [3] [0] [1]^2 [0] [1]^23 [0]^2 [1] 1^t *)
Notation FW12 := [0;1;0;1;1;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].
(* [0] [1] [2] [1] [5] [1] [0] [1]^23 [0]^2 [1] 1^t *)
Notation FW13 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].
Notation FM0 := [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0].

Lemma fw0_B (l:side) t:
  l {{B}}> door3 *> FW0 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM0 *> [1]^^(t+3) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw0_A (l:side) t:
  l {{A}}> FM0 *> [1]^^(t+3) *> const 0 -->+
  l <{{F}} door1 *> FW1 *> [1]^^(t+3) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM1 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0].

Lemma fw1_B (l:side) t:
  l {{B}}> door3 *> FW1 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM1 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw1_A (l:side) t:
  l {{A}}> FM1 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW2 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM2 := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0].

Lemma fw2_B (l:side) t:
  l {{B}}> door3 *> FW2 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM2 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw2_A (l:side) t:
  l {{A}}> FM2 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW3 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM3 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].

Lemma fw3_B (l:side) t:
  l {{B}}> door3 *> FW3 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM3 *> [1]^^(t+6) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw3_A (l:side) t:
  l {{A}}> FM3 *> [1]^^(t+6) *> const 0 -->+
  l <{{F}} door1 *> FW4 *> [1]^^(t+6) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM4 := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].

Lemma fw4_B (l:side) t:
  l {{B}}> door3 *> FW4 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM4 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw4_A (l:side) t:
  l {{A}}> FM4 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW5 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM5 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0].

Lemma fw5_B (l:side) t:
  l {{B}}> door3 *> FW5 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM5 *> [1]^^(t+2) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw5_A (l:side) t:
  l {{A}}> FM5 *> [1]^^(t+2) *> const 0 -->+
  l <{{F}} door1 *> FW6 *> [1]^^(t+2) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM6 := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0].

Lemma fw6_B (l:side) t:
  l {{B}}> door3 *> FW6 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM6 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw6_A (l:side) t:
  l {{A}}> FM6 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW7 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM7 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].

Lemma fw7_B (l:side) t:
  l {{B}}> door3 *> FW7 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM7 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw7_A (l:side) t:
  l {{A}}> FM7 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW8 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM8 := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].

Lemma fw8_B (l:side) t:
  l {{B}}> door3 *> FW8 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM8 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw8_A (l:side) t:
  l {{A}}> FM8 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW9 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM9 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].

Lemma fw9_B (l:side) t:
  l {{B}}> door3 *> FW9 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM9 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw9_A (l:side) t:
  l {{A}}> FM9 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW10 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM10 := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0].

Lemma fw10_B (l:side) t:
  l {{B}}> door3 *> FW10 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM10 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw10_A (l:side) t:
  l {{A}}> FM10 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW11 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM11 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].

Lemma fw11_B (l:side) t:
  l {{B}}> door3 *> FW11 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM11 *> [1]^^(t+5) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw11_A (l:side) t:
  l {{A}}> FM11 *> [1]^^(t+5) *> const 0 -->+
  l <{{F}} door1 *> FW12 *> [1]^^(t+5) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM12 := [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0].

Lemma fw12_B (l:side) t:
  l {{B}}> door3 *> FW12 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM12 *> [1]^^(t+4) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw12_A (l:side) t:
  l {{A}}> FM12 *> [1]^^(t+4) *> const 0 -->+
  l <{{F}} door1 *> FW13 *> [1]^^(t+4) *> const 0.
Proof. unfold door1. es. Qed.

Notation FM13 := [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0].
Notation FX13 := [0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0].

Lemma fw13_B (l:side) t:
  l {{B}}> door3 *> FW13 *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} FM13 *> [1]^^(t+2) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fw13_A (l:side) t:
  l {{A}}> FM13 *> [1]^^(t+2) *> const 0 -->+
  l <{{F}} door1 *> FX13 *> [1]^^(t+2) *> const 0.
Proof. unfold door1. es. Qed.


(* ---------------------------------------------------------------- *)
(* General forms of the frontier updates used by the orbit (B excursion
   of an O-state B-type frontier; the following A excursion is the local
   excE_A1 of the main file).  DB = door3 + [0] [1] [2] [1] [5],
   result DB2 = door3 + [0] [1] [0].  Odd parameters only (the orbit uses
   p = 7, b = 15, m = 23); the even cases give other shapes. *)

Notation DB := [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0].
Notation DB2 := [0;1;0;1;0;1;0;0;1;0;0].

(* O, truncated PD body [1]^(2k+3) [0]^2 [1] 1^t  ->  E, P2 [1]^(2k+3) [0] [1] [3] [1]^3 [0] [1] 1^(t-2)
   (W5 -> W6 with k = 2) *)
Lemma fr_OPD_B (l:side) k t:
  l {{B}}> DB *> [1;0] *> W2^^(1+k) *> [0;0;1;0] *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} DB2 *> [1;0] *> W2^^(1+k) *> MID *> [1;0;1;0;1;0] *> [0;1;0] *> [1]^^(t+2) *> const 0.
Proof. es. Qed.

(* phase II -> phase I of the frontier: O, [1]^2 [0] [1] [3] [1]^(2k+1) [0] [1] 1^t
   -> E, [1]^2 [0] [1]^(2k+9) [0]^2 [1] 1^(t+1)   (W11 -> W12 with k = 7) *)
Lemma fr_II_I_B (l:side) k t:
  l {{B}}> DB *> W2 *> MID *> [1;0] *> W2^^k *> [0;1;0] *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} DB2 *> W2 *> [0] *> [1;0] *> W2^^(k+4) *> [0;0;1;0] *> [1]^^(t+5) *> const 0.
Proof. es. Qed.

(* birth B2: O, [1] [0] [1]^(2k+5) [0]^2 [1] 1^t
   -> E, P0 [1]^4 [0] [1]^(2k+4) [0] [1]^2, then a fresh frontier W0 = [0] [1] [3] 1^(t-2)
   (W13 -> new level + W0 with k = 9; m = 2k+5 >= 5, m = 3 gives another shape) *)
Lemma fr_birthB2_B (l:side) k t:
  l {{B}}> DB *> [1;0] *> [0] *> [1;0] *> W2^^(2+k) *> [0;0;1;0] *> [1]^^(4+t) *> const 0 -->+
  l <{{F}} DB2 *> W2^^2 *> [0] *> W2^^(2+k) *> [0] *> W2 *> FW0 *> [1]^^(t+2) *> const 0.
Proof. es. Qed.

(* ---------------------------------------------------------------- *)
(* The orbit as one uniform statement. *)

Definition FWl (i:nat) : list Sym :=
  match i with
  | 0%nat => FW0
  | 1%nat => FW1
  | 2%nat => FW2
  | 3%nat => FW3
  | 4%nat => FW4
  | 5%nat => FW5
  | 6%nat => FW6
  | 7%nat => FW7
  | 8%nat => FW8
  | 9%nat => FW9
  | 10%nat => FW10
  | 11%nat => FW11
  | 12%nat => FW12
  | 13%nat => FW13
  | _ => FX13
  end.
(* tail after the visit: [1]^^(4+t) becomes [1]^^(t + tl i) *)
Definition tl (i:nat) : nat :=
  match i with
  | 0%nat => 3
  | 3%nat => 6
  | 5%nat => 2
  | 11%nat => 5
  | 13%nat => 2
  | _ => 4
  end.

(* one visit (B excursion, then A excursion, through the frontier door)
   moves the frontier from W_i to W_(i+1) (i = 13: birth, FWl 14 = FX13) *)
Lemma front_visit i t:
  i <= 13 ->
  exists M:side,
    (forall l, l {{B}}> door3 *> FWl i *> [1]^^(4+t) *> const 0 -->+ l <{{F}} M) /\
    (forall l, l {{A}}> M -->+ l <{{F}} door1 *> FWl (S i) *> [1]^^(t + tl i) *> const 0).
Proof.
  intros Hi.
  destruct i as [|i].
  { exists (FM0 *> [1]^^(t+3) *> const 0). split.
    - intros l0. exact (fw0_B l0 t).
    - intros l0. change (FWl (S 0%nat)) with FW1.
      change (tl 0%nat) with 3%nat. exact (fw0_A l0 t). }
  destruct i as [|i].
  { exists (FM1 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw1_B l0 t).
    - intros l0. change (FWl (S 1%nat)) with FW2.
      change (tl 1%nat) with 4%nat. exact (fw1_A l0 t). }
  destruct i as [|i].
  { exists (FM2 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw2_B l0 t).
    - intros l0. change (FWl (S 2%nat)) with FW3.
      change (tl 2%nat) with 4%nat. exact (fw2_A l0 t). }
  destruct i as [|i].
  { exists (FM3 *> [1]^^(t+6) *> const 0). split.
    - intros l0. exact (fw3_B l0 t).
    - intros l0. change (FWl (S 3%nat)) with FW4.
      change (tl 3%nat) with 6%nat. exact (fw3_A l0 t). }
  destruct i as [|i].
  { exists (FM4 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw4_B l0 t).
    - intros l0. change (FWl (S 4%nat)) with FW5.
      change (tl 4%nat) with 4%nat. exact (fw4_A l0 t). }
  destruct i as [|i].
  { exists (FM5 *> [1]^^(t+2) *> const 0). split.
    - intros l0. exact (fw5_B l0 t).
    - intros l0. change (FWl (S 5%nat)) with FW6.
      change (tl 5%nat) with 2%nat. exact (fw5_A l0 t). }
  destruct i as [|i].
  { exists (FM6 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw6_B l0 t).
    - intros l0. change (FWl (S 6%nat)) with FW7.
      change (tl 6%nat) with 4%nat. exact (fw6_A l0 t). }
  destruct i as [|i].
  { exists (FM7 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw7_B l0 t).
    - intros l0. change (FWl (S 7%nat)) with FW8.
      change (tl 7%nat) with 4%nat. exact (fw7_A l0 t). }
  destruct i as [|i].
  { exists (FM8 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw8_B l0 t).
    - intros l0. change (FWl (S 8%nat)) with FW9.
      change (tl 8%nat) with 4%nat. exact (fw8_A l0 t). }
  destruct i as [|i].
  { exists (FM9 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw9_B l0 t).
    - intros l0. change (FWl (S 9%nat)) with FW10.
      change (tl 9%nat) with 4%nat. exact (fw9_A l0 t). }
  destruct i as [|i].
  { exists (FM10 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw10_B l0 t).
    - intros l0. change (FWl (S 10%nat)) with FW11.
      change (tl 10%nat) with 4%nat. exact (fw10_A l0 t). }
  destruct i as [|i].
  { exists (FM11 *> [1]^^(t+5) *> const 0). split.
    - intros l0. exact (fw11_B l0 t).
    - intros l0. change (FWl (S 11%nat)) with FW12.
      change (tl 11%nat) with 5%nat. exact (fw11_A l0 t). }
  destruct i as [|i].
  { exists (FM12 *> [1]^^(t+4) *> const 0). split.
    - intros l0. exact (fw12_B l0 t).
    - intros l0. change (FWl (S 12%nat)) with FW13.
      change (tl 12%nat) with 4%nat. exact (fw12_A l0 t). }
  destruct i as [|i].
  { exists (FM13 *> [1]^^(t+2) *> const 0). split.
    - intros l0. exact (fw13_B l0 t).
    - intros l0. change (FWl (S 13%nat)) with FX13.
      change (tl 13%nat) with 2%nat. exact (fw13_A l0 t). }
  lia.
Qed.

(* ---------------------------------------------------------------- *)
(* Frontier tails relative to a base b: the frontier W_i carries
   [1]^(4 + b + ofs i); a visit keeps b (tl i = 4 + ofs (i+1) - ofs i). *)

Definition ofs (i:nat) : nat :=
  match i with
  | 0%nat => 2
  | 1%nat | 2%nat | 3%nat => 1
  | 4%nat | 5%nat => 3
  | 12%nat | 13%nat => 2
  | 14%nat => 0
  | _ => 1
  end.

Lemma ofs_tl i b: i <= 13 -> b + ofs i + tl i = 4 + (b + ofs (S i)).
Proof.
  intros Hi.
  do 14 (destruct i as [|i]; [ cbn [ofs tl]; lia | ]). lia.
Qed.

(* A B-type P0 parent (O: p = 2m+1, q-run 2(3+q), last run 2s+4) with the
   frontier W_i behind it, written from the parent's door on (door3 first).
   E form: p = 2(2+m), q-run 2(2+q). *)
Notation DELBO := [0;1;0;1;1;0;1;0;1;1;1;1;1;0].
Notation DELBE := [0;1;0;1;1;1;0;0].

Definition ZO m q s i b : side :=
  DELBO *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> W2^^s *> [1] *>
  door3 *> FWl i *> [1]^^(4+(b + ofs i)) *> const 0.

Definition ZE m q s i b : side :=
  DELBE *> W2^^(2+m) *> [0] *> W2^^(2+q) *> [0] *> W2^^s *> [1] *>
  door3 *> FWl i *> [1]^^(4+(b + ofs i)) *> const 0.

(* one visit to a B-type level: B excursion then A excursion through the
   door; the level is left behind door1 (the door moves 4 cells left for
   the next visit, as in VB of the main file) *)
Definition visitB (X Y:side) : Prop :=
  exists M:side,
    (forall l, l {{B}}> door3 *> X -->+ l <{{F}} M) /\
    (forall l, l {{A}}> M -->+ l <{{F}} door1 *> Y).

(* O visit of the parent: it passes, the frontier goes W_i -> W_(i+1) *)
Lemma vis_O m q s i b:
  i <= 13 -> visitB (ZO m q s i b) (ZE m q (s+1) (S i) b).
Proof.
  intros Hi.
  destruct (front_visit i (b + ofs i) Hi) as [M [HB HA]].
  eexists. split.
  - intros l. unfold ZO, door3.
    exact (excP0_B_e l _ _ _ m q s HB HA).
  - intros l. unfold ZE.
    rewrite resplit_B.
    rewrite <- (ofs_tl i b Hi).
    replace (2+m) with (m+2) by lia.
    unfold door1. exact (excE_A1 l _).
Qed.

(* E visit of the parent: only p decreases (local excursions) *)
Lemma vis_E m q s i b:
  visitB (ZE m (1+q) s i b) (ZO (1+m) q s i b).
Proof.
  eexists. split.
  - intros l. unfold ZE, door3.
    exact (excE_B1 l ([1;0] *> W2^^(1+m) *> [0] *> W2^^(2+(1+q)) *> [0] *> W2^^s *> [1] *>
      [0;1;0;1;0;1;0] *> FWl i *> [1]^^(4+(b + ofs i)) *> const 0)).
  - intros l. unfold ZO, door1.
    exact (excE_B2 l _).
Qed.

Inductive visits : nat -> side -> side -> Prop :=
| visits0 X : visits 0 X X
| visitsS k X Y Z : visitB X Y -> visits k Y Z -> visits (S k) X Z.

(* The frontier stays in the W family: as long as the parent has q-budget,
   every two visits of the parent (one pass) move the frontier one step
   along W0 .. W13, and the 14th step is the birth B2 (FWl 14 = FX13,
   a new level followed by a fresh W0).  The base b of the tail is kept. *)
Theorem frontier_orbit j: forall m q s i b,
  i + j <= 14 ->
  visits (j+j) (ZO m (j+q) s i b) (ZO (m+j) q (s+j) (i+j) b).
Proof.
  induction j as [|j IH]; intros m q s i b Hij.
  - replace (m+0) with m by lia. replace (s+0) with s by lia. replace (i+0) with i by lia.
    constructor.
  - replace (S j + S j) with (S (S (j+j))) by lia.
    eapply visitsS. { apply vis_O. lia. }
    replace (S j + q) with (1 + (j + q)) by lia.
    eapply visitsS. { apply vis_E. }
    replace (m + S j) with ((1+m) + j) by lia.
    replace (s + S j) with ((s+1) + j) by lia.
    replace (i + S j) with (S i + j) by lia.
    apply IH. lia.
Qed.

(* ---------------------------------------------------------------- *)
(* The first pass of a level just born by B2.  After fr_birthB2_B and the
   local excursions the new level is a B-type P0 level whose last run is
   only [1]^2, directly followed by W0 (there is no clean door in front of
   the frontier yet), so frontier_orbit does not apply.  Its first O visit
   is proved as a whole: O,P0(3, 2(3+k), 2) + W0  ->  E,P0(6, 2(2+k), 4) + W1,
   which is ZE 1 k 0 1 b, the start of frontier_orbit's E/O cycle. *)
Definition YOf k b : side :=
  DELBO *> [1;0] *> W2 *> [0] *> W2^^(3+k) *> [0] *> W2 *>
  FW0 *> [1]^^(4+(b + ofs 0)) *> const 0.

Lemma vis_first k b: visitB (YOf k b) (ZE 1 k 0 1 b).
Proof.
  exists (DB2 *> W2^^3 *> [0] *> W2^^(2+k) *> [0] *> W2 *> [1] *> door1 *> FW1 *> [1]^^(4+(b + ofs 1)) *> const 0).
  split.
  - intros l. unfold YOf, door1, door3. cbn [ofs]. es.
  - intros l. unfold ZE, door1, door3. cbn [ofs].
    exact (excE_A1 l _).
Qed.

(* ---------------------------------------------------------------- *)
(* Lifting: a B-type P0 parent (S even) transports any visit sequence of
   the part behind it.  ZOg / ZEg = parent level followed by an arbitrary
   child part X (written from the child's door on). *)

Definition ZOg m q s (X:side) : side :=
  DELBO *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> W2^^s *> [1] *> door3 *> X.
Definition ZEg m q s (X:side) : side :=
  DELBE *> W2^^(2+m) *> [0] *> W2^^(2+q) *> [0] *> W2^^s *> [1] *> door3 *> X.

Lemma vis_O_gen m q s X Y:
  visitB X Y -> visitB (ZOg m q s X) (ZEg m q (s+1) Y).
Proof.
  intros [M [HB HA]].
  eexists. split.
  - intros l. unfold ZOg, door3.
    exact (excP0_B_e l _ _ _ m q s HB HA).
  - intros l. unfold ZEg.
    rewrite resplit_B.
    replace (2+m) with (m+2) by lia.
    unfold door1. exact (excE_A1 l _).
Qed.

Lemma vis_E_gen m q s X:
  visitB (ZEg m (1+q) s X) (ZOg (1+m) q s X).
Proof.
  eexists. split.
  - intros l. unfold ZEg, door3.
    exact (excE_B1 l ([1;0] *> W2^^(1+m) *> [0] *> W2^^(2+(1+q)) *> [0] *> W2^^s *> [1] *>
      [0;1;0;1;0;1;0] *> X)).
  - intros l. unfold ZOg, door1.
    exact (excE_B2 l _).
Qed.

Lemma visits_app a b X Y Z: visits a X Y -> visits b Y Z -> visits (a+b) X Z.
Proof.
  intros H1 H2. induction H1 as [X|k X Y' Z' H H1 IH].
  - exact H2.
  - cbn. eapply visitsS. exact H. exact (IH H2).
Qed.

(* every visit of the child costs the parent two visits (one pass) *)
Theorem lift n: forall m q s X Y,
  visits n X Y -> visits (n+n) (ZOg m (n+q) s X) (ZOg (m+n) q (s+n) Y).
Proof.
  induction n as [|n IH]; intros m q s X Y H.
  - inversion H; subst.
    replace (m+0) with m by lia. replace (s+0) with s by lia. constructor.
  - inversion H as [|k X' Y' Z' H1 H2]; subst.
    replace (S n + S n) with (S (S (n+n))) by lia.
    eapply visitsS. { apply vis_O_gen. exact H1. }
    replace (S n + q) with (1 + (n + q)) by lia.
    eapply visitsS. { apply vis_E_gen. }
    replace (m + S n) with ((1+m) + n) by lia.
    replace (s + S n) with ((s+1) + n) by lia.
    apply IH. exact H2.
Qed.

(* ---------------------------------------------------------------- *)
(* After the birth: the new level (FX13 = E,P0(4,22,2) + W0) and its orbit. *)

Lemma vis_birthE b:
  visitB (FX13 *> [1]^^(4+(2+b)) *> const 0) (YOf 8 b).
Proof.
  eexists. split.
  - intros l. unfold door3.
    exact (excE_B1 l ([1;0;1;0;1;0] *> [0] *> W2^^11 *> [0] *> W2 *> FW0 *> [1]^^(4+(2+b)) *> const 0)).
  - intros l. unfold YOf, door1. cbn [ofs].
    replace (4+(b+2)) with (4+(2+b)) by lia.
    exact (excE_B2 l _).
Qed.

(* the new level: 17 visits from birth until its q-budget is used up
   (its frontier then stands at W8, as in the real data, where it freezes) *)
Theorem newlevel_orbit b:
  visits 17 (FX13 *> [1]^^(4+(2+b)) *> const 0) (ZO 9 0 7 8 b).
Proof.
  eapply visitsS. { apply vis_birthE. }
  eapply visitsS. { apply vis_first. }
  eapply visitsS. { apply (vis_E 1 7 0 1 b). }
  exact (frontier_orbit 7 2 0 0 1 b ltac:(lia)).
Qed.

(* Whole cycle seen from a B-type P0 parent with frontier W0: 14 passes
   up to the birth B2, then 17 visits of the new level, transported by
   the parent (34 more parent visits). *)
Theorem birth_cycle m q s b:
  visits (28 + 34) (ZO m (14 + (17 + q)) s 0 (2+b))
                   (ZOg (m+14+17) q (s+14+17) (ZO 9 0 7 8 b)).
Proof.
  apply visits_app with (Y := ZO (m+14) (17+q) (s+14) 14 (2+b)).
  - exact (frontier_orbit 14 m (17+q) s 0 (2+b) ltac:(lia)).
  - change (ZO (m+14) (17+q) (s+14) 14 (2+b))
      with (ZOg (m+14) (17+q) (s+14) (FX13 *> [1]^^(4+(2+b + 0)) *> const 0)).
    replace (2+b+0) with (2+b) by lia.
    exact (lift 17 (m+14) q (s+14) _ _ (newlevel_orbit b)).
Qed.
