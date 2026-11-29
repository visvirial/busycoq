(* Level-1 rules of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF (BB(6) holdout).
   This file proves rules only; it does not prove nonhalting.

   Notation of the comments: [k] is the word 1^k 0, so [1] = 10, [3] = 1110, [0] = 0.
   PRE = [1]^3 [0] [1] [0].  All configurations are left-edge records in state A.

   Phase II (the head never reads r, so r is arbitrary):
     <A PRE [1]^a [0] [1] [3] [1]^b [0] [1] [3] r          a odd
       --> <A PRE [1]^(a-2) [0] [1] [3] [1]^(b+6) [0] [1] [3] r
   Phase I, while level 2 is in stage S1 (R is arbitrary):
     <A PRE [1]^a [0] [1]^b [0] [1] [3]^2 [1]^c [0] [1]^p [0] [1]^q [0] [1] [3]^r R
       a, c, p, q even, b odd
       --> (a+2, b-2, c+2, p+2, q-4, r+2)
   Phase I, while level 2 is in stage S2 (R is arbitrary):
     <A PRE [1]^a [0] [1]^b [0] [1] [3]^2 [1]^c [0] [1]^p [0] [1] [3]^q [2] [3]^r R
       a, c even, b, p odd
       --> (a+2, b-2, c+2, p-2, q+2, r)
   Even counts are written as (1010)^k, odd ones as 10 (1010)^k.
   In phase I the count a is written as 1+a: the leftward sweep in state F
   turns into a shift rule only after the first 1010 block.
   Counts that grow are written x+k on the right-hand side, so that the tape
   produced by es matches the target syntactically and es stops there.

   The second part of the file (Rules 0-14, after L1_run) covers the whole
   level hierarchy.  Level 1 alternates between an E form ([1]^3 [0] [1] [0])
   and an O form ([1]^2 [0] [1] [2] [1] [5]); deeper levels k >= 2 have
   delimiters DEL t e (t = type A/B, e = E/O) and are visited through a door
   seven cells left of their delimiter (VA / VB, visit, ok above).
     Rule 0,1   level-0 head toggles (fixE, fixO)
     Rule 2-6   level-1 updates: E->O, O phase II -> E, O PD -> E P2,
                O phase I -> E (passes a visit to level 2), O P1(q=1) -> E PD
     Rule 7-11  the same updates for a level k >= 2, in excursion and list form
     Rule 12,13 one level-1 group in phase I / phase II, and their n-fold runs
     Rule 14    level-1 phase II -> phase I transition (5 left-edge records),
                with the two excursions into level 2 as hypotheses. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.

Open Scope list.


Definition tm := Eval compute in (TM_from_str "1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF").

Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Notation W2 := [1;0;1;0].          (* [1]^2 *)
Notation W3 := [1;1;1;0].          (* [3] *)
Notation PRE := [1;0;1;0;1;0;0;1;0;0].          (* [1]^3 [0] [1] [0] *)
Notation MID := [0;1;0;1;1;1;0].                (* [0] [1] [3] *)
Notation MID2 := [0;1;0;1;1;1;0;1;1;1;0].       (* [0] [1] [3]^2 *)

(* ---------------------------------------------------------------- *)
(* Phase II:  a = 2k+1 *)

Definition C2 k b (r:side) :=
  const 0 <{{A}} PRE *> [1;0] *> W2^^k *> MID *> [1;0]^^b *> MID *> r.

Lemma P2_step k b r:
  C2 (2+k) b r -->+ C2 (1+k) (6+b) r.
Proof.
  es.
Qed.

Lemma P2_step' k b r:
  C2 (2+k) b r -->* C2 (1+k) (6+b) r.
Proof.
  apply progress_evstep, P2_step.
Qed.

(* the whole phase II: a = 2k+3 goes down to a = 3 *)
Lemma P2_run k b r:
  C2 (1+k) b r -->* C2 1 (k*6+b) r.
Proof.
  gen b.
  ind k P2_step'.
Qed.

(* ---------------------------------------------------------------- *)
(* Phase I with level 2 in stage S1:
   a = 2a', b = 2b'+1, c = 2c', p = 2p', q = 2q' *)

Definition G1 a b c p q r (R:side) :=
  const 0 <{{A}} PRE *> W2^^a *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^c
    *> [0] *> W2^^p *> [0] *> W2^^q *> [0;1;0] *> W3^^r *> R.

Lemma G1_step a b c p q r R:
  G1 (1+a) (1+b) c (1+p) (2+q) r R -->+ G1 (a+2) b (c+1) (p+2) q (r+2) R.
Proof.
  es.
Qed.

Lemma G1_step' a b c p q r R:
  G1 (1+a) (1+b) c (1+p) (2+q) r R -->* G1 (a+2) b (c+1) (p+2) q (r+2) R.
Proof.
  apply progress_evstep, G1_step.
Qed.

Lemma G1_run n a b c p q r R:
  G1 (1+a) (n+b) c (1+p) (n+n+q) r R -->* G1 (1+n+a) b (n+c) (1+n+p) q (n+n+r) R.
Proof.
  gen a c p r.
  induction n; intros.
  - finish.
  - replace (S n + b) with (1 + (n + b)) by lia.
    replace (S n + S n + q) with (2 + (n + n + q)) by lia.
    follow G1_step'.
    replace (a + 2) with (1 + (a + 1)) by lia.
    replace (p + 2) with (1 + (p + 1)) by lia.
    follow IHn.
    finish.
Qed.

(* ---------------------------------------------------------------- *)
(* Phase I with level 2 in stage S2:
   a = 2a', b = 2b'+1, c = 2c', p = 2p'+1 *)

Definition G2 a b c p q r (R:side) :=
  const 0 <{{A}} PRE *> W2^^a *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^c
    *> [0] *> [1;0] *> W2^^p *> [0;1;0] *> W3^^q *> [1;1;0] *> W3^^r *> R.

Lemma G2_step a b c p q r R:
  G2 (1+a) (1+b) c (1+p) q r R -->+ G2 (a+2) b (c+1) p (q+2) r R.
Proof.
  es.
Qed.

Lemma G2_step' a b c p q r R:
  G2 (1+a) (1+b) c (1+p) q r R -->* G2 (a+2) b (c+1) p (q+2) r R.
Proof.
  apply progress_evstep, G2_step.
Qed.

Lemma G2_run n a b c p q r R:
  G2 (1+a) (n+b) c (n+p) q r R -->* G2 (1+n+a) b (n+c) p (n+n+q) r R.
Proof.
  gen a c q.
  induction n; intros.
  - finish.
  - replace (S n + b) with (1 + (n + b)) by lia.
    replace (S n + p) with (1 + (n + p)) by lia.
    follow G2_step'.
    replace (a + 2) with (1 + (a + 1)) by lia.
    follow IHn.
    finish.
Qed.

(* ---------------------------------------------------------------- *)
(* Phase I of level 1 with level 2 in the later stages S3--S7.
   Level 2 alternates between two left delimiters, one per level-1 group:
     E = [0] [1] [0]      O = [0]^2 [1] [5]
   The step lemmas below are one level-1 group each; the run lemmas
   compose one round (two groups, or four when level 3 also alternates,
   with delimiters [0] [1] [3] [0] and [0] [1] [2] [1] [5]).
   Stage S6 also changes the first block of level 4. *)

Notation DE := [0;1;0;0].
Notation DO := [0;0;1;0;1;1;1;1;1;0].
Notation DY0 := [0;1;0;1;1;1;0;0].
Notation DY1 := [0;1;0;1;1;0;1;0;1;1;1;1;1;0].

Lemma S3e_step a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> [1;0] *> W2^^p *> W3^^q *> [1;1;0] *> W3^^r *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> W2^^p *> W3^^q *> [1;1;0] *> W3^^r *> R.
Proof.
  es.
Qed.

Lemma S3e_step' a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> [1;0] *> W2^^p *> W3^^q *> [1;1;0] *> W3^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> W2^^p *> W3^^q *> [1;1;0] *> W3^^r *> R.
Proof.
  apply progress_evstep, S3e_step.
Qed.

Lemma S3o_step a b c m q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> W2^^m *> W3^^(6+q) *> [1;1;0] *> W3^^r *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> [1;0] *> W2^^(m+8) *> W3^^q *> [1;1;0] *> W3^^r *> R.
Proof.
  es.
Qed.

Lemma S3o_step' a b c m q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> W2^^m *> W3^^(6+q) *> [1;1;0] *> W3^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> [1;0] *> W2^^(m+8) *> W3^^q *> [1;1;0] *> W3^^r *> R.
Proof.
  apply progress_evstep, S3o_step.
Qed.

Lemma S4e_step a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> W2^^q *> W3^^r *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> [1;0] *> W2^^p *> [0] *> W2^^q *> W3^^r *> R.
Proof.
  es.
Qed.

Lemma S4e_step' a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> W2^^q *> W3^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> [1;0] *> W2^^p *> [0] *> W2^^q *> W3^^r *> R.
Proof.
  apply progress_evstep, S4e_step.
Qed.

Lemma S4o_step a b c m q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> W2^^q *> W3^^(8+r) *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> W2^^(q+9) *> W3^^r *> R.
Proof.
  es.
Qed.

Lemma S4o_step' a b c m q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> W2^^q *> W3^^(8+r) *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> W2^^(q+9) *> W3^^r *> R.
Proof.
  apply progress_evstep, S4o_step.
Qed.

Lemma S5e_step a b c p q s R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^s *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> [1;0] *> W2^^p *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^s *> R.
Proof.
  es.
Qed.

Lemma S5e_step' a b c p q s R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^s *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> [1;0] *> W2^^p *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^s *> R.
Proof.
  apply progress_evstep, S5e_step.
Qed.

Lemma S5o0_step a b c m q s t u R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY0 *> [1;0] *> W2^^t *> MID *> [1;0] *> W2^^u *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY1 *> W2^^t *> MID *> [1;0] *> W2^^u *> R.
Proof.
  es.
Qed.

Lemma S5o0_step' a b c m q s t u R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY0 *> [1;0] *> W2^^t *> MID *> [1;0] *> W2^^u *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY1 *> W2^^t *> MID *> [1;0] *> W2^^u *> R.
Proof.
  apply progress_evstep, S5o0_step.
Qed.

Lemma S5o1_step a b c m q s t u R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY1 *> W2^^(2+t) *> MID *> [1;0] *> W2^^u *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY0 *> [1;0] *> W2^^(t+1) *> MID *> [1;0] *> W2^^(u+3) *> R.
Proof.
  es.
Qed.

Lemma S5o1_step' a b c m q s t u R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY1 *> W2^^(2+t) *> MID *> [1;0] *> W2^^u *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY0 *> [1;0] *> W2^^(t+1) *> MID *> [1;0] *> W2^^(u+3) *> R.
Proof.
  apply progress_evstep, S5o1_step.
Qed.

Lemma S6o0_step a b c m q s t u v R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY0 *> W2^^(1+t) *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^v *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY1 *> [1;0] *> W2^^t *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^v *> R.
Proof.
  es.
Qed.

Lemma S6o0_step' a b c m q s t u v R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY0 *> W2^^(1+t) *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^v *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY1 *> [1;0] *> W2^^t *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^v *> R.
Proof.
  apply progress_evstep, S6o0_step.
Qed.

Lemma S6o1_step a b c m q s t u v x w R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY1 *> [1;0] *> W2^^t *> [0] *> [1;0] *> W2^^(1+u) *> MID2 *> W2^^v *> [0] *> [1;0] *> W2^^(1+x) *> [0;1;0] *> W3^^w *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY0 *> W2^^(t+2) *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^(v+1) *> [0] *> [1;0] *> W2^^x *> [0;1;0] *> W3^^(w+2) *> R.
Proof.
  es.
Qed.

Lemma S6o1_step' a b c m q s t u v x w R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> DY1 *> [1;0] *> W2^^t *> [0] *> [1;0] *> W2^^(1+u) *> MID2 *> W2^^v *> [0] *> [1;0] *> W2^^(1+x) *> [0;1;0] *> W3^^w *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+1) *> DY0 *> W2^^(t+2) *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^(v+1) *> [0] *> [1;0] *> W2^^x *> [0;1;0] *> W3^^(w+2) *> R.
Proof.
  apply progress_evstep, S6o1_step.
Qed.

Lemma S7e_step a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> [1;0] *> W2^^p *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> W2^^p *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R.
Proof.
  es.
Qed.

Lemma S7e_step' a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DE *> [1;0] *> W2^^p *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DO *> W2^^p *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R.
Proof.
  apply progress_evstep, S7e_step.
Qed.

Lemma S7o_step a b c m q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> [1;0] *> W2^^(m+1) *> MID *> [1;0] *> W2^^(q+3) *> MID *> [1;0]^^r *> R.
Proof.
  es.
Qed.

Lemma S7o_step' a b c m q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^c *> DO *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(c+1) *> DE *> [1;0] *> W2^^(m+1) *> MID *> [1;0] *> W2^^(q+3) *> MID *> [1;0]^^r *> R.
Proof.
  apply progress_evstep, S7o_step.
Qed.

(* stage S3 of level 2, two level-1 groups per round *)
Lemma S3_run n a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(n+n+b) *> MID2 *> W2^^c *> DE *> [1;0] *> W2^^p *> W3^^(n*6+q) *> [1;1;0] *> W3^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(1+n+n+a) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(n+n+c) *> DE *> [1;0] *> W2^^(n*8+p) *> W3^^q *> [1;1;0] *> W3^^r *> R.
Proof.
  gen a c p.
  induction n; intros.
  - finish.
  - follow (S3e_step' a (1+(n+n+b)) c p (S n*6+q) r R).
    follow (S3o_step' (a+1) (n+n+b) (c+1) p (n*6+q) r R).
    follow (IHn (a+2) (c+2) (p+8)).
    finish.
Qed.

(* stage S4 of level 2 *)
Lemma S4_run n a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(n+n+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> W2^^q *> W3^^(n*8+r) *> R -->*
  const 0 <{{A}} PRE *> W2^^(1+n+n+a) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(n+n+c) *> DE *> W2^^(1+(n+p)) *> [0] *> W2^^(n*9+q) *> W3^^r *> R.
Proof.
  gen a c p q.
  induction n; intros.
  - finish.
  - follow (S4e_step' a (1+(n+n+b)) c p q (S n*8+r) R).
    follow (S4o_step' (a+1) (n+n+b) (c+1) p q (n*8+r) R).
    follow (IHn (a+2) (c+2) (p+1) (q+9)).
    finish.
Qed.

(* stage S7 of level 2 (level-2 phase II) *)
Lemma S7_run n a b c p q r R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(n+n+b) *> MID2 *> W2^^c *> DE *> [1;0] *> W2^^(1+n+p) *> MID *> [1;0] *> W2^^q *> MID *> [1;0]^^r *> R -->*
  const 0 <{{A}} PRE *> W2^^(1+n+n+a) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(n+n+c) *> DE *> [1;0] *> W2^^(1+p) *> MID *> [1;0] *> W2^^(n*3+q) *> MID *> [1;0]^^r *> R.
Proof.
  gen a c q.
  induction n; intros.
  - finish.
  - follow (S7e_step' a (1+(n+n+b)) c (1+S n+p) q r R).
    follow (S7o_step' (a+1) (n+n+b) (c+1) (n+p) q r R).
    follow (IHn (a+2) (c+2) (q+3)).
    finish.
Qed.

(* stage S5: level 2 in phase I, level 3 in phase II, four level-1 groups per round *)
Lemma S5_run n a b c p q s t u R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(n*4+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> [1;0] *> W2^^(n+n+q) *> MID2 *> [1;0] *> W2^^s *> DY0 *> [1;0] *> W2^^(1+n+t) *> MID *> [1;0] *> W2^^u *> R -->*
  const 0 <{{A}} PRE *> W2^^(1+n*4+a) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(n*4+c) *> DE *> W2^^(1+(n+n+p)) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(n+n+s) *> DY0 *> [1;0] *> W2^^(1+t) *> MID *> [1;0] *> W2^^(n*3+u) *> R.
Proof.
  gen a c p s u.
  induction n; intros.
  - finish.
  - follow (S5e_step' a (3+(n*4+b)) c p (2+(n+n+q)) s (DY0 *> [1;0] *> W2^^(1+S n+t) *> MID *> [1;0] *> W2^^u *> R)).
    follow (S5o0_step' (a+1) (2+(n*4+b)) (c+1) p (1+(n+n+q)) s (1+S n+t) u R).
    follow (S5e_step' (a+2) (1+(n*4+b)) (c+2) (p+1) (1+(n+n+q)) (s+1) (DY1 *> W2^^(1+S n+t) *> MID *> [1;0] *> W2^^u *> R)).
    follow (S5o1_step' (a+3) (n*4+b) (c+3) (p+1) (n+n+q) (s+1) (n+t) u R).
    follow (IHn (a+4) (c+4) (p+2) (s+2) (u+3)).
    finish.
Qed.

(* stage S6: level 2 in phase I, level 3 in phase I, level 4 in its S1-like stage *)
Lemma S6_run n a b c p q s t u v x w R:
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(n*4+b) *> MID2 *> W2^^c *> DE *> W2^^(1+p) *> [0] *> [1;0] *> W2^^(n+n+q) *> MID2 *> [1;0] *> W2^^s *> DY0 *> W2^^(1+t) *> [0] *> [1;0] *> W2^^(n+u) *> MID2 *> W2^^v *> [0] *> [1;0] *> W2^^(n+x) *> [0;1;0] *> W3^^w *> R -->*
  const 0 <{{A}} PRE *> W2^^(1+n*4+a) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(n*4+c) *> DE *> W2^^(1+(n+n+p)) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(n+n+s) *> DY0 *> W2^^(1+(n+t)) *> [0] *> [1;0] *> W2^^u *> MID2 *> W2^^(n+v) *> [0] *> [1;0] *> W2^^x *> [0;1;0] *> W3^^(n+n+w) *> R.
Proof.
  gen a c p s t v w.
  induction n; intros.
  - finish.
  - follow (S5e_step' a (3+(n*4+b)) c p (2+(n+n+q)) s (DY0 *> W2^^(1+t) *> [0] *> [1;0] *> W2^^(S n+u) *> MID2 *> W2^^v *> [0] *> [1;0] *> W2^^(S n+x) *> [0;1;0] *> W3^^w *> R)).
    follow (S6o0_step' (a+1) (2+(n*4+b)) (c+1) p (1+(n+n+q)) s t (S n+u) v ([0] *> [1;0] *> W2^^(S n+x) *> [0;1;0] *> W3^^w *> R)).
    follow (S5e_step' (a+2) (1+(n*4+b)) (c+2) (p+1) (1+(n+n+q)) (s+1) (DY1 *> [1;0] *> W2^^t *> [0] *> [1;0] *> W2^^(S n+u) *> MID2 *> W2^^v *> [0] *> [1;0] *> W2^^(S n+x) *> [0;1;0] *> W3^^w *> R)).
    follow (S6o1_step' (a+3) (n*4+b) (c+3) (p+1) (n+n+q) (s+1) t (n+u) v (n+x) w R).
    follow (IHn (a+4) (c+4) (p+2) (s+2) (t+1) (v+1) (w+2)).
    finish.
Qed.


(* ---------------------------------------------------------------- *)
(* Level interface.  A visit to a level consists of exactly two excursions
   through a door inside the last run of the level before it.  The door is
   the 0 cell seven cells left of the level's delimiter; l is everything left
   of the door and is never read.  One excursion enters in state A, the other
   in state B, and both come back in state F, one cell left of the door.
   Which of the two does the actual update depends on the 4-cell phase:
   for an A-type level (delimiters [0] [1] [0] / [0]^2 [1] [5]) the A excursion
   comes first, for a B-type level ([0] [1] [3] [0] / [0] [1] [2] [1] [5]) the
   B excursion comes first.

   Excursions into an E-state level (the visit only turns E into O):
     A-type: [0] [1]^3 [0] [1] [0] [1]^(1+p) R
       -A->  [0] [1] [0] [1] [3] [0] [1]^(1+p) R
       -B->  [0] [1] [0]^2 [1] [5] [1]^p R
     B-type: [0] [1]^3 [0] [1] [3] [0] [1]^(1+p) R
       -B->  [0] [1]^3 [0]^2 [1] [5] [1]^p R
       -A->  [0] [1] [0] [1] [2] [1] [5] [1]^p R
   Only the cells up to the first pair of [1]^(1+p) are read. *)

Lemma excE_A1 (l R:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0] *> R -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0] *> R.
Proof.
  es.
Qed.

Lemma excE_A2 (l R:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;0] *> [1;0] *> R -->+
  l <{{F}} [0;1;0;0;0;1;0;1;1;1;1;1;0] *> R.
Proof.
  es.
Qed.

Lemma excE_B1 (l R:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0] *> [1;0] *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> R.
Proof.
  es.
Qed.

Lemma excE_B2 (l R:side):
  l {{A}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0] *> R -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> R.
Proof.
  es.
Qed.

(* Excursions into an O-state level whose body is in phase II
   ([1]^m [0] [1] [3] [1]^q ..., m even).  The local excursion is the same
   rewrite as for an E-state level: for an A-type level it is excE_B2 (taken
   first), for a B-type level it is excE_A1 (taken second).  The other
   excursion, entering in B, does the update m -> m-1, q -> q+6 and turns O
   into E:
     A-type: [0] [1] [0] [1] [2] [1] [5] [1]^m [0] [1] [3] [1]^q R
       -B->  [0] [1] [0] [1] [0] [1]^(m-1) [0] [1] [3] [1]^(q+6) R
     B-type: [0] [1]^3 [0] [1] [2] [1] [5] [1]^m [0] [1] [3] [1]^q R
       -B->  [0] [1]^3 [0] [1] [0] [1]^(m-1) [0] [1] [3] [1]^(q+6) R
   Written with m = 2(2+m'), so m >= 4; q odd = 2q'+1 (_o) or even = 2q' (_e).
   The head turns back before the last pairs of [1]^q; R is never read. *)

Lemma excP2_A_o (l R:side) m q:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> R -->+
  l <{{F}} [0;1;0;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> [1;0] *> W2^^(q+3) *> R.
Proof.
  es.
Qed.

Lemma excP2_A_e (l R:side) m q:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> W2^^q *> R -->+
  l <{{F}} [0;1;0;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> W2^^(q+3) *> R.
Proof.
  es.
Qed.

Lemma excP2_B_o (l R:side) m q:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> [1;0] *> W2^^(q+3) *> R.
Proof.
  es.
Qed.

Lemma excP2_B_e (l R:side) m q:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> W2^^(2+m) *> MID *> W2^^q *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> W2^^(q+3) *> R.
Proof.
  es.
Qed.

(* Excursions into an O-state level whose body is in phase I
   ([1]^m [0] [1]^q [0] [1] [3]^2 [1]^s ...).  The local excursion is again
   excE_B2 (A-type) or excE_A1 (B-type).  The main excursion enters in B and
   contains the whole visit to the next level: two excursions through the
   door seven cells left of the next level's delimiter, given here as
   hypotheses.  The next level has the other type, so for an A-type level
   the inner excursions are B then A, for a B-type level A then B.
   The update is m -> m+3, q -> q-2, s -> s+2 and O turns into E:
     A-type (m, q, s odd):  [0] [1] [0] [1] [2] [1] [5] body R1
                       -->  [0] [1] [0] [1] [0] body' R3
     B-type (m, q odd, s even): [0] [1]^3 [0] [1] [2] [1] [5] body R1
                       -->  [0] [1]^3 [0] [1] [0] body' R3
   The last run is written as (10)^k 1 followed by the next level's door;
   k goes from s-4 to s, the other two pairs are inside R3. *)

Lemma excP1_A (l R1 R2 R3:side) m q s:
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

Lemma excP1_B (l R1 R2 R3:side) m q s:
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

(* ---------------------------------------------------------------- *)
(* Phase I -> phase II transition of a level.
   When the q-run of an O-state phase-I level is down to [1]^3, the next
   visit (excP1_A or excP1_B with q = 0) leaves [1]^1.  Two more update visits finish
   the transition; the E -> O visits in between are the usual ones.
     LO1x: [1]^(2m+1) [0] [1] [0] [1] [3]^2 <s>
       -(pass)->  LED: [1]^(2m+4) [0]^2 [1] [5] <s+2>       (excX_A, excX_B)
     LOD:  [1]^(2m+3) [0]^2 [1] [5] R
       -(no pass)-> E, phase II: [1]^(2m+3) [0] [1] [3] [1]^3 [0] [1] [3] R
                                                             (excD_A, excD_B)
   The A/B order of the inner excursions in excX_A, excX_B is the same as in excP1_A, excP1_B. *)

Notation DEG := [0;0;1;0;1;1;1;1;1;0].

Lemma excX_A (l R1 R2 R3:side) m s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> DEG *> [1;0] *> W2^^(s+2) *> [1] *> R3.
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

Lemma excX_B (l R1 R2 R3:side) m s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> DEG *> W2^^(s+2) *> [1] *> R3.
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

Lemma excD_A (l R:side) m:
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^(1+m) *> DEG *> R -->+
  l <{{F}} [0;1;0;0;1;0;0] *> [1;0] *> W2^^(1+m) *> MID *> [1;0;1;0;1;0] *> MID *> R.
Proof.
  es.
Qed.

Lemma excD_B (l R:side) m:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^(1+m) *> DEG *> R -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> [1;0] *> W2^^(1+m) *> MID *> [1;0;1;0;1;0] *> MID *> R.
Proof.
  es.
Qed.

(* ---------------------------------------------------------------- *)
(* Lists of levels and one visit to them.

   A level is in state E or O and has a phase-I or phase-II body:
     LE1 a q s  E, [1]^(2a+2) [0] [1]^(2q+3) [0] [1] [3]^2 <last run s>
     LO1 m q s  O, [1]^(2m+1) [0] [1]^(2q+3) [0] [1] [3]^2 <last run s>
     LE2 m q r  E, [1]^(2m+5) [0] [1] [3] [1]^(2q+1) [0] [1] [3] <last run r>
     LO2 m q r  O, [1]^(2m+4) [0] [1] [3] [1]^(2q+1) [0] [1] [3] <last run r>
   and the forms seen in the phase I -> phase II transition:
     LE1x a s   E, [1]^(2a+2) [0] [1] [0] [1] [3]^2 <last run s>
     LO1x m s   O, [1]^(2m+1) [0] [1] [0] [1] [3]^2 <last run s>
     LED a s    E, [1]^(2a+2) [0]^2 [1] [5] <last run s>
     LOD m s    O, [1]^(2m+1) [0]^2 [1] [5] <last run s>
   The levels of a list alternate between type A and type B.  A level of
   type A at rest has delimiter DEL true e, one of type B has DEL false e.
   The last run of a level is written up to the door of the next level:
   (10)^(2s+1) 1 for type A, (10)^(2s) 1 for type B, then door3 = 0 (10)^3.

   One visit = two excursions through the door in front of the list.
   Type A: an A excursion only turns the delimiter into its type-B form and
   moves the door segment from door3 to door1 (mid true); a B excursion then
   does the update.  Type B: the B excursion does the update first, leaving the
   delimiter in its type-A form (mid false); the A excursion then restores the
   type-B form.  After the visit the door segment is door1: the level has
   taken two pairs from the run in front of it. *)

Inductive lev : Set :=
| LE1 (a q s : nat)
| LO1 (m q s : nat)
| LE2 (m q r : nat)
| LO2 (m q r : nat)
| LE1x (a s : nat)
| LO1x (m s : nat)
| LED (a s : nat)
| LOD (m s : nat).

Definition isE (x:lev) : bool :=
  match x with LE1 _ _ _ | LE2 _ _ _ | LE1x _ _ | LED _ _ => true | _ => false end.

Definition DEL (ta e:bool) : list Sym :=
  match ta, e with
  | true,  true  => [0;1;0;0]
  | true,  false => [0;0;1;0;1;1;1;1;1;0]
  | false, true  => [0;1;0;1;1;1;0;0]
  | false, false => [0;1;0;1;1;0;1;0;1;1;1;1;1;0]
  end.

Definition door3 : list Sym := [0;1;0;1;0;1;0].
Definition door1 : list Sym := [0;1;0].

Definition lastrun (ta:bool) (s:nat) (r:side) : side :=
  if ta then [1;0] *> W2^^s *> [1] *> r else W2^^s *> [1] *> r.

Definition body (x:lev) (ta:bool) (r:side) : side :=
  match x with
  | LE1 a q s => W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> lastrun ta s r
  | LO1 m q s => [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> lastrun ta s r
  | LE2 m q r' => [1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> MID *> lastrun ta r' r
  | LO2 m q r' => W2^^(2+m) *> MID *> [1;0] *> W2^^q *> MID *> lastrun ta r' r
  | LE1x a s => W2^^(1+a) *> [0] *> [1;0] *> MID2 *> lastrun ta s r
  | LO1x m s => [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> lastrun ta s r
  | LED a s => W2^^(1+a) *> DEG *> lastrun ta s r
  | LOD m s => [1;0] *> W2^^m *> DEG *> lastrun ta s r
  end.

(* encD dA ta L R: the levels L from the first delimiter on; the first level
   has body type ta but its delimiter is drawn in type dA. *)
Fixpoint encD (dA ta:bool) (L:list lev) (R:side) : side :=
  match L with
  | [] => R
  | x :: L' => DEL dA (isE x) *> body x ta (door3 *> encD (negb ta) (negb ta) L' R)
  end.

Definition enc (ta:bool) (L:list lev) (R:side) : side := encD ta ta L R.

Fixpoint visit (L:list lev) : list lev :=
  match L with
  | [] => []
  | LE1 a q s :: L' => LO1 a q s :: L'
  | LE2 m q r :: L' => LO2 m q r :: L'
  | LO2 m q r :: L' => LE2 (m-1) (q+3) r :: L'
  | LO1 m 0 s :: L' => LE1x (m+1) (s+1) :: visit L'
  | LO1 m (S q) s :: L' => LE1 (m+1) q (s+1) :: visit L'
  | LE1x a s :: L' => LO1x a s :: L'
  | LO1x m s :: L' => LED (m+1) (s+1) :: visit L'
  | LED a s :: L' => LOD a s :: L'
  | LOD m s :: L' => LE2 (m-2) 1 s :: L'
  end.

(* the visit stops inside the list and every result is again a normal form *)
Fixpoint ok (L:list lev) : Prop :=
  match L with
  | [] => False
  | LE1 _ _ _ :: _ | LE2 _ _ _ :: _ | LE1x _ _ :: _ | LED _ _ :: _ => True
  | LO2 m _ _ :: _ => 1 <= m
  | LOD m _ :: _ => 2 <= m
  | LO1 _ _ _ :: L' | LO1x _ _ :: L' => ok L'
  end.

Definition mid (ta:bool) (L:list lev) (R:side) : side :=
  if ta then door1 *> encD false true L R else door3 *> encD true false (visit L) R.

Lemma resplit_A s (X:side):
  [1;0] *> W2^^(s+1) *> [1] *> door3 *> X = [1;0] *> W2^^(s+2) *> [1] *> door1 *> X.
Proof.
  unfold door3, door1. rewrite !lpow_add, !Str_app_assoc. reflexivity.
Qed.

Lemma resplit_B s (X:side):
  W2^^(s+1) *> [1] *> door3 *> X = W2^^(s+2) *> [1] *> door1 *> X.
Proof.
  unfold door3, door1. rewrite !lpow_add, !Str_app_assoc. reflexivity.
Qed.

Definition VA (L:list lev) (R:side) : Prop :=
  (forall l, l {{A}}> door3 *> enc true L R -->+ l <{{F}} mid true L R) /\
  (forall l, l {{B}}> mid true L R -->+ l <{{F}} door1 *> enc true (visit L) R).

Definition VB (L:list lev) (R:side) : Prop :=
  (forall l, l {{B}}> door3 *> enc false L R -->+ l <{{F}} mid false L R) /\
  (forall l, l {{A}}> mid false L R -->+ l <{{F}} door1 *> enc false (visit L) R).

(* the local excursion, for any level whose delimiter is in type-A form *)
Lemma local_exc (l T:side) e:
  l {{A}}> door3 *> DEL true e *> T -->+ l <{{F}} door1 *> DEL false e *> T.
Proof.
  destruct e; [ apply excE_A1 | apply excE_B2 ].
Qed.

Lemma visit_spec L:
  ok L -> forall R, VA L R /\ VB L R.
Proof.
  induction L as [|x L IH]; [ intros [] | ].
  intros Hok R.
  destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s]; cbn in Hok.
  - (* LE1 *)
    split; split; intros l.
    + exact (local_exc l _ true).
    + exact (excE_A2 l _).
    + exact (excE_B1 l _).
    + exact (local_exc l _ false).
  - (* LO1 *)
    destruct (IH Hok R) as [[HA1 HA2] [HB1 HB2]].
    destruct q as [|q];
    split; split; intros l;
    cbn [mid enc encD visit isE DEL body lastrun negb].
    + exact (local_exc l _ false).
    + replace (1 + (m + 1)) with (m + 2) by lia.
      rewrite resplit_A.
      exact (excP1_A l _ _ _ m 0 s HB1 HB2).
    + replace (1 + (m + 1)) with (m + 2) by lia.
      rewrite resplit_B.
      exact (excP1_B l _ _ _ m 0 s HA1 HA2).
    + exact (local_exc l _ true).
    + exact (local_exc l _ false).
    + replace (1 + (m + 1)) with (m + 2) by lia.
      rewrite resplit_A.
      exact (excP1_A l _ _ _ m (S q) s HB1 HB2).
    + replace (1 + (m + 1)) with (m + 2) by lia.
      rewrite resplit_B.
      exact (excP1_B l _ _ _ m (S q) s HA1 HA2).
    + exact (local_exc l _ true).
  - (* LE2 *)
    split; split; intros l.
    + exact (local_exc l _ true).
    + exact (excE_A2 l _).
    + exact (excE_B1 l _).
    + exact (local_exc l _ false).
  - (* LO2 *)
    destruct m as [|m]; [ lia | ].
    split; split; intros l.
    + exact (local_exc l _ false).
    + cbn [mid enc encD visit isE DEL body lastrun negb].
      replace (2 + (S m - 1)) with (S m + 1) by lia.
      exact (excP2_A_o l _ (S m) q).
    + cbn [mid enc encD visit isE DEL body lastrun negb].
      replace (2 + (S m - 1)) with (S m + 1) by lia.
      exact (excP2_B_o l _ (S m) q).
    + exact (local_exc l _ true).
  - (* LE1x *)
    split; split; intros l.
    + exact (local_exc l _ true).
    + exact (excE_A2 l _).
    + exact (excE_B1 l _).
    + exact (local_exc l _ false).
  - (* LO1x *)
    destruct (IH Hok R) as [[HA1 HA2] [HB1 HB2]].
    split; split; intros l.
    + exact (local_exc l _ false).
    + cbn [mid enc encD visit isE DEL body lastrun negb].
      replace (1 + (m + 1)) with (m + 2) by lia.
      rewrite resplit_A.
      exact (excX_A l _ _ _ m s HB1 HB2).
    + cbn [mid enc encD visit isE DEL body lastrun negb].
      replace (1 + (m + 1)) with (m + 2) by lia.
      rewrite resplit_B.
      exact (excX_B l _ _ _ m s HA1 HA2).
    + exact (local_exc l _ true).
  - (* LED *)
    split; split; intros l.
    + exact (local_exc l _ true).
    + exact (excE_A2 l _).
    + exact (excE_B1 l _).
    + exact (local_exc l _ false).
  - (* LOD *)
    destruct m as [|[|m]]; [ lia | lia | ].
    split; split; intros l.
    + exact (local_exc l _ false).
    + cbn [mid enc encD visit isE DEL body lastrun negb].
      replace (S (S m) - 2) with m by lia.
      exact (excD_A l _ (S m)).
    + cbn [mid enc encD visit isE DEL body lastrun negb].
      replace (S (S m) - 2) with m by lia.
      exact (excD_B l _ (S m)).
    + exact (local_exc l _ true).
Qed.

(* ---------------------------------------------------------------- *)
(* One group of level 1 in phase I, for any list of levels behind it.
   The last run of level 1 is written W2^^k 1 door3 ([1]^(2k+4) in all);
   level 2 has type A, so its two excursions are A then B.  All four
   left-edge sweeps of the group are inside this one lemma. *)

Lemma L1_group_gen a b k (R1 R2 R3:side):
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^k *> [1] *> R1 -->+
  const 0 <{{A}} PRE *> W2^^(a+2) *> [0] *> [1;0] *> W2^^b *> MID2 *> W2^^(k+2) *> [1] *> R3.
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

Definition L1cfg a b k (L:list lev) (R:side) :=
  const 0 <{{A}} PRE *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+b) *> MID2 *> W2^^k *> [1] *> door3 *> enc true L R.

Lemma L1_group a b k L R:
  ok L -> L1cfg a (1+b) k L R -->+ L1cfg (1+a) b (k+1) (visit L) R.
Proof.
  intros Hok.
  destruct (visit_spec L Hok R) as [[HA HB] _].
  unfold L1cfg.
  replace (1 + (1 + a)) with (a + 2) by lia.
  rewrite resplit_B.
  exact (L1_group_gen a (1+b) k _ _ _ HA HB).
Qed.

Lemma iter_shift {X} (f:X->X) n x: Nat.iter n f (f x) = f (Nat.iter n f x).
Proof.
  induction n as [|n IHn]; simpl; [ reflexivity | rewrite IHn; reflexivity ].
Qed.

(* n groups in a row, as long as every intermediate list is a normal form *)
Lemma L1_run n a b k L R:
  (forall i, i < n -> ok (Nat.iter i visit L)) ->
  L1cfg a (n+b) k L R -->* L1cfg (n+a) b (k+n) (Nat.iter n visit L) R.
Proof.
  revert a k L.
  induction n as [|n IH]; intros a k L Hok.
  - cbn. replace (k+0) with k by lia. finish.
  - eapply evstep_trans.
    { apply progress_evstep.
      replace (S n + b) with (1 + (n + b)) by lia.
      apply L1_group. apply (Hok 0%nat). lia. }
    replace (S n + a) with (n + (1 + a)) by lia.
    replace (k + S n) with ((k+1) + n) by lia.
    replace (Nat.iter (S n) visit L) with (Nat.iter n visit (visit L))
      by (cbn; apply iter_shift).
    apply IH. intros i Hi.
    rewrite iter_shift.
    apply (Hok (S i)). lia.
Qed.
