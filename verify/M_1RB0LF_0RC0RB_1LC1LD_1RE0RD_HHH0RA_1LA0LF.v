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

Module TM_1RB0LF.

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

(* ===== Right-end part merged from scratch_re_automaton.v ===== *)
(* Base shapes of the right-end automaton search: every excursion of the fresh
   subtree 0101 under ALL visit-type sequences (AB or BA per visit, then 0101 prepended)
   of length at most 6, generated by tools_1RB0LF/rightend/grammar/freshtree.py 6.
   Each lemma: entering the word in state A or B with blank tape to the right, the head
   leaves the word to the left in state F, with the word rewritten. *)

(* 19 steps *)
Lemma fx_0 (l:side):
  l {{A}}> [0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 25 steps *)
Lemma fx_1 (l:side):
  l {{B}}> [0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_2 (l:side):
  l {{B}}> [0;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_3 (l:side):
  l {{A}}> [0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 19 steps *)
Lemma fx_4 (l:side):
  l {{A}}> [0;1;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 47 steps *)
Lemma fx_5 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_6 (l:side):
  l {{B}}> [0;1;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 131 steps *)
Lemma fx_7 (l:side):
  l {{A}}> [0;0;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_8 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 131 steps *)
Lemma fx_9 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 25 steps *)
Lemma fx_10 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_11 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 29 steps *)
Lemma fx_12 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_13 (l:side):
  l {{B}}> [0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_14 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 187 steps *)
Lemma fx_15 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_16 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 29 steps *)
Lemma fx_17 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_18 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_19 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_20 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 187 steps *)
Lemma fx_21 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 35 steps *)
Lemma fx_22 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_23 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 55 steps *)
Lemma fx_24 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_25 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_26 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 33 steps *)
Lemma fx_27 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 39 steps *)
Lemma fx_28 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_29 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_30 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 61 steps *)
Lemma fx_31 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 109 steps *)
Lemma fx_32 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_33 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_34 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 89 steps *)
Lemma fx_35 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_36 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 247 steps *)
Lemma fx_37 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 25 steps *)
Lemma fx_38 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 55 steps *)
Lemma fx_39 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_40 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 67 steps *)
Lemma fx_41 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 45 steps *)
Lemma fx_42 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_43 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_44 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 93 steps *)
Lemma fx_45 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 113 steps *)
Lemma fx_46 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_47 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_48 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_49 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 39 steps *)
Lemma fx_50 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_51 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 29 steps *)
Lemma fx_52 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 61 steps *)
Lemma fx_53 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_54 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 309 steps *)
Lemma fx_55 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 43 steps *)
Lemma fx_56 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_57 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_58 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_59 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 69 steps *)
Lemma fx_60 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_61 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_62 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 43 steps *)
Lemma fx_63 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 39 steps *)
Lemma fx_64 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_65 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_66 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 99 steps *)
Lemma fx_67 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 33 steps *)
Lemma fx_68 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_69 (l:side):
  l {{B}}> [0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_70 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 43 steps *)
Lemma fx_71 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 317 steps *)
Lemma fx_72 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_73 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_74 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 143 steps *)
Lemma fx_75 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_76 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_77 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 57 steps *)
Lemma fx_78 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_79 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_80 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_81 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 75 steps *)
Lemma fx_82 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_83 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_84 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 105 steps *)
Lemma fx_85 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 45 steps *)
Lemma fx_86 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_87 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_88 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 89 steps *)
Lemma fx_89 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 89 steps *)
Lemma fx_90 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_91 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_92 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 65 steps *)
Lemma fx_93 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 213 steps *)
Lemma fx_94 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_95 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_96 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_97 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 39 steps *)
Lemma fx_98 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_99 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_100 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 147 steps *)
Lemma fx_101 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 315 steps *)
Lemma fx_102 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_103 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 109 steps *)
Lemma fx_104 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_105 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_106 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 33 steps *)
Lemma fx_107 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 67 steps *)
Lemma fx_108 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_109 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_110 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_111 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 61 steps *)
Lemma fx_112 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_113 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_114 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_115 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 213 steps *)
Lemma fx_116 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_117 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_118 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 69 steps *)
Lemma fx_119 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 31 steps *)
Lemma fx_120 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 39 steps *)
Lemma fx_121 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 129 steps *)
Lemma fx_122 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 31 steps *)
Lemma fx_123 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 61 steps *)
Lemma fx_124 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_125 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_126 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 23 steps *)
Lemma fx_127 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 71 steps *)
Lemma fx_128 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_129 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_130 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 43 steps *)
Lemma fx_131 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_132 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_133 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_134 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 81 steps *)
Lemma fx_135 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_136 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_137 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_138 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 291 steps *)
Lemma fx_139 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 187 steps *)
Lemma fx_140 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_141 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_142 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 123 steps *)
Lemma fx_143 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 161 steps *)
Lemma fx_144 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_145 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_146 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 103 steps *)
Lemma fx_147 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_148 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_149 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_150 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_151 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 141 steps *)
Lemma fx_152 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_153 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 17 steps *)
Lemma fx_154 (l:side):
  l {{B}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 97 steps *)
Lemma fx_155 (l:side):
  l {{A}}> [0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_156 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 29 steps *)
Lemma fx_157 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 67 steps *)
Lemma fx_158 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_159 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_160 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 29 steps *)
Lemma fx_161 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 67 steps *)
Lemma fx_162 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_163 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_164 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_165 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 77 steps *)
Lemma fx_166 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_167 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_168 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 67 steps *)
Lemma fx_169 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 45 steps *)
Lemma fx_170 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_171 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_172 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 69 steps *)
Lemma fx_173 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 87 steps *)
Lemma fx_174 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_175 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_176 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 87 steps *)
Lemma fx_177 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 55 steps *)
Lemma fx_178 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_179 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_180 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 291 steps *)
Lemma fx_181 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 55 steps *)
Lemma fx_182 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_183 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_184 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 129 steps *)
Lemma fx_185 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 191 steps *)
Lemma fx_186 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_187 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_188 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 109 steps *)
Lemma fx_189 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 167 steps *)
Lemma fx_190 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_191 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_192 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 59 steps *)
Lemma fx_193 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 59 steps *)
Lemma fx_194 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_195 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_196 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 59 steps *)
Lemma fx_197 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 59 steps *)
Lemma fx_198 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_199 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;1;0;1;1;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_200 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 103 steps *)
Lemma fx_201 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 147 steps *)
Lemma fx_202 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_203 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_204 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 79 steps *)
Lemma fx_205 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 99 steps *)
Lemma fx_206 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_207 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_208 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 105 steps *)
Lemma fx_209 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 143 steps *)
Lemma fx_210 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 21 steps *)
Lemma fx_211 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 29 steps *)
Lemma fx_212 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 61 steps *)
Lemma fx_213 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_214 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 291 steps *)
Lemma fx_215 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 137 steps *)
Lemma fx_216 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_217 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_218 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 33 steps *)
Lemma fx_219 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 71 steps *)
Lemma fx_220 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_221 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_222 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 33 steps *)
Lemma fx_223 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_224 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_225 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_226 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 71 steps *)
Lemma fx_227 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;0;1;1;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 43 steps *)
Lemma fx_228 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_229 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_230 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 53 steps *)
Lemma fx_231 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 63 steps *)
Lemma fx_232 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_233 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_234 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 63 steps *)
Lemma fx_235 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* 63 steps *)
Lemma fx_236 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_237 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_238 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 63 steps *)
Lemma fx_239 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 145 steps *)
Lemma fx_240 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_241 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 27 steps *)
Lemma fx_242 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 107 steps *)
Lemma fx_243 (l:side):
  l {{A}}> [0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* 31 steps *)
Lemma fx_244 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 259 steps *)
Lemma fx_245 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* 35 steps *)
Lemma fx_246 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 65 steps *)
Lemma fx_247 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;0;1;1;0;1;1;1;1;1;0;0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;0;1;0;1;1;1;1;1;0;1;1;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 31 steps *)
Lemma fx_248 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 59 steps *)
Lemma fx_249 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 49 steps *)
Lemma fx_250 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* 31 steps *)
Lemma fx_251 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1;1;1;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0;0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

(* ===== Right-end part merged from scratch_re_gateway.v ===== *)
(* Right-end ARRIVAL EXCURSIONS of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.
   Each lemma ar_X_w covers one excursion shape that reaches the gateway
   (the 0 just left of the trailing run 1^t): the head enters the cell p in state X
   coming from the left, the tape from p on is  w 0 1^t 0^inf,  and the head comes
   back to the cell p-1 (the top of the arbitrary side l) in state F (A for the
   tiny-tape shapes of the first visits), never reading l.
   ar_X_w_pre runs from the entry to the first gateway arrival; ar_X_w then applies
   the corresponding gw_Y_xyz lemma of the main file and finishes by es.
   ar_X_w holds for all t >= K (written K+t); ar_X_w_tN are the concrete small runs.
   Shapes were collected (tools_1RB0LF/rightend/arrival, macro_arr + exc.py + gen.py)
   from all 306 gateway arrivals of: the full machine to 1.05e15 steps, the fresh
   0101 subtree (A-first and B-first, 1e7 visits each) and the real L5 subtree of
   group 60000 (A 2e7, B 3e7 visits); every real excursion is an instance (t = its
   trailing run) checked bit for bit. *)

(* entry B, arrival A 010 (K_A), exit A; seen with t in [1]; all arrivals (state w3 / last step) A010/E1 *)
Lemma ar_B_101_pre (l:side) t:
  l {{B}}> [1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_101 (l:side) t:
  l {{B}}> [1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_101_t1 (l:side):
  l {{B}}> [1;0;1;0;1] *> const 0 -->+
  l <{{A}} [1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_101_t2 (l:side):
  l {{B}}> [1;0;1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit A; seen with t in [2]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_101001_pre (l:side) t:
  l {{B}}> [1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_101001 (l:side) t:
  l {{B}}> [1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_101001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_101001_t1 (l:side):
  l {{B}}> [1;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{A}} [1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_101001_t2 (l:side):
  l {{B}}> [1;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 21, 22]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_A_00101101_pre (l:side) t:
  l {{A}}> [0;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_00101101 (l:side) t:
  l {{A}}> [0;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_00101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_00101101_t1 (l:side):
  l {{A}}> [0;0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_00101101_t2 (l:side):
  l {{A}}> [0;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 010 (K_A), exit F; seen with t in [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 22]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_B_0101101_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_0101101 (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_0101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_0101101_t1 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_0101101_t2 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 22]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_A_01101_pre (l:side) t:
  l {{A}}> [0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01101 (l:side) t:
  l {{A}}> [0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01101_t1 (l:side):
  l {{A}}> [0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01101_t2 (l:side):
  l {{A}}> [0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit F; seen with t in [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 18, 19, 20, 23]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_010101001_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010101001 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010101001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010101001_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010101001_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 100 (K_B1), exit F; seen with t in [5, 6, 7, 20, 24]; all arrivals (state w3 / last step) B100/B1 *)
Lemma ar_B_01001011_pre (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01001011 (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01001011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;1;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01001011_t1 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01001011_t2 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit F; seen with t in [4, 5, 19, 20, 23]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_01001001_pre (l:side) t:
  l {{B}}> [0;1;0;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01001001 (l:side) t:
  l {{B}}> [0;1;0;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01001001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[1;0;1;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01001001_t1 (l:side):
  l {{B}}> [0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01001001_t2 (l:side):
  l {{B}}> [0;1;0;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 010 (K_A), exit F; seen with t in [5, 6, 20, 24]; all arrivals (state w3 / last step) A010/E1 *)
Lemma ar_B_010111101_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;0;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010111101 (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;1;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010111101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0;0;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010111101_t1 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010111101_t2 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;1;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 010 (K_B1), exit F; seen with t in [1, 4, 5, 6, 7]; all arrivals (state w3 / last step) B010/B1 *)
Lemma ar_B_01010101_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01010101 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01010101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_010 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01010101_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01010101_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [1, 2, 3, 5, 7, 17]; all arrivals (state w3 / last step) A010/E1 *)
Lemma ar_A_01010101_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01010101 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01010101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01010101_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01010101_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 101 (K_B0), exit F; seen with t in [1, 2, 3, 4, 5, 7, 8, 9, 10, 19]; all arrivals (state w3 / last step) B101/A0 *)
Lemma ar_B_010111011_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010111011 (l:side) t:
  l {{B}}> [0;1;0;1;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010111011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010111011_t1 (l:side):
  l {{B}}> [0;1;0;1;1;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010111011_t2 (l:side):
  l {{B}}> [0;1;0;1;1;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 000 (K_B1), exit F; seen with t in [1, 2, 3, 4, 6, 7, 8, 17, 18]; all arrivals (state w3 / last step) B000/B1 *)
Lemma ar_B_010010111_pre (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010010111 (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010010111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;1;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010010111_t1 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010010111_t2 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 000 (K_B1), exit F; seen with t in [2, 7, 21, 25]; all arrivals (state w3 / last step) B000/B1 *)
Lemma ar_A_01010111_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01010111 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01010111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01010111_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01010111_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 110 (K_A), exit F; seen with t in [2, 3, 10, 13]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_A_011101101_pre (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_011101101 (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_011101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_011101101_t1 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_011101101_t2 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 100 (K_B1), exit F; seen with t in [6]; all arrivals (state w3 / last step) B100/B1 A110/E1 *)
Lemma ar_A_011101011_pre (l:side) t:
  l {{A}}> [0;1;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;0;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_011101011 (l:side) t:
  l {{A}}> [0;1;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_011101011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;0;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_011101011_t1 (l:side):
  l {{A}}> [0;1;1;1;0;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_011101011_t2 (l:side):
  l {{A}}> [0;1;1;1;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 101 (K_B0), exit F; seen with t in [10]; all arrivals (state w3 / last step) B101/A0 *)
Lemma ar_A_010101010_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_010101010 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_010101010_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_010101010_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_010101010_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 100 (K_B1), exit F; seen with t in [6]; all arrivals (state w3 / last step) B100/B1 A110/E1 *)
Lemma ar_A_01101011_pre (l:side) t:
  l {{A}}> [0;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01101011 (l:side) t:
  l {{A}}> [0;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01101011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01101011_t2 (l:side):
  l {{A}}> [0;1;1;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 101 (K_B0), exit F; seen with t in [6]; all arrivals (state w3 / last step) B101/A0 *)
Lemma ar_B_01011011_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01011011 (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01011011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[1;0;1;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01011011_t1 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01011011_t2 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 010 (K_B1), exit F; seen with t in [3, 7]; all arrivals (state w3 / last step) B010/B1 *)
Lemma ar_A_01110111_pre (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01110111 (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01110111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_010 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01110111_t1 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01110111_t2 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 0 (K_B1), exit A; seen with t in [1]; all arrivals (state w3 / last step) B0/B1 *)
Lemma ar_B_1 (l:side) t:
  l {{B}}> [1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof. es. Qed.

Lemma ar_B_1_t1 (l:side):
  l {{B}}> [1;0;1] *> const 0 -->+
  l <{{A}} [1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_1_t2 (l:side):
  l {{B}}> [1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;1] *> const 0.
Proof. execute. Qed.

(* entry E, arrival A 110 (K_A), exit A; seen with t in [1]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_E_1001_pre (l:side) t:
  l {{E}}> [1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_E_1001 (l:side) t:
  l {{E}}> [1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_E_1001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_E_1001_t1 (l:side):
  l {{E}}> [1;0;0;1;0;1] *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_E_1001_t2 (l:side):
  l {{E}}> [1;0;0;1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 010 (K_B1), exit F; seen with t in [1]; all arrivals (state w3 / last step) B010/B1 B010/B1 *)
Lemma ar_B_11110111_pre (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;1;0] *> [1]^^(5+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;1;0] {{B}}> [0] *> [1]^^(t+5) *> const 0.
Proof. es. Qed.

Lemma ar_B_11110111 (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;1;0] *> [1]^^(5+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_11110111_pre l t) | ].
  replace (t+5) with (3+(t+2)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_010 (l <* <[0;0;1;0;1]) (t+2)) | ].
  first [ (replace (t+2+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_11110111_t1 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_11110111_t2 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_11110111_t3 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_11110111_t4 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 101 (K_B0), exit F; seen with t in [1]; all arrivals (state w3 / last step) B101/A0 A110/E1 *)
Lemma ar_B_110101010_pre (l:side) t:
  l {{B}}> [1;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_110101010 (l:side) t:
  l {{B}}> [1;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_110101010_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[0;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_110101010_t1 (l:side):
  l {{B}}> [1;1;0;1;0;1;0;1;0;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_110101010_t2 (l:side):
  l {{B}}> [1;1;0;1;0;1;0;1;0;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit F; seen with t in [1]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_111101101_pre (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_111101101 (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_111101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[0;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_111101101_t1 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_111101101_t2 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [2, 15]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_A_010101101_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_010101101 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_010101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_010101101_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_010101101_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival C 100 (K_C), exit F; seen with t in [4]; all arrivals (state w3 / last step) C100/B0 *)
Lemma ar_B_010101010_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;0] {{C}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010101010 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0] *> [1]^^(t+5) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010101010_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_C_100 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+7) with (t+5) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010101010_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010101010_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 010 (K_A), exit F; seen with t in [9]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_B_110101101_pre (l:side) t:
  l {{B}}> [1;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_110101101 (l:side) t:
  l {{B}}> [1;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_110101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[0;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_110101101_t1 (l:side):
  l {{B}}> [1;1;0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_110101101_t2 (l:side):
  l {{B}}> [1;1;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry E, arrival A 0 (K_A), exit F; seen with t in [1]; all arrivals (state w3 / last step) A0/E1 *)
Lemma ar_E_1 (l:side) t:
  l {{E}}> [1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0] *> [1]^^(t+4) *> const 0.
Proof. es. Qed.

Lemma ar_E_1_t1 (l:side):
  l {{E}}> [1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_E_1_t2 (l:side):
  l {{E}}> [1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 10 (K_A), exit F; seen with t in [2]; all arrivals (state w3 / last step) A10/E1 *)
Lemma ar_B_01 (l:side) t:
  l {{B}}> [0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof. es. Qed.

Lemma ar_B_01_t1 (l:side):
  l {{B}}> [0;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01_t2 (l:side):
  l {{B}}> [0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 100 (K_B1), exit F; seen with t in [10, 21]; all arrivals (state w3 / last step) B100/B1 *)
Lemma ar_B_010101011_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010101011 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010101011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010101011_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010101011_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 000 (K_B1), exit F; seen with t in [9]; all arrivals (state w3 / last step) B000/B1 A110/E1 *)
Lemma ar_B_01011111_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;0;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01011111 (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01011111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;1;0;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01011111_t1 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01011111_t2 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 000 (K_B1), exit F; seen with t in [9]; all arrivals (state w3 / last step) B000/B1 A110/E1 *)
Lemma ar_A_011111_pre (l:side) t:
  l {{A}}> [0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_011111 (l:side) t:
  l {{A}}> [0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_011111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_011111_t1 (l:side):
  l {{A}}> [0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_011111_t2 (l:side):
  l {{A}}> [0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.


(* ===== Good invariant for the fresh-B orbit (merged from scratch_good_def.v, 2026-11-28) =====
   VisT/tailty/okg/tailc, visitR, P0 levels, levG, tail grammars T..T4, Stk..Stk4,
   Good..Good4, visit_gen, root_visit, frontier/birth/first-pass general forms,
   digestion stage loops, T_step..T4_step, Main..Main4, X79 and start3/start4.
   Python mirror: tools_1RB0LF/good/coqdef/coqstep.py. *)


(* Candidate invariant Good for the fresh-B orbit (scratch).
   Part 1: a compositional visit lemma for normal level lists followed by an
   arbitrary tail.  visit_spec of the main file needs ok L, i.e. the visit
   stops inside the list.  visit_gen also covers the case where every level
   passes (LO1 / LO1x): then the tail receives one visit of the type given
   by the alternation, and that visit is a hypothesis. *)

Definition VisT (ta:bool) (X Y:side) : Prop := if ta then visA X Y else visB X Y.

(* type of the visit handed to the tail, or None if the visit stops in L *)
Fixpoint tailty (ta:bool) (L:list lev) : option bool :=
  match L with
  | [] => Some ta
  | LO1 _ _ _ :: L' | LO1x _ _ :: L' => tailty (negb ta) L'
  | _ => None
  end.

(* local well-formedness: the stopping level must be able to do its update *)
Fixpoint okg (L:list lev) : Prop :=
  match L with
  | [] => True
  | LO2 m _ _ :: _ => 1 <= m
  | LOD m _ :: _ => 2 <= m
  | LO1 _ _ _ :: L' | LO1x _ _ :: L' => okg L'
  | _ => True
  end.

Definition tailc (ta:bool) (L:list lev) (R R':side) : Prop :=
  match tailty ta L with
  | None => R' = R
  | Some t => VisT t R R'
  end.


Ltac stopcase IH Hok Ht :=
  unfold tailc in Ht; cbn [tailty] in Ht; subst;
  match goal with |- VisT ?ta (enc _ (?x :: ?L) ?R) _ =>
    let Hok' := fresh "Hok'" in
    assert (Hok': ok (x :: L)) by (cbn in Hok |- *; first [exact I | exact Hok]);
    let H1 := fresh in let H2 := fresh in let H3 := fresh in let H4 := fresh in
    destruct (visit_spec _ Hok' R) as [[H1 H2] [H3 H4]];
    destruct ta; cbn [VisT]; [ exists (mid true (x :: L) R) | exists (mid false (x :: L) R) ];
    split; assumption
  end.

Theorem visit_gen L: forall ta R R',
  okg L -> tailc ta L R R' -> VisT ta (enc ta L R) (enc ta (visit L) R').
Proof.
  induction L as [|x L IH]; intros ta R R' Hok Ht.
  - exact Ht.
  - destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s].
    + stopcase IH Hok Ht.
    + (* LO1 *)
      unfold tailc in Ht. cbn [tailty] in Ht. cbn [okg] in Hok.
      assert (IH' := IH (negb ta) R R' Hok Ht).
      destruct ta; cbn [negb VisT] in IH'; destruct IH' as [M [H1 H2]].
      * exists (door1 *> encD false true (LO1 m q s :: L) R). split.
        { intros l. exact (local_exc l _ false). }
        intros l. destruct q as [|q]; unfold enc;
          cbn [encD visit isE DEL body lastrun negb].
        { replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_A.
          exact (excP1_A l _ _ _ m 0 s H1 H2). }
        { replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_A.
          exact (excP1_A l _ _ _ m (S q) s H1 H2). }
      * exists (door3 *> encD true false (visit (LO1 m q s :: L)) R'). split.
        2: { intros l. unfold enc. destruct q; cbn [encD visit isE]; exact (local_exc l _ true). }
        intros l. destruct q as [|q]; unfold enc;
          cbn [encD visit isE DEL body lastrun negb].
        { replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_B.
          exact (excP1_B l _ _ _ m 0 s H1 H2). }
        { replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_B.
          exact (excP1_B l _ _ _ m (S q) s H1 H2). }
    + stopcase IH Hok Ht.
    + stopcase IH Hok Ht.
    + stopcase IH Hok Ht.
    + (* LO1x *)
      unfold tailc in Ht. cbn [tailty] in Ht. cbn [okg] in Hok.
      assert (IH' := IH (negb ta) R R' Hok Ht).
      destruct ta; cbn [negb VisT] in IH'; destruct IH' as [M [H1 H2]].
      * exists (door1 *> encD false true (LO1x m s :: L) R). split.
        { intros l. exact (local_exc l _ false). }
        intros l. unfold enc; cbn [encD visit isE DEL body lastrun negb].
        replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_A.
        exact (excX_A l _ _ _ m s H1 H2).
      * exists (door3 *> encD true false (visit (LO1x m s :: L)) R'). split.
        2: { intros l. unfold enc. cbn [encD visit isE]; exact (local_exc l _ true). }
        intros l. unfold enc; cbn [encD visit isE DEL body lastrun negb].
        replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_B.
        exact (excX_B l _ _ _ m s H1 H2).
    + stopcase IH Hok Ht.
    + stopcase IH Hok Ht.
Qed.

(* ---------------------------------------------------------------- *)
(* Part 2: the root of the fresh-B orbit.
   The orbit word X (the subtree right of the left edge, after the head
   [0] [1]^2 written as RD0 below) is visited by a B excursion entering at
   RD0 = 0 1 0 1 0 and an A excursion, which leaves [0] *> Y; the next word
   is then RD0 *> Y again (prepend 0101).  RD0 is door3 shortened by one
   pair, so the roles of A and B swap with respect to VA of the main file:
   level 1 is an A-type level whose local excursion enters in B and whose
   update excursion enters in A.  Checked against the simulator
   (tools_1RB0LF/good/coqdef/vis2.py reproduces orb_sb_20.txt). *)

Definition RD0 : list Sym := [0;1;0;1;0].

Definition visitR (X Y:side) : Prop :=
  exists M:side,
    (forall l, l {{B}}> RD0 *> X -->+ l <{{F}} M) /\
    (forall l, l {{A}}> M -->+ l <{{F}} [0] *> Y).

Lemma rloc (l R:side) e:
  l {{B}}> RD0 *> DEL true e *> R -->+ l <{{F}} [0] *> DEL false e *> R.
Proof. unfold RD0; destruct e; cbn [DEL]; es. Qed.

Lemma rE (l R:side):
  l {{A}}> [0] *> DEL false true *> [1;0] *> R -->+ l <{{F}} [0] *> DEL true false *> R.
Proof. cbn [DEL]; es. Qed.

Lemma rP2_o (l R:side) m q:
  l {{A}}> [0] *> DEL false false *> W2^^(2+m) *> MID *> [1;0] *> W2^^q *> R -->+
  l <{{F}} [0] *> DEL true true *> [1;0] *> W2^^(m+1) *> MID *> [1;0] *> W2^^(q+3) *> R.
Proof. cbn [DEL]; es. Qed.

Lemma rD (l R:side) m:
  l {{A}}> [0] *> DEL false false *> [1;0] *> W2^^(1+m) *> DEG *> R -->+
  l <{{F}} [0] *> DEL true true *> [1;0] *> W2^^(1+m) *> MID *> [1;0;1;0;1;0] *> MID *> R.
Proof. cbn [DEL]; es. Qed.

Lemma rP1 (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{A}}> [0] *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0] *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HB HA.
  assert (HB': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HB).
  assert (HA': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HA).
  cbn [DEL]. es. follow HB'. es. follow HA'. es.
Qed.

Lemma rX (l R1 R2 R3:side) m s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{A}}> [0] *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0] *> DEL true true *> W2^^(m+2) *> DEG *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HB HA.
  assert (HB': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HB).
  assert (HA': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HA).
  cbn [DEL]. es. follow HB'. es. follow HA'. es.
Qed.

(* the root visit: level list (first level type A) plus arbitrary tail *)
Theorem root_visit x L R R':
  okg (x :: L) -> tailc true (x :: L) R R' ->
  visitR (enc true (x :: L) R) (enc true (visit (x :: L)) R').
Proof.
  intros Hok Ht.
  exists ([0] *> encD false true (x :: L) R). split.
  { intros l. unfold enc. cbn [encD]. exact (rloc l _ (isE x)). }
  intros l.
  destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s];
    unfold tailc in Ht; cbn [tailty] in Ht; cbn [okg] in Hok;
    unfold enc; cbn [encD visit isE body lastrun negb].
  - subst R'. exact (rE l _).
  - destruct (visit_gen L false R R' Hok Ht) as [M [H1 H2]].
    destruct q as [|q]; cbn [encD visit isE body lastrun negb].
    + replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_A.
      exact (rP1 l _ _ _ m 0 s H1 H2).
    + replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_A.
      exact (rP1 l _ _ _ m (S q) s H1 H2).
  - subst R'. exact (rE l _).
  - subst R'. destruct m as [|m]; [ lia | ].
    replace (2 + (S m - 1)) with (S m + 1) by lia.
    exact (rP2_o l _ (S m) q).
  - subst R'. exact (rE l _).
  - destruct (visit_gen L false R R' Hok Ht) as [M [H1 H2]].
    cbn [encD visit isE body lastrun negb].
    replace (1 + (m + 1)) with (m + 2) by lia. rewrite resplit_A.
    exact (rX l _ _ _ m s H1 H2).
  - subst R'. exact (rE l _).
  - subst R'. destruct m as [|[|m]]; [ lia | lia | ].
    replace (S (S m) - 2) with m by lia.
    exact (rD l _ (S m)).
Qed.

(* ---------------------------------------------------------------- *)
(* Part 3: P0 levels of either type in the tail.
   o = parity of the last run (true: odd, [1;0] *> W2^^s); the child behind
   a P0 level is visited A-first iff o (excP0_*_o) and B-first otherwise.
   O form: [1]^(2m+1) [0] [1]^(2(3+q)) [0] <last run>,
   E form: [1]^(2(2+m)) [0] [1]^(2(2+q)) [0] <last run>. *)

Definition lr0 (o:bool) (s:nat) (X:side) : side :=
  if o then [1;0] *> W2^^s *> [1] *> door3 *> X else W2^^s *> [1] *> door3 *> X.

Definition P0O (ta o:bool) m q s (X:side) : side :=
  DEL ta false *> [1;0] *> W2^^m *> [0] *> W2^^(3+q) *> [0] *> lr0 o s X.
Definition P0E (ta o:bool) m q s (X:side) : side :=
  DEL ta true *> W2^^(2+m) *> [0] *> W2^^(2+q) *> [0] *> lr0 o s X.

Lemma P0O_visit ta o m q s X Y:
  VisT o X Y -> VisT ta (P0O ta o m q s X) (P0E ta o m q (s+1) Y).
Proof.
  intros HX.
  destruct ta, o; cbn [VisT] in HX |- *; destruct HX as [M [H1 H2]].
  - (* A-type, odd *)
    eexists. split.
    + intros l. unfold P0O. cbn [DEL]. unfold door3. exact (excE_B2 l _).
    + intros l. unfold P0E, lr0. cbn [DEL]. rewrite resplit_A.
      replace (2+m) with (m+2) by lia.
      exact (excP0_A_o l _ _ _ m q s H1 H2).
  - eexists. split.
    + intros l. unfold P0O. cbn [DEL]. unfold door3. exact (excE_B2 l _).
    + intros l. unfold P0E, lr0. cbn [DEL]. rewrite resplit_B.
      replace (2+m) with (m+2) by lia.
      exact (excP0_A_e l _ _ _ m q s H1 H2).
  - eexists. split.
    + intros l. unfold P0O, lr0. cbn [DEL]. unfold door3.
      exact (excP0_B_o l _ _ _ m q s H1 H2).
    + intros l. unfold P0E, lr0. cbn [DEL]. rewrite resplit_A.
      replace (2+m) with (m+2) by lia.
      unfold door1. exact (excE_A1 l _).
  - eexists. split.
    + intros l. unfold P0O, lr0. cbn [DEL]. unfold door3.
      exact (excP0_B_e l _ _ _ m q s H1 H2).
    + intros l. unfold P0E, lr0. cbn [DEL]. rewrite resplit_B.
      replace (2+m) with (m+2) by lia.
      unfold door1. exact (excE_A1 l _).
Qed.

Lemma P0E_visit ta o m q s X:
  VisT ta (P0E ta o m (1+q) s X) (P0O ta o (1+m) q s X).
Proof.
  destruct ta; cbn [VisT].
  - eexists. split.
    + intros l. unfold P0E. cbn [DEL]. unfold door3. exact (excE_A1 l _).
    + intros l. unfold P0O. cbn [DEL]. unfold door1.
      replace (2+(1+q)) with (3+q) by lia.
      exact (excE_A2 l _).
  - eexists. split.
    + intros l. unfold P0E. cbn [DEL]. unfold door3. exact (excE_B1 l _).
    + intros l. unfold P0O. cbn [DEL]. unfold door1.
      replace (2+(1+q)) with (3+q) by lia.
      exact (excE_B2 l _).
Qed.

(* ---------------------------------------------------------------- *)
(* Part 4: the tail grammar T (candidate fragment of Good) and its step.
   T ta X: X (written from its door on) is visited with first-excursion
   type ta.  Constructors: one normal level (lev) followed by a tail of the
   other type; a P0 level of type ta (O or E form) followed by a tail of type
   o (last-run parity); the frontier W_i (i <= 13) with any trailing run;
   the birth form FX13 (new E,P0 level + W0); YOf (new level, first pass). *)

Inductive T : bool -> side -> Prop :=
| T_lev ta x R : T (negb ta) R -> T ta (enc ta [x] R)
| T_P0O ta o m q s X : T o X -> T ta (P0O ta o m q s X)
| T_P0E ta o m q s X : T o X -> T ta (P0E ta o m q s X)
| T_W i t : i <= 13 -> T false (FWl i *> [1]^^t *> const 0)
| T_X u : T false (FX13 *> [1]^^u *> const 0)
| T_Y k b : T false (YOf k b).

(* boundary levels: II->I of a phase-II level (LO2 with p = 2), LOD with m < 2 *)
Definition bnd (x:lev) : Prop :=
  match x with LO2 0 _ _ => True | LOD m _ => m < 2 | _ => False end.
Definition passes (x:lev) : bool :=
  match x with LO1 _ _ _ | LO1x _ _ => true | _ => false end.

(* the cases not covered (remaining cases of Main) *)
Inductive Stk : bool -> side -> Prop :=
| S_bnd ta x R : bnd x -> Stk ta (enc ta [x] R)
| S_pass ta x R : passes x = true -> Stk (negb ta) R -> Stk ta (enc ta [x] R)
| S_P0O ta o m q s X : Stk o X -> Stk ta (P0O ta o m q s X)
| S_P0E ta o m s X : Stk ta (P0E ta o m 0 s X)
| S_W i t : t < 4 -> Stk false (FWl i *> [1]^^t *> const 0)
| S_X u : u < 6 -> Stk false (FX13 *> [1]^^u *> const 0).

Lemma visit1 x: exists y, visit [x] = [y].
Proof. destruct x as [a q s|m [|q] s|m q r|m q r|a s|m s|a s|m s]; eexists; reflexivity. Qed.

Lemma tailty1 ta x: tailty ta [x] = if passes x then Some (negb ta) else None.
Proof. destruct x; reflexivity. Qed.

Lemma bnd_dec x: bnd x \/ okg [x].
Proof.
  destruct x as [a q s|m q s|m q r|[|m] q r|a s|m s|a s|[|[|m]] s]; cbn;
    first [ left; lia | right; lia | left; exact I | right; exact I | idtac ].
Qed.

Lemma visB_visitB X Y: visitB X Y -> visB X Y.
Proof. intros H. exact H. Qed.

Theorem T_step ta X: T ta X -> (exists Y, VisT ta X Y /\ T ta Y) \/ Stk ta X.
Proof.
  induction 1 as [ta x R HR IH|ta o m q s X HX IH|ta o m q s X HX IH|i t Hi|u|k b].
  - destruct (bnd_dec x) as [Hb|Hok]; [ right; apply S_bnd; exact Hb | ].
    destruct (visit1 x) as [y Hy].
    destruct (passes x) eqn:Hp.
    + destruct IH as [[R' [HV HT]]|HS]; [ | right; apply S_pass; assumption ].
      left. exists (enc ta [y] R'). split.
      * rewrite <- Hy. apply visit_gen; [ exact Hok | ].
        unfold tailc. rewrite tailty1, Hp. exact HV.
      * apply T_lev. exact HT.
    + left. exists (enc ta [y] R). split.
      * rewrite <- Hy. apply visit_gen; [ exact Hok | ].
        unfold tailc. rewrite tailty1, Hp. reflexivity.
      * apply T_lev. exact HR.
  - destruct IH as [[Y [HV HT]]|HS]; [ | right; apply S_P0O; exact HS ].
    left. exists (P0E ta o m q (s+1) Y). split.
    + apply P0O_visit. exact HV.
    + apply T_P0E. exact HT.
  - destruct q as [|q]; [ right; apply S_P0E | ].
    left. exists (P0O ta o (1+m) q s X). split.
    + exact (P0E_visit ta o m q s X).
    + apply T_P0O. exact HX.
  - destruct (Nat.lt_ge_cases t 4) as [Ht|Ht]; [ right; apply S_W; exact Ht | ].
    replace t with (4 + (t-4)) by lia.
    destruct (front_visit i (t-4) Hi) as [M [H1 H2]].
    left. exists (FWl (S i) *> [1]^^(t-4 + tl i) *> const 0). split.
    + cbn [VisT]. exists M. split; assumption.
    + destruct (Nat.le_gt_cases (S i) 13) as [Hs|Hs].
      * apply T_W. exact Hs.
      * replace (S i) with 14 by lia. apply T_X.
  - destruct (Nat.lt_ge_cases u 6) as [Hu|Hu]; [ right; apply S_X; exact Hu | ].
    replace u with (4 + (2 + (u-6))) by lia.
    left. exists (YOf 8 (u-6)). split.
    + exact (vis_birthE (u-6)).
    + apply T_Y.
  - left. exists (ZE 1 k 0 1 b). split.
    + exact (vis_first k b).
    + change (ZE 1 k 0 1 b) with (P0E false false 1 k 0 (FWl 1 *> [1]^^(4+(b + ofs 1)) *> const 0)).
      apply T_P0E. apply T_W. lia.
Qed.

(* ---------------------------------------------------------------- *)
(* Part 5: Good for the fresh-B orbit word (candidate fragment) and Main. *)

Definition Good (X:side) : Prop := exists x R, X = enc true [x] R /\ T false R.

Definition StkR (X:side) : Prop :=
  exists x R, X = enc true [x] R /\ (bnd x \/ (passes x = true /\ Stk false R)).

Theorem Main X: Good X -> (exists Y, visitR X Y /\ Good Y) \/ StkR X.
Proof.
  intros [x [R [-> HT]]].
  destruct (bnd_dec x) as [Hb|Hok]; [ right; exists x, R; split; [reflexivity | left; exact Hb] | ].
  destruct (visit1 x) as [y Hy].
  destruct (passes x) eqn:Hp.
  - destruct (T_step false R HT) as [[R' [HV HT']]|HS].
    + left. exists (enc true [y] R'). split.
      * rewrite <- Hy. apply root_visit; [ exact Hok | ].
        unfold tailc. rewrite tailty1, Hp. exact HV.
      * exists y, R'. split; [ reflexivity | exact HT' ].
    + right. exists x, R. split; [ reflexivity | right; split; assumption ].
  - left. exists (enc true [y] R). split.
    + rewrite <- Hy. apply root_visit; [ exact Hok | ].
      unfold tailc. rewrite tailty1, Hp. reflexivity.
    + exists y, R. split; [ reflexivity | exact HT ].
Qed.

(* ---------------------------------------------------------------- *)
(* Part 6: levels whose last-run parity does not match their type.
   A type-A level with an even last run (or type B with an odd one) has a
   child of its own type (real orbit, e.g. fresh-B visit 70: AO P1 with last
   run [1]^36 followed by an A-type level). *)

Lemma excP1_Ae (l R1 R2 R3:side) m q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  es. follow HA'. es. follow HB'. es.
Qed.

Lemma excP1_Bo (l R1 R2 R3:side) m q s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HB HA.
  assert (HB': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HB).
  assert (HA': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HA).
  es. follow HB'. es. follow HA'. es.
Qed.

Lemma excX_Ae (l R1 R2 R3:side) m s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;0;1;0;0] *> W2^^(m+2) *> DEG *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  es. follow HA'. es. follow HB'. es.
Qed.

Lemma excX_Bo (l R1 R2 R3:side) m s:
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1;1;1;0] *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> [1;0] *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0] *> W2^^(m+2) *> DEG *> [1;0] *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HB HA.
  assert (HB': forall l, l {{B}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HB).
  assert (HA': forall l, l {{A}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HA).
  es. follow HB'. es. follow HA'. es.
Qed.

Lemma rP1e (l R1 R2 R3:side) m q s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{A}}> [0] *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0] *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> W2^^q *> MID2 *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  cbn [DEL]. es. follow HA'. es. follow HB'. es.
Qed.

Lemma rXe (l R1 R2 R3:side) m s:
  (forall l, l {{A}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{B}}> R2 -->+ l <{{F}} R3) ->
  l {{A}}> [0] *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> MID2 *> W2^^s *> [1] *> R1 -->+
  l <{{F}} [0] *> DEL true true *> W2^^(m+2) *> DEG *> W2^^(s+2) *> [1] *> R3.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{A}}> R1 -->* l <{{F}} R2) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> R2 -->* l <{{F}} R3) by (intros; apply progress_evstep, HB).
  cbn [DEL]. es. follow HA'. es. follow HB'. es.
Qed.

(* one level of type ta whose last run has the parity of type tb;
   its child has type negb tb.  levG ta ta x R = enc ta [x] R. *)
Definition levG (ta tb:bool) (x:lev) (R:side) : side :=
  DEL ta (isE x) *> body x tb (door3 *> R).

Definition vis1 (x:lev) : lev :=
  match visit [x] with [y] => y | _ => x end.

Definition childc (tb:bool) (x:lev) (R R':side) : Prop :=
  if passes x then VisT (negb tb) R R' else R' = R.

Ltac up1 m :=
  first [ progress replace (1 + (m + 1)) with (m + 2) by lia
        | progress replace (2 + (S m - 1)) with (S m + 1) by lia
        | idtac ].

Definition Mv (ta tb:bool) (x:lev) (R R':side) : side :=
  if ta then door1 *> DEL false (isE x) *> body x tb (door3 *> R)
  else door3 *> DEL true (isE (vis1 x)) *> body (vis1 x) tb (door3 *> R').

Ltac exM R R' :=
  match goal with
  | |- visA (levG true ?tb ?x _) _ => exists (Mv true tb x R R')
  | |- visB (levG false ?tb ?x _) _ => exists (Mv false tb x R R')
  end.

Theorem visit1G ta tb x R R':
  okg [x] -> childc tb x R R' -> VisT ta (levG ta tb x R) (levG ta tb (vis1 x) R').
Proof.
  intros Hok Hc. unfold childc in Hc.
  destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s];
    cbn [passes] in Hc; cbn [okg] in Hok.
  (* E levels: local + excE *)
  1,3,5,7: subst R'; destruct ta; cbn [VisT]; exM R R; split; intros l;
    unfold levG, Mv; cbn [vis1 visit isE body];
    first [ exact (local_exc l _ true) | exact (local_exc l _ false)
          | exact (excE_A2 l _) | exact (excE_B1 l _) ].
  - (* LO1 *)
    destruct ta, tb; cbn [negb VisT] in Hc |- *; destruct Hc as [M [H1 H2]];
      exM R R'; split; intros l; unfold levG, Mv;
      destruct q as [|q]; cbn [vis1 visit isE body lastrun];
      first [ exact (local_exc l _ true) | exact (local_exc l _ false) | up1 m ].
    all: first [ rewrite resplit_A | rewrite resplit_B ].
    all: first [ exact (excP1_A l _ _ _ m _ s H1 H2) | exact (excP1_Ae l _ _ _ m _ s H1 H2)
               | exact (excP1_B l _ _ _ m _ s H1 H2) | exact (excP1_Bo l _ _ _ m _ s H1 H2) ].
  - (* LO2 *)
    subst R'. destruct m as [|m]; [ lia | ].
    destruct ta; cbn [VisT]; exM R R; split; intros l;
      unfold levG, Mv; cbn [vis1 visit isE body];
      first [ exact (local_exc l _ true) | exact (local_exc l _ false) | up1 m ].
    + exact (excP2_A_o l _ (S m) q).
    + exact (excP2_B_o l _ (S m) q).
  - (* LO1x *)
    destruct ta, tb; cbn [negb VisT] in Hc |- *; destruct Hc as [M [H1 H2]];
      exM R R'; split; intros l; unfold levG, Mv;
      cbn [vis1 visit isE body lastrun];
      first [ exact (local_exc l _ true) | exact (local_exc l _ false) | up1 m ].
    all: first [ rewrite resplit_A | rewrite resplit_B ].
    all: first [ exact (excX_A l _ _ _ m s H1 H2) | exact (excX_Ae l _ _ _ m s H1 H2)
               | exact (excX_B l _ _ _ m s H1 H2) | exact (excX_Bo l _ _ _ m s H1 H2) ].
  - (* LOD *)
    subst R'. destruct m as [|[|m]]; [ lia | lia | ].
    destruct ta; cbn [VisT]; exM R R; split; intros l;
      unfold levG, Mv; cbn [vis1 visit isE body];
      first [ exact (local_exc l _ true) | exact (local_exc l _ false)
            | replace (S (S m) - 2) with m by lia ].
    + exact (excD_A l _ (S m)).
    + exact (excD_B l _ (S m)).
Qed.

Theorem rootG tb x R R':
  okg [x] -> childc tb x R R' -> visitR (levG true tb x R) (levG true tb (vis1 x) R').
Proof.
  intros Hok Hc. unfold childc in Hc.
  exists ([0] *> DEL false (isE x) *> body x tb (door3 *> R)). split.
  { intros l. unfold levG. exact (rloc l _ (isE x)). }
  intros l. unfold levG.
  destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s];
    cbn [passes] in Hc; cbn [okg] in Hok.
  1,3,5,7: subst R'; cbn [vis1 visit isE body]; exact (rE l _).
  - destruct tb; cbn [negb VisT] in Hc; destruct Hc as [M [H1 H2]];
      destruct q as [|q]; cbn [vis1 visit isE body lastrun]; up1 m.
    all: first [ rewrite resplit_A | rewrite resplit_B ].
    all: first [ exact (rP1 l _ _ _ m _ s H1 H2) | exact (rP1e l _ _ _ m _ s H1 H2) ].
  - subst R'. destruct m as [|m]; [ lia | ].
    cbn [vis1 visit isE body]. up1 m. exact (rP2_o l _ (S m) q).
  - destruct tb; cbn [negb VisT] in Hc; destruct Hc as [M [H1 H2]];
      cbn [vis1 visit isE body lastrun]; up1 m.
    all: first [ rewrite resplit_A | rewrite resplit_B ].
    all: first [ exact (rX l _ _ _ m s H1 H2) | exact (rXe l _ _ _ m s H1 H2) ].
  - subst R'. destruct m as [|[|m]]; [ lia | lia | ].
    cbn [vis1 visit isE body]. replace (S (S m) - 2) with m by lia.
    exact (rD l _ (S m)).
Qed.

(* ---------------------------------------------------------------- *)
(* Part 7: Good2 = Good with free last-run parities (supersedes Part 4/5). *)

Inductive T2 : bool -> side -> Prop :=
| T2_lev ta tb x R : T2 (negb tb) R -> T2 ta (levG ta tb x R)
| T2_P0O ta o m q s X : T2 o X -> T2 ta (P0O ta o m q s X)
| T2_P0E ta o m q s X : T2 o X -> T2 ta (P0E ta o m q s X)
| T2_W i t : i <= 13 -> T2 false (FWl i *> [1]^^t *> const 0)
| T2_X u : T2 false (FX13 *> [1]^^u *> const 0)
| T2_Y k b : T2 false (YOf k b).

Inductive Stk2 : bool -> side -> Prop :=
| S2_bnd ta tb x R : bnd x -> Stk2 ta (levG ta tb x R)
| S2_pass ta tb x R : passes x = true -> Stk2 (negb tb) R -> Stk2 ta (levG ta tb x R)
| S2_P0O ta o m q s X : Stk2 o X -> Stk2 ta (P0O ta o m q s X)
| S2_P0E ta o m s X : Stk2 ta (P0E ta o m 0 s X)
| S2_W i t : t < 4 -> Stk2 false (FWl i *> [1]^^t *> const 0)
| S2_X u : u < 6 -> Stk2 false (FX13 *> [1]^^u *> const 0).

Theorem T2_step ta X: T2 ta X -> (exists Y, VisT ta X Y /\ T2 ta Y) \/ Stk2 ta X.
Proof.
  induction 1 as [ta tb x R HR IH|ta o m q s X HX IH|ta o m q s X HX IH|i t Hi|u|k b].
  - destruct (bnd_dec x) as [Hb|Hok]; [ right; apply S2_bnd; exact Hb | ].
    destruct (passes x) eqn:Hp.
    + destruct IH as [[R' [HV HT]]|HS]; [ | right; apply S2_pass; assumption ].
      left. exists (levG ta tb (vis1 x) R'). split.
      * apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
      * apply T2_lev. exact HT.
    + left. exists (levG ta tb (vis1 x) R). split.
      * apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
      * apply T2_lev. exact HR.
  - destruct IH as [[Y [HV HT]]|HS]; [ | right; apply S2_P0O; exact HS ].
    left. exists (P0E ta o m q (s+1) Y). split.
    + apply P0O_visit. exact HV.
    + apply T2_P0E. exact HT.
  - destruct q as [|q]; [ right; apply S2_P0E | ].
    left. exists (P0O ta o (1+m) q s X). split.
    + exact (P0E_visit ta o m q s X).
    + apply T2_P0O. exact HX.
  - destruct (Nat.lt_ge_cases t 4) as [Ht|Ht]; [ right; apply S2_W; exact Ht | ].
    replace t with (4 + (t-4)) by lia.
    destruct (front_visit i (t-4) Hi) as [M [H1 H2]].
    left. exists (FWl (S i) *> [1]^^(t-4 + tl i) *> const 0). split.
    + cbn [VisT]. exists M. split; assumption.
    + destruct (Nat.le_gt_cases (S i) 13) as [Hs|Hs].
      * apply T2_W. exact Hs.
      * replace (S i) with 14 by lia. apply T2_X.
  - destruct (Nat.lt_ge_cases u 6) as [Hu|Hu]; [ right; apply S2_X; exact Hu | ].
    replace u with (4 + (2 + (u-6))) by lia.
    left. exists (YOf 8 (u-6)). split.
    + exact (vis_birthE (u-6)).
    + apply T2_Y.
  - left. exists (ZE 1 k 0 1 b). split.
    + exact (vis_first k b).
    + change (ZE 1 k 0 1 b) with (P0E false false 1 k 0 (FWl 1 *> [1]^^(4+(b + ofs 1)) *> const 0)).
      apply T2_P0E. apply T2_W. lia.
Qed.

Definition Good2 (X:side) : Prop := exists tb x R, X = levG true tb x R /\ T2 (negb tb) R.

Definition StkR2 (X:side) : Prop :=
  exists tb x R, X = levG true tb x R /\ (bnd x \/ (passes x = true /\ Stk2 (negb tb) R)).

Theorem Main2 X: Good2 X -> (exists Y, visitR X Y /\ Good2 Y) \/ StkR2 X.
Proof.
  intros [tb [x [R [-> HT]]]].
  destruct (bnd_dec x) as [Hb|Hok];
    [ right; exists tb, x, R; split; [reflexivity | left; exact Hb] | ].
  destruct (passes x) eqn:Hp.
  - destruct (T2_step (negb tb) R HT) as [[R' [HV HT']]|HS].
    + left. exists (levG true tb (vis1 x) R'). split.
      * apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
      * exists tb, (vis1 x), R'. split; [ reflexivity | exact HT' ].
    + right. exists tb, x, R. split; [ reflexivity | right; split; assumption ].
  - left. exists (levG true tb (vis1 x) R). split.
    + apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
    + exists tb, (vis1 x), R. split; [ reflexivity | exact HT ].
Qed.

(* ---------------------------------------------------------------- *)
(* Part 8: frontier and birth visits with short trailing runs.
   front_visit needs a trailing run [1]^(4+t); the real orbit has shorter
   ones (e.g. W1 with [1]^1 at fresh-B visit 82).  Minimal run lengths
   wmin i found by simulation (tools_1RB0LF/good/coqdef); below them the
   frontier leaves the W family. *)
Lemma fwg0_B (l:side) t:
  l {{B}}> door3 *> FW0 *> [1]^^(2+t) *> const 0 -->+
  l <{{F}} FM0 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg0_A (l:side) t:
  l {{A}}> FM0 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW1 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg1_B (l:side) t:
  l {{B}}> door3 *> FW1 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM1 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg1_A (l:side) t:
  l {{A}}> FM1 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW2 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg2_B (l:side) t:
  l {{B}}> door3 *> FW2 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM2 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg2_A (l:side) t:
  l {{A}}> FM2 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW3 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg3_B (l:side) t:
  l {{B}}> door3 *> FW3 *> [1]^^(0+t) *> const 0 -->+
  l <{{F}} FM3 *> [1]^^(t+2) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg3_A (l:side) t:
  l {{A}}> FM3 *> [1]^^(t+2) *> const 0 -->+
  l <{{F}} door1 *> FW4 *> [1]^^(t+2) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg4_B (l:side) t:
  l {{B}}> door3 *> FW4 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM4 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg4_A (l:side) t:
  l {{A}}> FM4 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW5 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg5_B (l:side) t:
  l {{B}}> door3 *> FW5 *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} FM5 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg5_A (l:side) t:
  l {{A}}> FM5 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW6 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg6_B (l:side) t:
  l {{B}}> door3 *> FW6 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM6 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg6_A (l:side) t:
  l {{A}}> FM6 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW7 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg7_B (l:side) t:
  l {{B}}> door3 *> FW7 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM7 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg7_A (l:side) t:
  l {{A}}> FM7 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW8 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg8_B (l:side) t:
  l {{B}}> door3 *> FW8 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM8 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg8_A (l:side) t:
  l {{A}}> FM8 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW9 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg9_B (l:side) t:
  l {{B}}> door3 *> FW9 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM9 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg9_A (l:side) t:
  l {{A}}> FM9 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW10 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg10_B (l:side) t:
  l {{B}}> door3 *> FW10 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM10 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg10_A (l:side) t:
  l {{A}}> FM10 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW11 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg11_B (l:side) t:
  l {{B}}> door3 *> FW11 *> [1]^^(0+t) *> const 0 -->+
  l <{{F}} FM11 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg11_A (l:side) t:
  l {{A}}> FM11 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW12 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg12_B (l:side) t:
  l {{B}}> door3 *> FW12 *> [1]^^(1+t) *> const 0 -->+
  l <{{F}} FM12 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg12_A (l:side) t:
  l {{A}}> FM12 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FW13 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.
Lemma fwg13_B (l:side) t:
  l {{B}}> door3 *> FW13 *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} FM13 *> [1]^^(t+1) *> const 0.
Proof. unfold door3. es. Qed.
Lemma fwg13_A (l:side) t:
  l {{A}}> FM13 *> [1]^^(t+1) *> const 0 -->+
  l <{{F}} door1 *> FX13 *> [1]^^(t+1) *> const 0.
Proof. unfold door1. es. Qed.

Definition YOfg k u : side :=
  DELBO *> [1;0] *> W2 *> [0] *> W2^^(3+k) *> [0] *> W2 *> FW0 *> [1]^^u *> const 0.

Lemma vis_birth_g u:
  visB (FX13 *> [1]^^u *> const 0) (YOfg 8 u).
Proof.
  eexists. split.
  - intros l. unfold door3.
    exact (excE_B1 l ([1;0;1;0;1;0] *> [0] *> W2^^11 *> [0] *> W2 *> FW0 *> [1]^^u *> const 0)).
  - intros l. unfold YOfg, door1. exact (excE_B2 l _).
Qed.

Lemma vis_first_g k u:
  visB (YOfg k (2+u)) (P0E false false 1 k 0 (FWl 1 *> [1]^^(1+u) *> const 0)).
Proof.
  exists (DB2 *> W2^^3 *> [0] *> W2^^(2+k) *> [0] *> W2 *> [1] *> door1 *> FW1 *> [1]^^(1+u) *> const 0).
  split.
  - intros l. unfold YOfg, door1, door3. es.
  - intros l. unfold P0E, lr0, door1, door3. cbn [DEL FWl].
    exact (excE_A1 l _).
Qed.

Definition wmin (i:nat) : nat :=
  match i with
  | 0%nat => 2 | 3%nat => 0 | 5%nat => 3 | 11%nat => 0 | 13%nat => 3 | _ => 1
  end.
Definition dm (i:nat) : nat :=
  match i with 3%nat => 2 | _ => 1 end.

Lemma front_visit_g i t:
  i <= 13 -> visB (FWl i *> [1]^^(wmin i + t) *> const 0) (FWl (S i) *> [1]^^(t + dm i) *> const 0).
Proof.
  intros Hi.
  do 14 (destruct i as [|i];
    [ eexists; split; intros l;
      [ apply fwg0_B || apply fwg1_B || apply fwg2_B || apply fwg3_B || apply fwg4_B
        || apply fwg5_B || apply fwg6_B || apply fwg7_B || apply fwg8_B || apply fwg9_B
        || apply fwg10_B || apply fwg11_B || apply fwg12_B || apply fwg13_B
      | apply fwg0_A || apply fwg1_A || apply fwg2_A || apply fwg3_A || apply fwg4_A
        || apply fwg5_A || apply fwg6_A || apply fwg7_A || apply fwg8_A || apply fwg9_A
        || apply fwg10_A || apply fwg11_A || apply fwg12_A || apply fwg13_A ]
    | ]).
  lia.
Qed.

(* ---------------------------------------------------------------- *)
(* Part 9: Good3 = Good2 with short frontier tails (supersedes Part 7). *)

Inductive T3 : bool -> side -> Prop :=
| T3_lev ta tb x R : T3 (negb tb) R -> T3 ta (levG ta tb x R)
| T3_P0O ta o m q s X : T3 o X -> T3 ta (P0O ta o m q s X)
| T3_P0E ta o m q s X : T3 o X -> T3 ta (P0E ta o m q s X)
| T3_W i t : i <= 13 -> T3 false (FWl i *> [1]^^t *> const 0)
| T3_X u : T3 false (FX13 *> [1]^^u *> const 0)
| T3_Y k u : T3 false (YOfg k u).

(* remaining (uncovered) cases *)
Inductive Stk3 : bool -> side -> Prop :=
| S3_bnd ta tb x R : bnd x -> Stk3 ta (levG ta tb x R)
| S3_pass ta tb x R : passes x = true -> Stk3 (negb tb) R -> Stk3 ta (levG ta tb x R)
| S3_P0O ta o m q s X : Stk3 o X -> Stk3 ta (P0O ta o m q s X)
| S3_P0E ta o m s X : Stk3 ta (P0E ta o m 0 s X)
| S3_W i t : t < wmin i -> Stk3 false (FWl i *> [1]^^t *> const 0)
| S3_Y k u : u < 2 -> Stk3 false (YOfg k u).

Theorem T3_step ta X: T3 ta X -> (exists Y, VisT ta X Y /\ T3 ta Y) \/ Stk3 ta X.
Proof.
  induction 1 as [ta tb x R HR IH|ta o m q s X HX IH|ta o m q s X HX IH|i t Hi|u|k u].
  - destruct (bnd_dec x) as [Hb|Hok]; [ right; apply S3_bnd; exact Hb | ].
    destruct (passes x) eqn:Hp.
    + destruct IH as [[R' [HV HT]]|HS]; [ | right; apply S3_pass; assumption ].
      left. exists (levG ta tb (vis1 x) R'). split.
      * apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
      * apply T3_lev. exact HT.
    + left. exists (levG ta tb (vis1 x) R). split.
      * apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
      * apply T3_lev. exact HR.
  - destruct IH as [[Y [HV HT]]|HS]; [ | right; apply S3_P0O; exact HS ].
    left. exists (P0E ta o m q (s+1) Y). split.
    + apply P0O_visit. exact HV.
    + apply T3_P0E. exact HT.
  - destruct q as [|q]; [ right; apply S3_P0E | ].
    left. exists (P0O ta o (1+m) q s X). split.
    + exact (P0E_visit ta o m q s X).
    + apply T3_P0O. exact HX.
  - destruct (Nat.lt_ge_cases t (wmin i)) as [Ht|Ht]; [ right; apply S3_W; exact Ht | ].
    replace t with (wmin i + (t - wmin i)) by lia.
    left. exists (FWl (S i) *> [1]^^(t - wmin i + dm i) *> const 0). split.
    + exact (front_visit_g i (t - wmin i) Hi).
    + destruct (Nat.le_gt_cases (S i) 13) as [Hs|Hs].
      * apply T3_W. exact Hs.
      * replace (S i) with 14 by lia. apply T3_X.
  - left. exists (YOfg 8 u). split; [ exact (vis_birth_g u) | apply T3_Y ].
  - destruct (Nat.lt_ge_cases u 2) as [Hu|Hu]; [ right; apply S3_Y; exact Hu | ].
    replace u with (2 + (u-2)) by lia.
    left. eexists. split; [ exact (vis_first_g k (u-2)) | ].
    apply T3_P0E. apply T3_W. lia.
Qed.

Definition Good3 (X:side) : Prop := exists tb x R, X = levG true tb x R /\ T3 (negb tb) R.

Definition StkR3 (X:side) : Prop :=
  exists tb x R, X = levG true tb x R /\ (bnd x \/ (passes x = true /\ Stk3 (negb tb) R)).

Theorem Main3 X: Good3 X -> (exists Y, visitR X Y /\ Good3 Y) \/ StkR3 X.
Proof.
  intros [tb [x [R [-> HT]]]].
  destruct (bnd_dec x) as [Hb|Hok];
    [ right; exists tb, x, R; split; [reflexivity | left; exact Hb] | ].
  destruct (passes x) eqn:Hp.
  - destruct (T3_step (negb tb) R HT) as [[R' [HV HT']]|HS].
    + left. exists (levG true tb (vis1 x) R'). split.
      * apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
      * exists tb, (vis1 x), R'. split; [ reflexivity | exact HT' ].
    + right. exists tb, x, R. split; [ reflexivity | right; split; assumption ].
  - left. exists (levG true tb (vis1 x) R). split.
    + apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
    + exists tb, (vis1 x), R. split; [ reflexivity | exact HT ].
Qed.

(* ---------------------------------------------------------------- *)
(* Part 10: digesting levels (stage loops of the merged digestion rules).
   These regions absorb the visit (the update stops inside them), so the
   part R behind them is arbitrary.  Each form below is one stage; a visit
   keeps it in the same stage until a counter runs out (then Stk4). *)

Definition Hform (ta:bool) k (R:side) : side :=
  if ta then [0;1;0] *> W2^^k *> [0;1;0] *> R else MID *> W2^^k *> [0;1;0] *> R.
Definition Qform (ta:bool) k y (R:side) : side :=
  if ta then [0;1;0] *> W2^^k *> W3^^(1+y) *> R else MID *> W2^^k *> W3^^(1+y) *> R.
Definition Cform (ta:bool) k W j (R:side) : side :=
  if ta then [0] *> W2^^(1+k) *> Wl W (Cin j R) else MID *> [1;0] *> W2^^k *> Wl W (Cin j R).
Definition P3Of (ta:bool) k y (R:side) : side := DEL ta false *> W2^^k *> W3^^(7+y) *> R.
Definition P3Ef (ta:bool) k y (R:side) : side := DEL ta true *> [1;0] *> W2^^k *> W3^^(1+y) *> R.
Definition P4Of (ta b:bool) k q y (R:side) : side :=
  DEL ta false *> [1;0] *> W2^^k *> [0] *> Q4 b q (W3^^(9+y) *> R).
Definition P4Ef (ta b:bool) k q y (R:side) : side :=
  DEL ta true *> W2^^(1+k) *> [0] *> Q4 b q (W3^^(1+y) *> R).
Definition P2rOf (ta:bool) m q (R:side) : side := DEL ta false *> W2^^(2+m) *> MID *> [1;0]^^(1+q) *> R.
Definition P2rEf (ta:bool) m q (R:side) : side := DEL ta true *> [1;0] *> W2^^m *> MID *> [1;0]^^(1+q) *> R.

Lemma digE_T ta (X:side): VisT ta (DEL ta true *> [1;0] *> X) (DEL ta false *> X).
Proof. destruct ta; [ exact (digE_A X) | exact (digE_B X) ]. Qed.

Lemma stepH ta k R: VisT ta (Hform ta (1+k) R) (Hform ta k (W3^^2 *> R)).
Proof. destruct ta; [ exact (digH_A k R) | exact (digH_B k R) ]. Qed.

Lemma stepQ ta k y R: VisT ta (Qform ta k (2+y) R) (Qform ta (k+3) y R).
Proof. destruct ta; [ exact (digQ_A k y R) | exact (digQ_B k y R) ]. Qed.

Lemma stepC ta k W j R: VisT ta (Cform ta k W (2+j) R) (Cform ta (k+1) W j (W3^^2 *> R)).
Proof.
  destruct ta; cbn [VisT Cform]; destruct k as [|k].
  - exact (digC_A0 W (2+j) R).
  - replace (1 + (S k + 1)) with (k+3) by lia. exact (digC_A k W (2+j) R).
  - exact (digC_B0 W (2+j) R).
  - replace (S k + 1) with (k+2) by lia. exact (digC_B k W (2+j) R).
Qed.

Lemma stepP3O ta k y R: VisT ta (P3Of ta k y R) (P3Ef ta (k+8) y R).
Proof. destruct ta; [ exact (digP3O_A k y R) | exact (digP3O_B k y R) ]. Qed.

Lemma stepP3E ta k y R: VisT ta (P3Ef ta k (6+y) R) (P3Of ta k y R).
Proof. exact (digE_T ta _). Qed.

Lemma stepP4O ta b k q y R: VisT ta (P4Of ta b k q y R) (P4Ef ta b (k+1) (q+9) y R).
Proof.
  unfold P4Ef. replace (1 + (k+1)) with (k+2) by lia.
  destruct ta; [ exact (digP4O_A b k q y R) | exact (digP4O_B b k q y R) ].
Qed.

Lemma stepP4E ta b k q y R: VisT ta (P4Ef ta b k q (8+y) R) (P4Of ta b k q y R).
Proof. exact (digE_T ta _). Qed.

Lemma stepP2rO ta m q R: VisT ta (P2rOf ta m q R) (P2rEf ta (m+1) (q+6) R).
Proof.
  unfold P2rEf. replace (1 + (q+6)) with (q+7) by lia.
  destruct ta; [ exact (digP2rO_A m q R) | exact (digP2rO_B m q R) ].
Qed.

Lemma stepP2rE ta m q R: VisT ta (P2rEf ta (2+m) q R) (P2rOf ta m q R).
Proof. exact (digE_T ta _). Qed.

Inductive T4 : bool -> side -> Prop :=
| T4_lev ta tb x R : T4 (negb tb) R -> T4 ta (levG ta tb x R)
| T4_P0O ta o m q s X : T4 o X -> T4 ta (P0O ta o m q s X)
| T4_P0E ta o m q s X : T4 o X -> T4 ta (P0E ta o m q s X)
| T4_W i t : i <= 13 -> T4 false (FWl i *> [1]^^t *> const 0)
| T4_X u : T4 false (FX13 *> [1]^^u *> const 0)
| T4_Y k u : T4 false (YOfg k u)
| T4_H ta k R : T4 ta (Hform ta k R)
| T4_Q ta k y R : T4 ta (Qform ta k y R)
| T4_C ta k W j R : T4 ta (Cform ta k W j R)
| T4_P3O ta k y R : T4 ta (P3Of ta k y R)
| T4_P3E ta k y R : T4 ta (P3Ef ta k y R)
| T4_P4O ta b k q y R : T4 ta (P4Of ta b k q y R)
| T4_P4E ta b k q y R : T4 ta (P4Ef ta b k q y R)
| T4_P2rO ta m q R : T4 ta (P2rOf ta m q R)
| T4_P2rE ta m q R : T4 ta (P2rEf ta m q R).

Inductive Stk4 : bool -> side -> Prop :=
| S4_bnd ta tb x R : bnd x -> Stk4 ta (levG ta tb x R)
| S4_pass ta tb x R : passes x = true -> Stk4 (negb tb) R -> Stk4 ta (levG ta tb x R)
| S4_P0O ta o m q s X : Stk4 o X -> Stk4 ta (P0O ta o m q s X)
| S4_P0E ta o m s X : Stk4 ta (P0E ta o m 0 s X)
| S4_W i t : t < wmin i -> Stk4 false (FWl i *> [1]^^t *> const 0)
| S4_Y k u : u < 2 -> Stk4 false (YOfg k u)
| S4_H ta R : Stk4 ta (Hform ta 0 R)
| S4_Q ta k y R : y < 2 -> Stk4 ta (Qform ta k y R)
| S4_C ta k W j R : j < 2 -> Stk4 ta (Cform ta k W j R)
| S4_P3E ta k y R : y < 6 -> Stk4 ta (P3Ef ta k y R)
| S4_P4E ta b k q y R : y < 8 -> Stk4 ta (P4Ef ta b k q y R)
| S4_P2rE ta m q R : m < 2 -> Stk4 ta (P2rEf ta m q R).

Theorem T4_step ta X: T4 ta X -> (exists Y, VisT ta X Y /\ T4 ta Y) \/ Stk4 ta X.
Proof.
  induction 1 as [ta tb x R HR IH|ta o m q s X HX IH|ta o m q s X HX IH|i t Hi|u|k u
    |ta k R|ta k y R|ta k W j R|ta k y R|ta k y R|ta b k q y R|ta b k q y R|ta m q R|ta m q R].
  - destruct (bnd_dec x) as [Hb|Hok]; [ right; apply S4_bnd; exact Hb | ].
    destruct (passes x) eqn:Hp.
    + destruct IH as [[R' [HV HT]]|HS]; [ | right; apply S4_pass; assumption ].
      left. exists (levG ta tb (vis1 x) R'). split.
      * apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
      * apply T4_lev. exact HT.
    + left. exists (levG ta tb (vis1 x) R). split.
      * apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
      * apply T4_lev. exact HR.
  - destruct IH as [[Y [HV HT]]|HS]; [ | right; apply S4_P0O; exact HS ].
    left. exists (P0E ta o m q (s+1) Y). split.
    + apply P0O_visit. exact HV.
    + apply T4_P0E. exact HT.
  - destruct q as [|q]; [ right; apply S4_P0E | ].
    left. exists (P0O ta o (1+m) q s X). split.
    + exact (P0E_visit ta o m q s X).
    + apply T4_P0O. exact HX.
  - destruct (Nat.lt_ge_cases t (wmin i)) as [Ht|Ht]; [ right; apply S4_W; exact Ht | ].
    replace t with (wmin i + (t - wmin i)) by lia.
    left. exists (FWl (S i) *> [1]^^(t - wmin i + dm i) *> const 0). split.
    + exact (front_visit_g i (t - wmin i) Hi).
    + destruct (Nat.le_gt_cases (S i) 13) as [Hs|Hs].
      * apply T4_W. exact Hs.
      * replace (S i) with 14 by lia. apply T4_X.
  - left. exists (YOfg 8 u). split; [ exact (vis_birth_g u) | apply T4_Y ].
  - destruct (Nat.lt_ge_cases u 2) as [Hu|Hu]; [ right; apply S4_Y; exact Hu | ].
    replace u with (2 + (u-2)) by lia.
    left. eexists. split; [ exact (vis_first_g k (u-2)) | ].
    apply T4_P0E. apply T4_W. lia.
  - destruct k as [|k]; [ right; apply S4_H | ].
    left. eexists. split; [ exact (stepH ta k R) | apply T4_H ].
  - destruct (Nat.lt_ge_cases y 2) as [Hy|Hy]; [ right; apply S4_Q; exact Hy | ].
    replace y with (2 + (y-2)) by lia.
    left. eexists. split; [ exact (stepQ ta k (y-2) R) | apply T4_Q ].
  - destruct (Nat.lt_ge_cases j 2) as [Hj|Hj]; [ right; apply S4_C; exact Hj | ].
    replace j with (2 + (j-2)) by lia.
    left. eexists. split; [ exact (stepC ta k W (j-2) R) | apply T4_C ].
  - left. eexists. split; [ exact (stepP3O ta k y R) | apply T4_P3E ].
  - destruct (Nat.lt_ge_cases y 6) as [Hy|Hy]; [ right; apply S4_P3E; exact Hy | ].
    replace y with (6 + (y-6)) by lia.
    left. eexists. split; [ exact (stepP3E ta k (y-6) R) | apply T4_P3O ].
  - left. eexists. split; [ exact (stepP4O ta b k q y R) | apply T4_P4E ].
  - destruct (Nat.lt_ge_cases y 8) as [Hy|Hy]; [ right; apply S4_P4E; exact Hy | ].
    replace y with (8 + (y-8)) by lia.
    left. eexists. split; [ exact (stepP4E ta b k q (y-8) R) | apply T4_P4O ].
  - left. eexists. split; [ exact (stepP2rO ta m q R) | apply T4_P2rE ].
  - destruct (Nat.lt_ge_cases m 2) as [Hm|Hm]; [ right; apply S4_P2rE; exact Hm | ].
    replace m with (2 + (m-2)) by lia.
    left. eexists. split; [ exact (stepP2rE ta (m-2) q R) | apply T4_P2rO ].
Qed.

Definition Good4 (X:side) : Prop := exists tb x R, X = levG true tb x R /\ T4 (negb tb) R.

Definition StkR4 (X:side) : Prop :=
  exists tb x R, X = levG true tb x R /\ (bnd x \/ (passes x = true /\ Stk4 (negb tb) R)).

Theorem Main4 X: Good4 X -> (exists Y, visitR X Y /\ Good4 Y) \/ StkR4 X.
Proof.
  intros [tb [x [R [-> HT]]]].
  destruct (bnd_dec x) as [Hb|Hok];
    [ right; exists tb, x, R; split; [reflexivity | left; exact Hb] | ].
  destruct (passes x) eqn:Hp.
  - destruct (T4_step (negb tb) R HT) as [[R' [HV HT']]|HS].
    + left. exists (levG true tb (vis1 x) R'). split.
      * apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
      * exists tb, (vis1 x), R'. split; [ reflexivity | exact HT' ].
    + right. exists tb, x, R. split; [ reflexivity | right; split; assumption ].
  - left. exists (levG true tb (vis1 x) R). split.
    + apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
    + exists tb, (vis1 x), R. split; [ reflexivity | exact HT ].
Qed.

(* ---------------------------------------------------------------- *)
(* Part 11: start.  X79 = fresh-B orbit word after 79 visits (from 0101), without
   the root door RD0; generated by tools_1RB0LF/good/coqdef/vis2.py.  It is the first
   orbit word in Good3/Good4: A-type E,P1(50,5,46) with even last run, then
   an A-type E,P0, then the frontier W1 with trailing run [1]^1. *)
Definition X79 : side := [0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;0;1;0;1] *> const 0.

Lemma X79_eq: X79 = levG true false (LE1 24 1 21)
  (P0E true false 1 20 0 (FWl 1 *> [1]^^1 *> const 0)).
Proof. reflexivity. Qed.

Lemma start3: Good3 X79.
Proof.
  exists false, (LE1 24 1 21), (P0E true false 1 20 0 (FWl 1 *> [1]^^1 *> const 0)).
  split; [ exact X79_eq | ].
  apply T3_P0E. apply T3_W. lia.
Qed.

Lemma start4: Good4 X79.
Proof.
  exists false, (LE1 24 1 21), (P0E true false 1 20 0 (FWl 1 *> [1]^^1 *> const 0)).
  split; [ exact X79_eq | ].
  apply T4_P0E. apply T4_W. lia.
Qed.


(* ===== Good5 (merged from scratch_g5_def.v) ===== *)

(* ================================================================ *)
(* Good5 scratch.  Part A: the root II->I of the fresh-B orbit in the
   visitR interface (five root visits), checked against the real orbit
   (visits 138..143, 476..481, 41500..41505 of orbB_200k).

   Root word (without RD0) with an A-type root level of even last run
   (tb = false) in O,P2 with p = 4, i.e. LO2 0 q (S r0):
     X0 = DEL true false [1]^4 [0][1][3] [1]^(2q+1) [0][1][3] [1]^(2r0+6) R
   visit 1  X0 -> X1   E,P2 with p = 3 (not an lev form)          rP2_o m=0
   visit 2  X1 -> X2   O,P2 with p = 2                             rE
   visit 3  X2 -> X3   E,P0' : q-run +8, r-run -1, and the child
                       delimiter DEL true e is rewritten to YE/YO
                       (the HALF visit of the child: only its
                       delimiter is read, no door re-split)          rII3
   visit 4  X3 -> X4   O form of X3                                rE
   visit 5  X4 -> X5   E,P1(4,q+6,r-2) = LE1 1 (q+5) r0, the A
                       excursion makes two B excursions into the
                       child (SAME-TYPE entry), hypotheses HA HB      rII5
   The child R = DEL true e *> T is not touched in visits 1, 2, 4. *)

Definition Yd (e:bool) : list Sym := if e then YE else YO.

Definition X1f q r0 (R:side) : side :=
  DEL true true *> [1;0] *> W2^^1 *> MID *> [1;0] *> W2^^(q+3) *> MID *> W2^^(1+r0) *> [1] *> door3 *> R.
Definition X2f q r0 (R:side) : side :=
  DEL true false *> W2^^1 *> MID *> [1;0] *> W2^^(q+3) *> MID *> W2^^(1+r0) *> [1] *> door3 *> R.
Definition X3f q r0 e (T:side) : side :=
  DEL true true *> W2^^1 *> [0] *> [1;0] *> W2^^(q+7) *> [0] *> [1;0] *> W2^^(r0+2) *> Yd e *> T.
Definition X4f q r0 e (T:side) : side :=
  DEL true false *> [1;0] *> [0] *> [1;0] *> W2^^(q+7) *> [0] *> [1;0] *> W2^^(r0+2) *> Yd e *> T.

Lemma rII1 q r0 (R:side):
  visitR (levG true false (LO2 0 q (1+r0)) R) (X1f q r0 R).
Proof.
  exists ([0] *> DEL false false *> body (LO2 0 q (1+r0)) false (door3 *> R)). split.
  - intros l. unfold levG. exact (rloc l _ false).
  - intros l. unfold X1f. cbn [body lastrun]. exact (rP2_o l _ 0 q).
Qed.

Lemma rII2 q r0 (R:side): visitR (X1f q r0 R) (X2f q r0 R).
Proof.
  eexists. split.
  - intros l. unfold X1f. exact (rloc l _ true).
  - intros l. unfold X2f. exact (rE l _).
Qed.

Lemma rII3_A (l T:side) q r0 e:
  l {{A}}> [0] *> DEL false false *> W2^^1 *> MID *> [1;0] *> W2^^(q+3) *> MID *> W2^^(1+r0) *> [1] *> door3 *> DEL true e *> T -->+
  l <{{F}} [0] *> DEL true true *> W2^^1 *> [0] *> [1;0] *> W2^^(q+7) *> [0] *> [1;0] *> W2^^(r0+2) *> Yd e *> T.
Proof. unfold door3; destruct e; cbn [DEL Yd]; es. Qed.

Lemma rII3 q r0 e (T:side): visitR (X2f q r0 (DEL true e *> T)) (X3f q r0 e T).
Proof.
  eexists. split.
  - intros l. unfold X2f. exact (rloc l _ false).
  - intros l. unfold X3f. exact (rII3_A l T q r0 e).
Qed.

Lemma rII4 q r0 e (T:side): visitR (X3f q r0 e T) (X4f q r0 e T).
Proof.
  eexists. split.
  - intros l. unfold X3f. exact (rloc l _ true).
  - intros l. unfold X4f. exact (rE l _).
Qed.

Lemma rII5_A (l Y0 Y1 Y2:side) q r0:
  (forall l, l {{B}}> Y0 -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> Y1 -->+ l <{{F}} Y2) ->
  l {{A}}> [0] *> DEL false false *> [1;0] *> [0] *> [1;0] *> W2^^(q+7) *> [0] *> [1;0] *> W2^^(r0+2) *> Y0 -->+
  l <{{F}} [0] *> DEL true true *> W2^^2 *> [0] *> [1;0] *> W2^^(q+6) *> MID2 *> W2^^(r0+2) *> Y2.
Proof.
  intros HA HB.
  assert (HA': forall l, l {{B}}> Y0 -->* l <{{F}} Y1) by (intros; apply progress_evstep, HA).
  assert (HB': forall l, l {{B}}> Y1 -->* l <{{F}} Y2) by (intros; apply progress_evstep, HB).
  replace (q+7) with (1+(q+6)) by lia.
  cbn [DEL]. es. follow HA'. es. follow HB'. es.
Qed.

Lemma lr_eq r0 (Y:side): W2^^(r0+2) *> Y = W2^^r0 *> [1] *> door3 *> Y.
Proof. unfold door3. rewrite !lpow_add, !Str_app_assoc. reflexivity. Qed.

(* visit 5 with generic child excursions (the SAME-TYPE B,B entry) *)
Lemma rII5 q r0 e (T Y1 Y2:side):
  (forall l, l {{B}}> Yd e *> T -->+ l <{{F}} Y1) ->
  (forall l, l {{B}}> Y1 -->+ l <{{F}} Y2) ->
  visitR (X4f q r0 e T) (levG true false (LE1 1 (q+5) r0) Y2).
Proof.
  intros HA HB. eexists. split.
  - intros l. unfold X4f. exact (rloc l _ false).
  - intros l. unfold levG. cbn [isE body lastrun].
    replace (1+(q+5)) with (q+6) by lia. rewrite <- lr_eq.
    exact (rII5_A l _ _ _ q r0 HA HB).
Qed.

(* the four normal A-type child states: child responses (Rule-14 HA/HB lemmas) *)
Definition Y2EP2 m q' (R:side) : side :=
  [0;1;0;1;0;1;0;0;1;0] *> W2^^(m+1) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> [1;0] *> W2^^q' *> MID *> R.

Lemma ch_EP2 m q' (R:side):
  (forall l, l {{B}}> Yd true *> [1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R -->+
             l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R) /\
  (forall l, l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R -->+
             l <{{F}} Y2EP2 m q' R).
Proof.
  split; intros l.
  - exact (R14_excE1 l _).
  - unfold Y2EP2. exact (HB_EP2 l _ m).
Qed.

Lemma Y2EP2_H m q' (R:side):
  Y2EP2 m q' R = Hform true 1 (W2^^(m+1) *> [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] *> [1;0] *> W2^^q' *> MID *> R).
Proof. reflexivity. Qed.

(* the full root II->I for an E,P2 child (any last-run parity tb' of the child, any R') *)
Theorem rootII_EP2 q r0 tb' m q' r' (R':side):
  let C := levG true tb' (LE2 m q' r') R' in
  let T := body (LE2 m q' r') tb' (door3 *> R') in
  let Y2 := Y2EP2 m q' (lastrun tb' r' (door3 *> R')) in
  visitR (levG true false (LO2 0 q (1+r0)) C) (X1f q r0 C) /\
  visitR (X1f q r0 C) (X2f q r0 C) /\
  visitR (X2f q r0 C) (X3f q r0 true T) /\
  visitR (X3f q r0 true T) (X4f q r0 true T) /\
  visitR (X4f q r0 true T) (levG true false (LE1 1 (q+5) r0) Y2).
Proof.
  intros C T Y2. split; [|split; [|split; [|split]]].
  - apply rII1.
  - apply rII2.
  - apply rII3.
  - apply rII4.
  - destruct (ch_EP2 m q' (lastrun tb' r' (door3 *> R'))) as [HA HB].
    exact (rII5 q r0 true T _ _ HA HB).
Qed.

(* the other three normal A-type child states: visit 5 with the child
   response discharged (child result = the Y2 rebuild form of Rule 14) *)
Theorem rootII5_OP2 q r0 m q' (R:side):
  visitR (X4f q r0 false (W2^^(2+m) *> MID *> [1;0] *> W2^^q' *> MID *> R))
         (levG true false (LE1 1 (q+5) r0)
            ([0;1;0;1;0;0;1;0;1;1;1;0] *> [1;0] *> W2^^(1+m) *> [0] *> W2^^(q'+4) *> MID *> R)).
Proof.
  apply rII5 with (Y1 := [0;1;0;1;0;1;0;1;0;0] *> W2^^(2+m) *> [0] *> W2^^(q'+4) *> MID *> R).
  - intros l. exact (HA_OP2 l R m q').
  - intros l. simpl. apply HB_O.
Qed.

Theorem rootII5_EP1 q r0 a q' s (R1 R2 R3:side):
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  visitR (X4f q r0 true ([1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> [1;0] *> W2^^s *> [1] *> R1))
         (levG true false (LE1 1 (q+5) r0)
            ([0;1;0;1;0;1;0;0] *> W2^^(a+2) *> [0] *> [1;0] *> W2^^(1+q') *> [0] *> W2^^(s+3) *> [1] *> R3)).
Proof.
  intros HB HA.
  apply rII5 with (Y1 := [0;1;0;1;0;1;0;0;1;0;1;1;1;0] *> [1;0] *> W2^^a *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> [1;0] *> W2^^s *> [1] *> R1).
  - intros l. apply R14_excE1.
  - intros l. exact (HB_EP1 l R1 R2 R3 a q' s HB HA).
Qed.

Theorem rootII5_OP1 q r0 m q' s (R1 R2 R3:side):
  (forall l, l {{B}}> R1 -->+ l <{{F}} R2) ->
  (forall l, l {{A}}> R2 -->+ l <{{F}} R3) ->
  visitR (X4f q r0 false ([1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(1+q') *> MID2 *> [1;0] *> W2^^s *> [1] *> R1))
         (levG true false (LE1 1 (q+5) r0)
            ([0;1;0;1;0;0;1;0;1;1;1;0] *> W2^^(m+1) *> MID *> W2^^(q'+1) *> [0] *> W2^^(s+3) *> [1] *> R3)).
Proof.
  intros HB HA.
  apply rII5 with (Y1 := [0;1;0;1;0;1;0;1;0;0] *> [1;0] *> W2^^(m+1) *> MID *> W2^^(q'+1) *> [0] *> W2^^(s+3) *> [1] *> R3).
  - intros l. exact (HA_OP1 l R1 R2 R3 m q' s HB HA).
  - intros l. simpl. apply HB_O.
Qed.

(* ================================================================ *)
(* Part A2: STAGE-A absorption (investigation 1, verified -> proven here).
   A P1 level in O form whose last run is followed directly by a [3]-stack
   [3]^(4+n) absorbs the visit: p+3, q-2, s+12 (as runs), stack -4.
   Both level types, both last-run parities; R arbitrary. *)

Lemma stA_upd_o (l R:side) m q s n:
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(2+q) *> MID2 *> [1;0] *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.
Lemma stA_upd_e (l R:side) m q s n:
  l {{B}}> door1 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(2+q) *> MID2 *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door1 *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door1; cbn [DEL]. es. Qed.
Lemma stB_upd_o (l R:side) m q s n:
  l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(2+q) *> MID2 *> [1;0] *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> [1;0] *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.
Lemma stB_upd_e (l R:side) m q s n:
  l {{B}}> door3 *> DEL false false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(2+q) *> MID2 *> W2^^s *> W3^^(4+n) *> R -->+
  l <{{F}} door3 *> DEL true true *> W2^^(m+2) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> W2^^(s+6) *> W3^^n *> R.
Proof. unfold door3; cbn [DEL]. es. Qed.

Definition lro (o:bool) s (X:side) : side := if o then [1;0] *> W2^^s *> X else W2^^s *> X.
Definition SAO (ta o:bool) m q s n (R:side) : side :=
  DEL ta false *> [1;0] *> W2^^m *> [0] *> [1;0] *> W2^^(2+q) *> MID2 *> lro o s (W3^^n *> R).
Definition SAE (ta o:bool) a q s n (R:side) : side :=
  DEL ta true *> W2^^(1+a) *> [0] *> [1;0] *> W2^^(1+q) *> MID2 *> lro o s (W3^^n *> R).

Theorem stageA_O ta o m q s n (R:side):
  VisT ta (SAO ta o m q s (4+n) R) (SAE ta o (m+1) q (s+6) n R).
Proof.
  unfold SAO, SAE, lro. replace (1+(m+1)) with (m+2) by lia.
  destruct ta, o; cbn [VisT]; eexists; split; intros l.
  - exact (local_exc l _ false).
  - exact (stA_upd_o l R m q s n).
  - exact (local_exc l _ false).
  - exact (stA_upd_e l R m q s n).
  - exact (stB_upd_o l R m q s n).
  - exact (local_exc l _ true).
  - exact (stB_upd_e l R m q s n).
  - exact (local_exc l _ true).
Qed.

Theorem stageA_E ta o a q s n (R:side):
  VisT ta (SAE ta o a (1+q) s n R) (SAO ta o a q s n R).
Proof.
  unfold SAO, SAE. change (W2^^(1+a)) with ([1;0] ++ ([1;0] ++ W2^^a)).
  replace (1+(1+q)) with (2+q) by lia.
  rewrite !Str_app_assoc. exact (digE_T ta _).
Qed.

(* the stage-A loop: two visits, stack -4, q -1 (pairs), s +6 (pairs) *)
Theorem stageA_cycle ta o m q s n (R:side):
  exists Y, VisT ta (SAO ta o m (1+q) s (4+n) R) Y /\ VisT ta Y (SAO ta o (m+1) q (s+6) n R).
Proof.
  exists (SAE ta o (m+1) (1+q) (s+6) n R). split.
  - exact (stageA_O ta o m (1+q) s n R).
  - exact (stageA_E ta o (m+1) q (s+6) n R).
Qed.

(* ================================================================ *)
(* Part A3: the DD-table (investigation 1) as exact arithmetic on lev.
   lp x = last parameter (the last run of the level is [1]^(2 lp + 4 + [tb])),
   oO x = 1 for O forms.  d(P,C) = s_P - 2 s_C - 2[C is O] in run lengths; with
   s = 2 lp + const the change of d in one parent pass (parent visit that
   passes a visit to C) is  2 dlp_P - 4 dlp_C - 2 doO_C. *)

Definition lp (x:lev) : nat :=
  match x with
  | LE1 _ _ s | LO1 _ _ s | LE1x _ s | LO1x _ s | LED _ s | LOD _ s => s
  | LE2 _ _ r | LO2 _ _ r => r
  end.
Definition oO (x:lev) : nat := if isE x then 0 else 1.
(* Delta d of the child event, as in the DD-table: 0 (R1, R3/R4, LO1x), 4 (R2, R5) *)
Definition ddC (x:lev) : nat := match x with LO2 _ _ _ | LOD _ _ => 4 | _ => 0 end.

Lemma vis1_lp_pass x: passes x = true -> lp (vis1 x) = lp x + 1.
Proof. destruct x as [a q s|m [|q] s|m q r|m q r|a s|m s|a s|m s]; cbn; intros H; try discriminate; lia. Qed.

Lemma vis1_lp_stop x: passes x = false -> lp (vis1 x) = lp x.
Proof. destruct x as [a q s|m [|q] s|m q r|m q r|a s|m s|a s|m s]; cbn; intros H; try discriminate; lia. Qed.

(* DD-table, one parent pass: d' = d + ddC(C)  [proven] *)
Theorem DD_pass xP xC: passes xP = true ->
  2 * lp (vis1 xP) + 4 * lp xC + 2 * oO xC =
  2 * lp xP + 4 * lp (vis1 xC) + 2 * oO (vis1 xC) + ddC xC.
Proof.
  intros Hp. rewrite (vis1_lp_pass xP Hp).
  destruct xC as [a q s|m [|q] s|m q r|m q r|a s|m s|a s|m s]; cbn; lia.
Qed.

(* G7 (s_P >= 2 s_C + 2[C is O], any constant offset c of the run encodings)
   is preserved by every normal pair event: parent passes (child visited)
   and parent stops (child untouched).  [proven] *)
Definition G7c (c:nat) (xP xC:lev) : Prop := 4 * lp xC + 2 * oO xC + c <= 2 * lp xP.

Theorem G7_pass c xP xC: passes xP = true -> G7c c xP xC -> G7c c (vis1 xP) (vis1 xC).
Proof. unfold G7c. intros Hp H. pose proof (DD_pass xP xC Hp). lia. Qed.

Theorem G7_stop c xP xC: passes xP = false -> G7c c xP xC -> G7c c (vis1 xP) xC.
Proof. unfold G7c. intros Hp H. rewrite (vis1_lp_stop xP Hp). exact H. Qed.

(* the root II->I lowers lp of the parent by one (Delta d = -2, DD-table) *)
Lemma DD_R14 q r0: lp (LO2 0 q (1+r0)) = lp (LE1 1 (q+5) r0) + 1.
Proof. cbn. lia. Qed.

(* stage A in DD terms: the child's last parameter grows by 6 per absorbing pass
   (alpha = 12 cells of s, i.e. Delta d = -2 alpha is not covered by G7c) *)
(* ================================================================ *)
(* Part B: Good5, StkR5, Main5. *)

(* root II->I words (child = normal A-type E,P2 level, the part R' behind the
   child is arbitrary: the II->I does not read it, and the rebuilt child is an
   H form, which absorbs visits) *)
Inductive RII : side -> Prop :=
| RII0 q r0 tb' m q' r' (R':side) : RII (levG true false (LO2 0 q (1+r0)) (levG true tb' (LE2 m q' r') R'))
| RII1 q r0 tb' m q' r' (R':side) : RII (X1f q r0 (levG true tb' (LE2 m q' r') R'))
| RII2 q r0 tb' m q' r' (R':side) : RII (X2f q r0 (levG true tb' (LE2 m q' r') R'))
| RII3 q r0 tb' m q' r' (R':side) : RII (X3f q r0 true (body (LE2 m q' r') tb' (door3 *> R')))
| RII4 q r0 tb' m q' r' (R':side) : RII (X4f q r0 true (body (LE2 m q' r') tb' (door3 *> R'))).

Definition Good5 (X:side) : Prop := Good4 X \/ RII X.

(* T4 without a leading normal E,P2 level *)
Definition isLE2 (x:lev) : bool := match x with LE2 _ _ _ => true | _ => false end.

Inductive T4ne : bool -> side -> Prop :=
| N4_lev ta tb x R : isLE2 x = false -> T4 (negb tb) R -> T4ne ta (levG ta tb x R)
| N4_P0O ta o m q s X : T4 o X -> T4ne ta (P0O ta o m q s X)
| N4_P0E ta o m q s X : T4 o X -> T4ne ta (P0E ta o m q s X)
| N4_W i t : i <= 13 -> T4ne false (FWl i *> [1]^^t *> const 0)
| N4_X u : T4ne false (FX13 *> [1]^^u *> const 0)
| N4_Y k u : T4ne false (YOfg k u)
| N4_H ta k R : T4ne ta (Hform ta k R)
| N4_Q ta k y R : T4ne ta (Qform ta k y R)
| N4_C ta k W j R : T4ne ta (Cform ta k W j R)
| N4_P3O ta k y R : T4ne ta (P3Of ta k y R)
| N4_P3E ta k y R : T4ne ta (P3Ef ta k y R)
| N4_P4O ta b k q y R : T4ne ta (P4Of ta b k q y R)
| N4_P4E ta b k q y R : T4ne ta (P4Ef ta b k q y R)
| N4_P2rO ta m q R : T4ne ta (P2rOf ta m q R)
| N4_P2rE ta m q R : T4ne ta (P2rEf ta m q R).

Lemma T4_split ta R: T4 ta R ->
  (exists tb' m q' r' R', R = levG ta tb' (LE2 m q' r') R') \/ T4ne ta R.
Proof.
  intros H. destruct H as [ta tb x R HR| | | | | | | | | | | | | |].
  - destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s];
      try (right; apply N4_lev; [reflexivity | exact HR]).
    left. exists tb, m, q, r, R. reflexivity.
  - right; apply N4_P0O; assumption.
  - right; apply N4_P0E; assumption.
  - right; apply N4_W; assumption.
  - right; apply N4_X.
  - right; apply N4_Y.
  - right; apply N4_H.
  - right; apply N4_Q.
  - right; apply N4_C.
  - right; apply N4_P3O.
  - right; apply N4_P3E.
  - right; apply N4_P4O.
  - right; apply N4_P4E.
  - right; apply N4_P2rO.
  - right; apply N4_P2rE.
Qed.

(* boundary cases that remain: LOD m<2; LO2 0 with r = 0, with an odd root last
   run (B child), or with a child that is not a normal E,P2 level *)
Definition bnd5 (tb:bool) (x:lev) (R:side) : Prop :=
  match x with
  | LO2 0 _ 0 => True
  | LO2 0 _ (S _) => tb = true \/ T4ne true R
  | LOD m _ => m < 2
  | _ => False
  end.

Definition StkR5 (X:side) : Prop :=
  exists tb x R, X = levG true tb x R /\ (bnd5 tb x R \/ (passes x = true /\ Stk4 (negb tb) R)).

Lemma bnd5_bnd tb x R: bnd5 tb x R -> bnd x.
Proof.
  destruct x as [a q s|m q s|m q r|[|m] q [|r]|a s|m s|a s|m s]; cbn; tauto.
Qed.

Lemma StkR5_StkR4 X: StkR5 X -> StkR4 X.
Proof.
  intros [tb [x [R [-> [Hb|Hp]]]]]; exists tb, x, R; split; [reflexivity| |reflexivity|].
  - left. exact (bnd5_bnd tb x R Hb).
  - right. exact Hp.
Qed.

Lemma Good4_Good5 X: Good4 X -> Good5 X.
Proof. intros H. left. exact H. Qed.

(* Main5: Main4's proof for every case except the boundary, where the
   root LO2 0 q (1+r0) with an even root run and an E,P2 child now steps *)
Theorem Main5 X: Good5 X -> (exists Y, visitR X Y /\ Good5 Y) \/ StkR5 X.
Proof.
  intros [HG|HR].
  - destruct HG as [tb [x [R [-> HT]]]].
    destruct (bnd_dec x) as [Hb|Hok].
    + destruct x as [a q s|m q s|m q r|[|m] q [|r]|a s|m s|a s|m s]; cbn in Hb;
        try contradiction; try lia.
      * right. exists tb, (LO2 0 q 0), R. split; [reflexivity | left; exact I].
      * destruct tb.
        { right. exists true, (LO2 0 q (S r)), R. split; [reflexivity | left; left; reflexivity]. }
        destruct (T4_split true R HT) as [[tb' [m [q' [r' [R' ->]]]]]|Hne].
        { left. exists (X1f q r (levG true tb' (LE2 m q' r') R')). split.
          - exact (rII1 q r _).
          - right. apply RII1. }
        right. exists false, (LO2 0 q (S r)), R. split; [reflexivity | left; right; exact Hne].
      * right. exists tb, (LOD m s), R. split; [reflexivity | left; exact Hb].
    + destruct (passes x) eqn:Hp.
      * destruct (T4_step (negb tb) R HT) as [[R' [HV HT']]|HS].
        { left. exists (levG true tb (vis1 x) R'). split.
          - apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. exact HV.
          - left. exists tb, (vis1 x), R'. split; [ reflexivity | exact HT' ]. }
        right. exists tb, x, R. split; [ reflexivity | right; split; assumption ].
      * left. exists (levG true tb (vis1 x) R). split.
        { apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity. }
        left. exists tb, (vis1 x), R. split; [ reflexivity | exact HT ].
  - left. destruct HR as [q r0 tb' m q' r' R'|q r0 tb' m q' r' R'|q r0 tb' m q' r' R'|q r0 tb' m q' r' R'|q r0 tb' m q' r' R'].
    + eexists. split; [ apply rII1 | right; apply RII1 ].
    + eexists. split; [ apply rII2 | right; apply RII2 ].
    + eexists. split; [ exact (rII3 q r0 true (body (LE2 m q' r') tb' (door3 *> R'))) | right; apply RII3 ].
    + eexists. split; [ apply rII4 | right; apply RII4 ].
    + destruct (rootII_EP2 q r0 tb' m q' r' R') as [_ [_ [_ [_ H5]]]].
      eexists. split; [ exact H5 | ].
      left. exists false, (LE1 1 (q+5) r0), (Y2EP2 m q' (lastrun tb' r' (door3 *> R'))).
      split; [ reflexivity | ]. rewrite Y2EP2_H. apply T4_H.
Qed.

Lemma start5: Good5 X79.
Proof. left. exact start4. Qed.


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


(* ================================================================ *)
(* Reduction to an abstract machine (merged from scratch_red_abs.v, red workflow).
   The root constructors RII1..RII4 of aroot are renamed ARII1..ARII4 here
   (clash with the existing RII constructors). *)
(* ================================================================ *)

(* ABSTRACT MACHINE for the fresh-B orbit of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF
   (scratch, red workflow 2026-11-29).

   Part 1  abstract tail states (ast) and root states (aroot), with integer
           parameters; the encoding aenc / renc into tapes reuses levG, P0O,
           P0E, FWl, YOfg, the digestion stage forms and X1f..X4f of the main
           file.  APfx w tr t is a literal prefix w followed by an abstract
           tail of type tr; ARaw w u is an explicit RLE word [k]^n ... 1^u 0^inf
           (junk / the final item of the frontier).
   Part 2  the abstract transition functions astep (tail, typed visit) and
           rstep (root visit), and their soundness: every transition that the
           function computes is simulated by the TM (VisT / visitR).
   Part 3  the halting condition: HaltV ta R = "the typed visit of R halts";
           propagated through passing levels and P0 levels; the final raw item
           is decided by a sound bounded symbolic simulation (copied from
           scratch_gwprec.v, Part 3).
   Part 3c flattening (aflat / rflat: every abstract word is a finite list
           followed by 0^inf) and the EXACT ORACLE orac: a visit for which no
           rule applies is computed by bounded concrete simulation (sound).
   Part 3d re-parse: the oracle result is parsed back into the grammar; the
           parse is kept only if it flattens back to the same word (checked).
   Part 4  the driven orbit and the reduction theorem.  The fresh-B orbit is
           the orbit of the root word under an idealised driver (hypotheses
           drv1 / drv2: the part left of the root returns the head after each
           excursion).  Under this hypothesis:
             halts <-> exists k, the abstract orbit hits Halt
           provided the abstract orbit never reaches a Gap (= no rule applies
           AND the oracle runs out of fuel / leaves in a wrong state).
   Part 5  executable checks: rule-only run from the real word X79 (59 visits),
           full AM run 5000 visits (hash equal to an independent exact Python
           simulation, tools_1RB0LF/red/coqam/xcheck.py), a known halting word
           detected by the explicit halting set at its exact halting visit. *)

Open Scope list.

(* ================================================================ *)
(* Part 1: abstract states and their encoding *)

Inductive ast : Type :=
| ALev (tb:bool) (x:lev) (t:ast)                     (* normal level, last-run parity tb, child type negb tb *)
| AP0O (o:bool) (m q s:nat) (t:ast)                  (* P0 level, O form, child type o *)
| AP0E (o:bool) (m q s:nat) (t:ast)                  (* P0 level, E form *)
| AW (i u:nat)                                       (* frontier W_i [1]^u *)
| AX (u:nat)                                         (* birth form FX13 *)
| AY (k u:nat)                                       (* new level, first pass *)
| AH (k n:nat) (t:ast)                               (* digestion stage H, stack [3]^n in front of t *)
| AQ (k y:nat) (t:ast)
| AC (k:nat) (W:list nat) (j n:nat) (t:ast)
| AP3O (k y:nat) (t:ast)
| AP3E (k y:nat) (t:ast)
| AP4O (b:bool) (k q y:nat) (t:ast)
| AP4E (b:bool) (k q y:nat) (t:ast)
| AP2rO (m q:nat) (t:ast)
| AP2rE (m q:nat) (t:ast)
| ASAO (o:bool) (m q s n:nat) (t:ast)                (* stage-A absorption *)
| ASAE (o:bool) (a q s n:nat) (t:ast)
| AP0AO (o:bool) (m b s n:nat) (t:ast)               (* P0 absorption *)
| AP0AE (o:bool) (a b s n:nat) (t:ast)
| APfx (w:list Sym) (tr:bool) (t:ast)                (* literal prefix, then a tail of type tr *)
| ARaw (w:list (nat*nat)) (u:nat).                   (* explicit RLE word, then 1^u 0^inf *)

(* [k]^n = (1^k 0)^n *)
Fixpoint rlel (w:list (nat*nat)) : list Sym :=
  match w with
  | [] => []
  | (k,n) :: w' => (List.repeat 1 k ++ [0])^^n ++ rlel w'
  end.

Fixpoint aenc (ta:bool) (a:ast) : side :=
  match a with
  | ALev tb x t => levG ta tb x (aenc (negb tb) t)
  | AP0O o m q s t => P0O ta o m q s (aenc o t)
  | AP0E o m q s t => P0E ta o m q s (aenc o t)
  | AW i u => FWl i *> [1]^^u *> const 0
  | AX u => FX13 *> [1]^^u *> const 0
  | AY k u => YOfg k u
  | AH k n t => Hform ta k (W3^^n *> aenc ta t)
  | AQ k y t => Qform ta k y (aenc ta t)
  | AC k W j n t => Cform ta k W j (W3^^n *> aenc ta t)
  | AP3O k y t => P3Of ta k y (aenc ta t)
  | AP3E k y t => P3Ef ta k y (aenc ta t)
  | AP4O b k q y t => P4Of ta b k q y (aenc ta t)
  | AP4E b k q y t => P4Ef ta b k q y (aenc ta t)
  | AP2rO m q t => P2rOf ta m q (aenc ta t)
  | AP2rE m q t => P2rEf ta m q (aenc ta t)
  | ASAO o m q s n t => SAO ta o m q s n (aenc ta t)
  | ASAE o a q s n t => SAE ta o a q s n (aenc ta t)
  | AP0AO o m b s n t => P0AO ta o m b s n (aenc ta t)
  | AP0AE o a b s n t => P0AE ta o a b s n (aenc ta t)
  | APfx w tr t => w *> aenc tr t
  | ARaw w u => rlel w *> [1]^^u *> const 0
  end.

(* root states: a normal root level (A type, last-run parity tb) over a tail,
   or one of the four intermediate words of the root II->I with an E,P2 child *)
Inductive aroot : Type :=
| RLev (tb:bool) (x:lev) (t:ast)
| ARII1 (q r0:nat) (tb':bool) (m q' r':nat) (t:ast)
| ARII2 (q r0:nat) (tb':bool) (m q' r':nat) (t:ast)
| ARII3 (q r0:nat) (tb':bool) (m q' r':nat) (t:ast)
| ARII4 (q r0:nat) (tb':bool) (m q' r':nat) (t:ast)
| RRaw (w:list Sym).                                (* explicit root word (after the exact oracle) *)

Definition renc (r:aroot) : side :=
  match r with
  | RLev tb x t => levG true tb x (aenc (negb tb) t)
  | ARII1 q r0 tb' m q' r' t => X1f q r0 (levG true tb' (LE2 m q' r') (aenc (negb tb') t))
  | ARII2 q r0 tb' m q' r' t => X2f q r0 (levG true tb' (LE2 m q' r') (aenc (negb tb') t))
  | ARII3 q r0 tb' m q' r' t => X3f q r0 true (body (LE2 m q' r') tb' (door3 *> aenc (negb tb') t))
  | ARII4 q r0 tb' m q' r' t => X4f q r0 true (body (LE2 m q' r') tb' (door3 *> aenc (negb tb') t))
  | RRaw w => w *> const 0
  end.

(* the literal Y2 rebuild prefix produced by the root II->I (Y2EP2 of the main file) *)
Definition lrl (tb:bool) (r:nat) : list Sym :=
  (if tb then [1;0] else []) ++ W2^^r ++ [1] ++ door3.

Definition y2l (m q' r':nat) (tb':bool) : list Sym :=
  W2^^(m+1) ++ [0;1;0;1;1;1;0;1;1;1;0;1;1;1;0] ++ [1;0] ++ W2^^q' ++ MID ++ lrl tb' r'.

Lemma lrl_eq tb r (X:side) : lrl tb r *> X = lastrun tb r (door3 *> X).
Proof. unfold lrl, lastrun. destruct tb; rewrite !Str_app_assoc; reflexivity. Qed.

Lemma y2l_eq m q' r' tb' (X:side) :
  Y2EP2 m q' (lastrun tb' r' (door3 *> X)) = Hform true 1 (W3^^0 *> (y2l m q' r' tb' *> X)).
Proof.
  rewrite Y2EP2_H. cbn [lpow]. unfold y2l. rewrite !Str_app_assoc, lrl_eq. reflexivity.
Qed.

(* ================================================================ *)
(* Part 2: abstract transitions and their simulation lemmas *)

Definition bndb (x:lev) : bool :=
  match x with LO2 0 _ _ => true | LOD 0 _ | LOD 1 _ => true | _ => false end.

Lemma bndb_okg x : bndb x = false -> okg [x].
Proof.
  destruct x as [a q s|m q s|m q r|[|m] q r|a s|m s|a s|[|[|m]] s]; cbn;
    intro H; first [ discriminate | lia | exact I ].
Qed.

Fixpoint astep (ta:bool) (a:ast) : option ast :=
  match a with
  | ALev tb x t =>
      if bndb x then None
      else if passes x then
        match astep (negb tb) t with Some t' => Some (ALev tb (vis1 x) t') | None => None end
      else Some (ALev tb (vis1 x) t)
  | AP0O o m q s t => match astep o t with Some t' => Some (AP0E o m q (s+1) t') | None => None end
  | AP0E o m 0 s t => None
  | AP0E o m (S q) s t => Some (AP0O o (1+m) q s t)
  | AW i u =>
      if ta then None else
      if 13 <? i then None else
      if u <? wmin i then None else
      if i =? 13 then Some (AX (u - wmin i + dm i)) else Some (AW (S i) (u - wmin i + dm i))
  | AX u => if ta then None else Some (AY 8 u)
  | AY k u => if ta then None else
      match u with S (S u') => Some (AP0E false 1 k 0 (AW 1 (1+u'))) | _ => None end
  | AH 0 _ _ => None
  | AH (S k) n t => Some (AH k (2+n) t)
  | AQ k (S (S y)) t => Some (AQ (k+3) y t)
  | AQ _ _ _ => None
  | AC k W (S (S j)) n t => Some (AC (k+1) W j (2+n) t)
  | AC _ _ _ _ _ => None
  | AP3O k y t => Some (AP3E (k+8) y t)
  | AP3E k y t => if y <? 6 then None else Some (AP3O k (y-6) t)
  | AP4O b k q y t => Some (AP4E b (k+1) (q+9) y t)
  | AP4E b k q y t => if y <? 8 then None else Some (AP4O b k q (y-8) t)
  | AP2rO m q t => Some (AP2rE (m+1) (q+6) t)
  | AP2rE m q t => if m <? 2 then None else Some (AP2rO (m-2) q t)
  | ASAO o m q s n t => if n <? 4 then None else Some (ASAE o (m+1) q (s+6) (n-4) t)
  | ASAE o a (S q) s n t => Some (ASAO o a q s n t)
  | ASAE _ _ 0 _ _ _ => None
  | AP0AO o m (S b) s n t => if n <? 4 then None else Some (AP0AE o (m+1) b (s+6) (n-4) t)
  | AP0AO _ _ 0 _ _ _ => None
  | AP0AE o a b s n t => Some (AP0AO o a b s n t)
  | APfx _ _ _ => None
  | ARaw _ _ => None
  end.

Lemma W3_add n (X:side) : W3^^(2+n) *> X = W3^^2 *> (W3^^n *> X).
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Lemma W3_add' n (X:side) : W3^^(S (S n)) *> X = W3^^2 *> (W3^^n *> X).
Proof. exact (W3_add n X). Qed.

Theorem astep_sound a : forall ta a', astep ta a = Some a' -> VisT ta (aenc ta a) (aenc ta a').
Proof.
  induction a as [tb x t IH|o m q s t IH|o m q s t IH|i u|u|k u
    |k n t IH|k y t IH|k W j n t IH|k y t IH|k y t IH|b k q y t IH|b k q y t IH
    |m q t IH|m q t IH|o m q s n t IH|o a q s n t IH|o m b s n t IH|o a b s n t IH
    |w tr t IH|w u];
    intros ta a' H; cbn [astep] in H.
  - (* normal level *)
    destruct (bndb x) eqn:Hb; [ discriminate | ].
    pose proof (bndb_okg x Hb) as Hok.
    destruct (passes x) eqn:Hp.
    + destruct (astep (negb tb) t) as [t'|] eqn:Ht; [ | discriminate ].
      injection H as <-. cbn [aenc].
      apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. exact (IH _ _ Ht).
    + injection H as <-. cbn [aenc].
      apply visit1G; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
  - destruct (astep o t) as [t'|] eqn:Ht; [ | discriminate ].
    injection H as <-. cbn [aenc]. apply P0O_visit. exact (IH _ _ Ht).
  - destruct q as [|q]; [ discriminate | ]. injection H as <-. cbn [aenc].
    exact (P0E_visit ta o m q s _).
  - destruct ta; [ discriminate | ].
    destruct (13 <? i) eqn:Hi; [ discriminate | ]. apply Nat.ltb_ge in Hi.
    destruct (u <? wmin i) eqn:Hu; [ discriminate | ]. apply Nat.ltb_ge in Hu.
    cbn [aenc VisT].
    replace u with (wmin i + (u - wmin i)) by lia.
    replace (wmin i + (u - wmin i) - wmin i) with (u - wmin i) by lia.
    destruct (i =? 13) eqn:E13.
    + apply Nat.eqb_eq in E13. subst i. injection H as <-. cbn [aenc].
      exact (front_visit_g 13 (u - wmin 13) Hi).
    + injection H as <-. cbn [aenc]. exact (front_visit_g i (u - wmin i) Hi).
  - destruct ta; [ discriminate | ]. injection H as <-. cbn [aenc VisT]. exact (vis_birth_g u).
  - destruct ta; [ discriminate | ].
    destruct u as [|[|u]]; try discriminate. injection H as <-. cbn [aenc VisT].
    exact (vis_first_g k u).
  - destruct k as [|k]; [ discriminate | ]. injection H as <-. cbn [aenc].
    rewrite (W3_add' n). exact (stepH ta k _).
  - destruct y as [|[|y]]; try discriminate. injection H as <-. cbn [aenc].
    exact (stepQ ta k y _).
  - destruct j as [|[|j]]; try discriminate. injection H as <-. cbn [aenc].
    rewrite (W3_add' n). exact (stepC ta k W j _).
  - injection H as <-. cbn [aenc]. exact (stepP3O ta k y _).
  - destruct (y <? 6) eqn:Hy; [ discriminate | ]. apply Nat.ltb_ge in Hy.
    injection H as <-. cbn [aenc].
    replace y with (6 + (y-6)) at 1 by lia. exact (stepP3E ta k (y-6) _).
  - injection H as <-. cbn [aenc]. exact (stepP4O ta b k q y _).
  - destruct (y <? 8) eqn:Hy; [ discriminate | ]. apply Nat.ltb_ge in Hy.
    injection H as <-. cbn [aenc].
    replace y with (8 + (y-8)) at 1 by lia. exact (stepP4E ta b k q (y-8) _).
  - injection H as <-. cbn [aenc]. exact (stepP2rO ta m q _).
  - destruct (m <? 2) eqn:Hm; [ discriminate | ]. apply Nat.ltb_ge in Hm.
    injection H as <-. cbn [aenc].
    replace m with (2 + (m-2)) at 1 by lia. exact (stepP2rE ta (m-2) q _).
  - destruct (n <? 4) eqn:Hn; [ discriminate | ]. apply Nat.ltb_ge in Hn.
    injection H as <-. cbn [aenc].
    replace n with (4 + (n-4)) at 1 by lia. exact (stageA_O ta o m q s (n-4) _).
  - destruct q as [|q]; [ discriminate | ]. injection H as <-. cbn [aenc].
    exact (stageA_E ta o a q s n _).
  - destruct b as [|b]; [ discriminate | ].
    destruct (n <? 4) eqn:Hn; [ discriminate | ]. apply Nat.ltb_ge in Hn.
    injection H as <-. cbn [aenc].
    replace n with (4 + (n-4)) at 1 by lia. exact (P0abs_O ta o m b s (n-4) _).
  - injection H as <-. cbn [aenc]. exact (P0abs_E ta o a b s n _).
  - discriminate.
  - discriminate.
Qed.

Definition rstep (r:aroot) : option aroot :=
  match r with
  | RLev tb x t =>
      if bndb x then
        match tb, x, t with
        | false, LO2 0 q (S r0), ALev tb' (LE2 m q' r') t' => Some (ARII1 q r0 tb' m q' r' t')
        | _, _, _ => None
        end
      else if passes x then
        match astep (negb tb) t with Some t' => Some (RLev tb (vis1 x) t') | None => None end
      else Some (RLev tb (vis1 x) t)
  | ARII1 q r0 tb' m q' r' t => Some (ARII2 q r0 tb' m q' r' t)
  | ARII2 q r0 tb' m q' r' t => Some (ARII3 q r0 tb' m q' r' t)
  | ARII3 q r0 tb' m q' r' t => Some (ARII4 q r0 tb' m q' r' t)
  | ARII4 q r0 tb' m q' r' t =>
      Some (RLev false (LE1 1 (q+5) r0) (AH 1 0 (APfx (y2l m q' r' tb') (negb tb') t)))
  | RRaw _ => None
  end.

Theorem rstep_sound r rr : rstep r = Some rr -> visitR (renc r) (renc rr).
Proof.
  destruct r as [tb x t|q r0 tb' m q' r1 t|q r0 tb' m q' r1 t|q r0 tb' m q' r1 t|q r0 tb' m q' r1 t|w];
    cbn [rstep]; intro H; [ | | | | | discriminate ].
  - destruct (bndb x) eqn:Hb.
    + destruct tb; [ discriminate | ].
      destruct x as [a q s|m q s|m q r|[|m] q [|r0]|a s|m s|a s|m s]; try discriminate.
      destruct t as [tb' y t'| | | | | | | | | | | | | | | | | | | |]; try discriminate.
      destruct y as [a q' s|m q' s|m q' r1|m q' r1|a s|m s|a s|m s]; try discriminate.
      injection H as <-. cbn [renc negb aenc]. exact (rII1 q r0 _).
    + pose proof (bndb_okg x Hb) as Hok.
      destruct (passes x) eqn:Hp.
      * destruct (astep (negb tb) t) as [t'|] eqn:Ht; [ | discriminate ].
        injection H as <-. cbn [renc].
        apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. exact (astep_sound _ _ _ Ht).
      * injection H as <-. cbn [renc].
        apply rootG; [ exact Hok | ]. unfold childc. rewrite Hp. reflexivity.
  - injection H as <-. cbn [renc]. apply rII2.
  - injection H as <-. cbn [renc]. unfold levG. cbn [isE]. apply rII3.
  - injection H as <-. cbn [renc]. apply rII4.
  - injection H as <-. cbn [renc negb aenc].
    destruct (rootII_EP2 q r0 tb' m q' r1 (aenc (negb tb') t)) as [_ [_ [_ [_ H5]]]].
    rewrite y2l_eq in H5. exact H5.
Qed.


(* ================================================================ *)
(* Part 3a: bounded symbolic simulator, copied verbatim from scratch_gwprec.v (Part 3) *)


From Coq Require Import List.
Import ListNotations.

Inductive seg := Cl (s:Sym) | Rn (s:Sym) (K:nat).   (* Rn s K = s^(K+t) *)

Fixpoint flat (t:nat) (xs:list seg) : list Sym :=
  match xs with
  | [] => []
  | Cl s :: xs => s :: flat t xs
  | Rn s K :: xs => [s]^^(K+t) ++ flat t xs
  end.

(* state, cells left of the head (nearest first), cells right, head side:
   R = head on the first right cell, L = head on the first left cell *)
Definition scfg : Type := (state * list seg * list seg * dir)%type.

Definition den (t:nat) (l:side) (c:scfg) : state*tape :=
  match c with
  | (q, Ls, Rs, R) => (flat t Ls *> l) {{q}}> (flat t Rs *> const 0)
  | (q, Ls, Rs, L) => (flat t Ls *> l) <{{q}} (flat t Rs *> const 0)
  end.

Definition qeqb (a b:state) : bool :=
  match a, b with
  | A,A | B,B | C,C | D,D | E,E | F,F => true
  | _,_ => false
  end.

Lemma qeqb_eq a b : qeqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Inductive sres := SCont (c:scfg) | SExit (q:state) (Rs:list seg) | SHalt | SFail.

Definition sstep (c:scfg) : sres :=
  match c with
  | (q, Ls, Rs, R) =>
    let '(h, Rs') := match Rs with [] => (Cl 0, []) | h :: Rs' => (h, Rs') end in
    match h with
    | Cl s =>
      match tm (q, s) with
      | None => SHalt
      | Some (s', R, q') => SCont (q', Cl s' :: Ls, Rs', R)
      | Some (s', L, q') => SCont (q', Ls, Cl s' :: Rs', L)
      end
    | Rn s K =>
      let peel := match K with O => SFail | S K' => SCont (q, Ls, Cl s :: Rn s K' :: Rs', R) end in
      match tm (q, s) with
      | Some (s', R, q') => if qeqb q' q then SCont (q, Rn s' K :: Ls, Rs', R) else peel
      | _ => peel
      end
    end
  | (q, Ls, Rs, L) =>
    match Ls with
    | [] => SExit q Rs
    | Cl s :: Ls' =>
      match tm (q, s) with
      | None => SHalt
      | Some (s', R, q') => SCont (q', Cl s' :: Ls', Rs, R)
      | Some (s', L, q') => SCont (q', Ls', Cl s' :: Rs, L)
      end
    | Rn s K :: Ls' =>
      let peel := match K with O => SFail | S K' => SCont (q, Cl s :: Rn s K' :: Ls', Rs, L) end in
      match tm (q, s) with
      | Some (s', L, q') => if qeqb q' q then SCont (q, Ls', Rn s' K :: Rs, L) else peel
      | _ => peel
      end
    end
  end.

Lemma pow_shift (a:Sym) n (l:side) : [a]^^n *> (a >> l) = a >> [a]^^n *> l.
Proof. induction n; cbn; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma sweepR q s s' : tm (q, s) = Some (s', R, q) ->
  forall n LL r, LL {{q}}> ([s]^^n *> r) -->* ([s']^^n *> LL) {{q}}> r.
Proof.
  intros H n. induction n; intros LL r; [apply evstep_refl | ].
  eapply evstep_step; [ exact (step_right H) | ]. cbn.
  pose proof (IHn (s' >> LL) r) as IH. rewrite pow_shift in IH. exact IH.
Qed.

Lemma sweepL q s s' : tm (q, s) = Some (s', L, q) ->
  forall n l r, ([s]^^n *> l) <{{q}} r -->* l <{{q}} ([s']^^n *> r).
Proof.
  intros H n. induction n; intros l r; [apply evstep_refl | ].
  eapply evstep_step; [ exact (step_left H) | ]. cbn.
  pose proof (IHn l (s' >> r)) as IH. rewrite pow_shift in IH. exact IH.
Qed.

Definition sstep_ok (t:nat) (l:side) (c:scfg) : Prop :=
  match sstep c with
  | SCont c' => den t l c -->* den t l c'
  | SExit q Rs => den t l c = l <{{q}} (flat t Rs *> const 0)
  | SHalt => halted tm (den t l c)
  | SFail => True
  end.

Lemma sstep_sound t l c : sstep_ok t l c.
Proof.
  destruct c as [[[q Ls] Rs] d]. unfold sstep_ok.
  destruct d.
  - (* head on the left list *)
    destruct Ls as [|[s|s K] Ls']; cbn [sstep]; [reflexivity | | ].
    + destruct (tm (q, s)) as [[[s' []] q']|] eqn:Ht; cbn.
      * apply evstep_one. exact (step_left Ht).
      * apply evstep_one. exact (step_right Ht).
      * exact Ht.
    + destruct (tm (q, s)) as [[[s' []] q']|] eqn:Ht.
      * destruct (qeqb q' q) eqn:Hq.
        -- apply qeqb_eq in Hq. subst q'. cbn.
           rewrite !Str_app_assoc. apply (sweepL q s s' Ht).
        -- destruct K; cbn; [exact I | apply evstep_refl].
      * destruct K; cbn; [exact I | apply evstep_refl].
      * destruct K; cbn; [exact I | apply evstep_refl].
  - (* head on the right list *)
    assert (HRs: exists h Rs', (match Rs with [] => (Cl 0, []) | h :: Rs' => (h, Rs') end) = (h, Rs')
              /\ flat t Rs *> const 0 = flat t (h :: Rs') *> const 0).
    { destruct Rs as [|h Rs']; [ exists (Cl 0), (@nil seg); split; [reflexivity | cbn; apply const_unfold]
                               | exists h, Rs'; split; reflexivity ]. }
    destruct HRs as [h [Rs' [E1 E2]]]. cbn [sstep]. rewrite E1. cbn [den]. rewrite E2.
    destruct h as [s|s K]; cbn [sstep].
    + destruct (tm (q, s)) as [[[s' []] q']|] eqn:Ht; cbn.
      * apply evstep_one. exact (step_left Ht).
      * apply evstep_one. exact (step_right Ht).
      * exact Ht.
    + destruct (tm (q, s)) as [[[s' []] q']|] eqn:Ht.
      * destruct K; cbn; [exact I | apply evstep_refl].
      * destruct (qeqb q' q) eqn:Hq.
        -- apply qeqb_eq in Hq. subst q'. cbn.
           rewrite !Str_app_assoc. apply (sweepR q s s' Ht).
        -- destruct K; cbn; [exact I | apply evstep_refl].
      * destruct K; cbn; [exact I | apply evstep_refl].
Qed.

Fixpoint srun (f:nat) (c:scfg) : sres :=
  match f with
  | O => SFail
  | S f => match sstep c with SCont c' => srun f c' | r => r end
  end.

Definition srun_ok (t:nat) (l:side) (c:scfg) (r:sres) : Prop :=
  match r with
  | SExit q Rs => den t l c -->* l <{{q}} (flat t Rs *> const 0)
  | SHalt => exists ch, den t l c -->* ch /\ halted tm ch
  | _ => True
  end.

Lemma srun_sound f : forall t l c, srun_ok t l c (srun f c).
Proof.
  induction f as [|f IH]; intros t l c; cbn; [exact I | ].
  pose proof (sstep_sound t l c) as H. unfold sstep_ok in H.
  destruct (sstep c) as [c'|q Rs| |]; cbn.
  - pose proof (IH t l c') as H'. unfold srun_ok in *.
    destruct (srun f c'); try exact I.
    + eapply evstep_trans; eauto.
    + destruct H' as [ch [H1 H2]]. exists ch. split; [eapply evstep_trans; eauto | exact H2].
  - rewrite H. apply evstep_refl.
  - exists (den t l c). split; [apply evstep_refl | exact H].
  - exact I.
Qed.

(* ================================================================ *)
(* Part 3b: the halting condition *)

Definition st (b:bool) : state := if b then A else B.

(* the typed visit of R (first excursion in st ta at door3 *> R) halts *)
Definition HaltV (ta:bool) (R:side) : Prop :=
  (forall l, halts tm (l {{st ta}}> door3 *> R)) \/
  exists M, (forall l, l {{st ta}}> door3 *> R -->* l <{{F}} M) /\
            (forall l, halts tm (l {{st (negb ta)}}> M)).

(* halting through a parent excursion that enters the child at R1 *)
Ltac hgo1 H :=
  lazymatch type of H with forall l, halts tm (l {{?X}}> ?R1) =>
  lazymatch goal with |- halts tm ?c =>
    let E := fresh "E" in
    assert (E: exists l', c -->* l' {{X}}> R1) by (eexists; es);
    let l' := fresh "l'" in destruct E as [l' E];
    exact (halts_evstep _ _ _ (H l') E) end end.

Ltac hgo2 H1 H2 :=
  lazymatch type of H2 with forall l, halts tm (l {{?Y}}> ?M) =>
  lazymatch goal with |- halts tm ?c =>
    let E := fresh "E" in
    assert (E: exists l', c -->* l' {{Y}}> M) by (eexists; es; follow H1; es);
    let l' := fresh "l'" in destruct E as [l' E];
    exact (halts_evstep _ _ _ (H2 l') E) end end.

Ltac hgo HV :=
  let H := fresh "H" in let M := fresh "M" in let H1 := fresh "H1" in let H2 := fresh "H2" in
  destruct HV as [H|[M [H1 H2]]]; cbn [st negb] in *;
  [ hgo1 H | hgo2 H1 H2 ].

Lemma hlev ta tb x R : passes x = true -> HaltV (negb tb) R -> HaltV ta (levG ta tb x R).
Proof.
  intros Hp HV. unfold HaltV in HV. revert HV. unfold levG.
  generalize (door3 *> R) as R1. intros R1 HV.
  destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s]; try discriminate;
    destruct ta, tb; cbn [isE body lastrun negb] in *.
  all: first
    [ (right; eexists; split;
        [ intros l; apply progress_evstep; exact (local_exc l _ false)
        | intros l; cbn [st negb]; unfold door1; cbn [DEL]; hgo HV ])
    | (left; intros l; cbn [st]; unfold door3; cbn [DEL]; hgo HV) ].
Qed.

Lemma hP0O ta o m q s X : HaltV o X -> HaltV ta (P0O ta o m q s X).
Proof.
  intros HV. unfold HaltV in HV. revert HV. unfold P0O, lr0.
  generalize (door3 *> X) as R1. intros R1 HV.
  destruct ta, o; cbn [negb] in *.
  all: first
    [ (right; eexists; split;
        [ intros l; apply progress_evstep; cbn [DEL st]; unfold door3; exact (excE_B2 l _)
        | intros l; cbn [st negb]; hgo HV ])
    | (left; intros l; cbn [st]; unfold door3; cbn [DEL]; hgo HV) ].
Qed.

(* the final raw item: bounded concrete simulation of the typed visit *)
From Coq Require Import NArith.
Definition hfuel : nat := Eval vm_compute in N.to_nat 20000%N.

Definition hvis (ta:bool) (w:list Sym) : bool :=
  match srun hfuel (st ta, [], List.map Cl (door3 ++ w), R) with
  | SHalt => true
  | SExit q Rs =>
      if qeqb q F then
        match srun hfuel (st (negb ta), [], Rs, R) with SHalt => true | _ => false end
      else false
  | _ => false
  end.

Lemma flat_Cl' t xs : flat t (List.map Cl xs) = xs.
Proof. induction xs; cbn; [reflexivity | rewrite IHxs; reflexivity]. Qed.

Lemma hvis_sound ta w : hvis ta w = true -> HaltV ta (w *> const 0).
Proof.
  unfold hvis. intro H.
  pose proof (srun_sound hfuel 0 (const 0) (st ta, [], List.map Cl (door3 ++ w), R)) as S0.
  destruct (srun hfuel (st ta, [], List.map Cl (door3 ++ w), R)) as [c|q Rs| |] eqn:E; try discriminate.
  - destruct (qeqb q F) eqn:Hq; [ | discriminate ]. apply qeqb_eq in Hq. subst q.
    right. exists (flat 0 Rs *> const 0). split.
    + intros l. pose proof (srun_sound hfuel 0 l (st ta, [], List.map Cl (door3 ++ w), R)) as S1.
      rewrite E in S1. cbn [srun_ok den flat] in S1. rewrite flat_Cl' in S1.
      rewrite Str_app_assoc in S1. exact S1.
    + intros l. pose proof (srun_sound hfuel 0 l (st (negb ta), [], Rs, R)) as S2.
      destruct (srun hfuel (st (negb ta), [], Rs, R)); try discriminate.
      cbn [srun_ok den flat] in S2. destruct S2 as [ch [S2 S3]].
      exact (halts_evstep _ _ _ (halted_halts _ _ S3) S2).
  - left. intros l. pose proof (srun_sound hfuel 0 l (st ta, [], List.map Cl (door3 ++ w), R)) as S1.
    rewrite E in S1. cbn [srun_ok den flat] in S1. rewrite flat_Cl', Str_app_assoc in S1.
    destruct S1 as [ch [S1 S2]]. exact (halts_evstep _ _ _ (halted_halts _ _ S2) S1).
Qed.

(* the explicit halting set: the pass chain of the visit (passing normal levels
   and P0 levels in O form) ends at a raw final item whose visit halts *)
Fixpoint ahalt (ta:bool) (a:ast) : bool :=
  match a with
  | ALev tb x t => passes x && ahalt (negb tb) t
  | AP0O o _ _ _ t => ahalt o t
  | ARaw w u => hvis ta (rlel w ++ [1]^^u)
  | APfx w _ (ARaw [] 0) => hvis ta w
  | _ => false
  end.

Theorem ahalt_sound a : forall ta, ahalt ta a = true -> HaltV ta (aenc ta a).
Proof.
  induction a; intros ta H; cbn [ahalt] in H; try discriminate.
  - apply andb_prop in H. destruct H as [Hp Ht]. cbn [aenc].
    apply hlev; [ exact Hp | exact (IHa _ Ht) ].
  - cbn [aenc]. apply hP0O. exact (IHa _ H).
  - destruct a; try discriminate. destruct w0; try discriminate. destruct u; try discriminate.
    cbn [aenc rlel lpow]. exact (hvis_sound _ _ H).
  - cbn [aenc]. rewrite <- Str_app_assoc. exact (hvis_sound _ _ H).
Qed.

(* root: the A update excursion enters the child *)
Lemma hroot_A tb x R : passes x = true -> HaltV (negb tb) R ->
  forall l, halts tm (l {{A}}> [0] *> DEL false (isE x) *> body x tb (door3 *> R)).
Proof.
  intros Hp HV. unfold HaltV in HV. revert HV.
  generalize (door3 *> R) as R1. intros R1 HV l.
  destruct x as [a q s|m q s|m q r|m q r|a s|m s|a s|m s]; try discriminate;
    destruct tb; cbn [isE body lastrun negb DEL] in *; hgo HV.
Qed.

Definition rhalt (r:aroot) : bool :=
  match r with RLev tb x t => passes x && ahalt (negb tb) t | _ => false end.

(* the driver returns the head after the first (local) root excursion *)
Theorem rhalt_sound r l :
  rhalt r = true ->
  (forall M, exists l', l <{{F}} M -->* l' {{A}}> M) ->
  halts tm (l {{B}}> RD0 *> renc r).
Proof.
  destruct r as [tb x t| | | | |]; cbn [rhalt]; intros H Hd; try discriminate.
  apply andb_prop in H. destruct H as [Hp Ht].
  cbn [renc]. unfold levG.
  destruct (Hd ([0] *> DEL false (isE x) *> body x tb (door3 *> aenc (negb tb) t))) as [l' Hl].
  pose proof (hroot_A tb x _ Hp (ahalt_sound _ _ Ht) l') as HA.
  apply (halts_evstep _ _ _ HA).
  eapply evstep_trans; [ apply progress_evstep, rloc | exact Hl ].
Qed.

(* ================================================================ *)
(* Part 3c: flattening (every abstract word is a finite list followed by 0^inf)
   and the exact oracle for visits without a rule. *)

Definition lrs (tb:bool) (s:nat) : list Sym := (if tb then [1;0] else []) ++ W2^^s ++ [1].
Definition lrol (o:bool) (s:nat) : list Sym := (if o then [1;0] else []) ++ W2^^s.

Definition bodyl (x:lev) (tb:bool) : list Sym :=
  match x with
  | LE1 a q s => W2^^(1+a) ++ [0] ++ [1;0] ++ W2^^(1+q) ++ MID2 ++ lrs tb s
  | LO1 m q s => [1;0] ++ W2^^m ++ [0] ++ [1;0] ++ W2^^(1+q) ++ MID2 ++ lrs tb s
  | LE2 m q r' => [1;0] ++ W2^^(2+m) ++ MID ++ [1;0] ++ W2^^q ++ MID ++ lrs tb r'
  | LO2 m q r' => W2^^(2+m) ++ MID ++ [1;0] ++ W2^^q ++ MID ++ lrs tb r'
  | LE1x a s => W2^^(1+a) ++ [0] ++ [1;0] ++ MID2 ++ lrs tb s
  | LO1x m s => [1;0] ++ W2^^m ++ [0] ++ [1;0] ++ MID2 ++ lrs tb s
  | LED a s => W2^^(1+a) ++ DEG ++ lrs tb s
  | LOD m s => [1;0] ++ W2^^m ++ DEG ++ lrs tb s
  end.

Lemma body_l x tb (r:side) : body x tb r = bodyl x tb *> r.
Proof.
  destruct x, tb; cbn [body bodyl lastrun]; unfold lrs; rewrite ?Str_app_assoc; reflexivity.
Qed.

Definition levGl (ta tb:bool) (x:lev) : list Sym := DEL ta (isE x) ++ bodyl x tb ++ door3.

Lemma levG_l ta tb x (R:side) : levG ta tb x R = levGl ta tb x *> R.
Proof. unfold levG, levGl. rewrite body_l, !Str_app_assoc. reflexivity. Qed.

Fixpoint Wll (W:list nat) : list Sym :=
  match W with [] => [] | w :: W' => [0;1;0] ++ W2^^w ++ Wll W' end.

Lemma Wl_l W (r:side) : Wl W r = Wll W *> r.
Proof. induction W as [|w W IH]; cbn [Wl Wll]; [ reflexivity | rewrite IH, !Str_app_assoc; reflexivity ]. Qed.

Definition P0Ol ta o m q s : list Sym := DEL ta false ++ [1;0] ++ W2^^m ++ [0] ++ W2^^(3+q) ++ [0] ++ lrs o s ++ door3.
Definition P0El ta o m q s : list Sym := DEL ta true ++ W2^^(2+m) ++ [0] ++ W2^^(2+q) ++ [0] ++ lrs o s ++ door3.
Definition YOl k u : list Sym := DELBO ++ [1;0] ++ W2 ++ [0] ++ W2^^(3+k) ++ [0] ++ W2 ++ FW0 ++ [1]^^u.
Definition Hl (ta:bool) k : list Sym := (if ta then [0;1;0] else MID) ++ W2^^k ++ [0;1;0].
Definition Ql (ta:bool) k y : list Sym := (if ta then [0;1;0] else MID) ++ W2^^k ++ W3^^(1+y).
Definition CFl (ta:bool) k W j : list Sym :=
  (if ta then [0] ++ W2^^(1+k) else MID ++ [1;0] ++ W2^^k) ++ Wll W ++ [0] ++ W2^^(3+j) ++ [0;1;0].
Definition P3Ol ta k y : list Sym := DEL ta false ++ W2^^k ++ W3^^(7+y).
Definition P3El ta k y : list Sym := DEL ta true ++ [1;0] ++ W2^^k ++ W3^^(1+y).
Definition Q4l (b:bool) q : list Sym := (if b then [1;0] else []) ++ W2^^q.
Definition P4Ol ta b k q y : list Sym := DEL ta false ++ [1;0] ++ W2^^k ++ [0] ++ Q4l b q ++ W3^^(9+y).
Definition P4El ta b k q y : list Sym := DEL ta true ++ W2^^(1+k) ++ [0] ++ Q4l b q ++ W3^^(1+y).
Definition P2rOl ta m q : list Sym := DEL ta false ++ W2^^(2+m) ++ MID ++ [1;0]^^(1+q).
Definition P2rEl ta m q : list Sym := DEL ta true ++ [1;0] ++ W2^^m ++ MID ++ [1;0]^^(1+q).
Definition SAOl ta o m q s n : list Sym := DEL ta false ++ [1;0] ++ W2^^m ++ [0] ++ [1;0] ++ W2^^(2+q) ++ MID2 ++ lrol o s ++ W3^^n.
Definition SAEl ta o a q s n : list Sym := DEL ta true ++ W2^^(1+a) ++ [0] ++ [1;0] ++ W2^^(1+q) ++ MID2 ++ lrol o s ++ W3^^n.
Definition P0AOl ta o m b s n : list Sym := DEL ta false ++ [1;0] ++ W2^^m ++ [0] ++ W2^^(2+b) ++ [0] ++ lrol o s ++ W3^^n.
Definition P0AEl ta o a b s n : list Sym := DEL ta true ++ W2^^(1+a) ++ [0] ++ W2^^(2+b) ++ [0] ++ lrol o s ++ W3^^n.

Fixpoint aflat (ta:bool) (a:ast) : list Sym :=
  match a with
  | ALev tb x t => levGl ta tb x ++ aflat (negb tb) t
  | AP0O o m q s t => P0Ol ta o m q s ++ aflat o t
  | AP0E o m q s t => P0El ta o m q s ++ aflat o t
  | AW i u => FWl i ++ [1]^^u
  | AX u => FX13 ++ [1]^^u
  | AY k u => YOl k u
  | AH k n t => Hl ta k ++ W3^^n ++ aflat ta t
  | AQ k y t => Ql ta k y ++ aflat ta t
  | AC k W j n t => CFl ta k W j ++ W3^^n ++ aflat ta t
  | AP3O k y t => P3Ol ta k y ++ aflat ta t
  | AP3E k y t => P3El ta k y ++ aflat ta t
  | AP4O b k q y t => P4Ol ta b k q y ++ aflat ta t
  | AP4E b k q y t => P4El ta b k q y ++ aflat ta t
  | AP2rO m q t => P2rOl ta m q ++ aflat ta t
  | AP2rE m q t => P2rEl ta m q ++ aflat ta t
  | ASAO o m q s n t => SAOl ta o m q s n ++ aflat ta t
  | ASAE o a q s n t => SAEl ta o a q s n ++ aflat ta t
  | AP0AO o m b s n t => P0AOl ta o m b s n ++ aflat ta t
  | AP0AE o a b s n t => P0AEl ta o a b s n ++ aflat ta t
  | APfx w tr t => w ++ aflat tr t
  | ARaw w u => rlel w ++ [1]^^u
  end.

Ltac flt := rewrite ?Str_app_assoc; reflexivity.

Theorem aflat_sound a : forall ta, aenc ta a = aflat ta a *> const 0.
Proof.
  induction a; intros ta; cbn [aenc aflat]; rewrite ?IHa.
  - rewrite levG_l. flt.
  - unfold P0O, P0Ol, lr0, lrs. destruct o; flt.
  - unfold P0E, P0El, lr0, lrs. destruct o; flt.
  - flt.
  - flt.
  - unfold YOfg, YOl. flt.
  - unfold Hform, Hl. destruct ta; flt.
  - unfold Qform, Ql. destruct ta; flt.
  - unfold Cform, CFl, Cin. destruct ta; rewrite Wl_l; flt.
  - unfold P3Of, P3Ol. flt.
  - unfold P3Ef, P3El. flt.
  - unfold P4Of, P4Ol, Q4, Q4l. destruct b; flt.
  - unfold P4Ef, P4El, Q4, Q4l. destruct b; flt.
  - unfold P2rOf, P2rOl. flt.
  - unfold P2rEf, P2rEl. flt.
  - unfold SAO, SAOl, lro, lrol. destruct o; flt.
  - unfold SAE, SAEl, lro, lrol. destruct o; flt.
  - unfold P0AO, P0AOl, lro, lrol. destruct o; flt.
  - unfold P0AE, P0AEl, lro, lrol. destruct o; flt.
  - flt.
  - flt.
Qed.

Definition X1l q r0 : list Sym := DEL true true ++ [1;0] ++ W2^^1 ++ MID ++ [1;0] ++ W2^^(q+3) ++ MID ++ W2^^(1+r0) ++ [1] ++ door3.
Definition X2l q r0 : list Sym := DEL true false ++ W2^^1 ++ MID ++ [1;0] ++ W2^^(q+3) ++ MID ++ W2^^(1+r0) ++ [1] ++ door3.
Definition X3l q r0 : list Sym := DEL true true ++ W2^^1 ++ [0] ++ [1;0] ++ W2^^(q+7) ++ [0] ++ [1;0] ++ W2^^(r0+2) ++ YE.
Definition X4l q r0 : list Sym := DEL true false ++ [1;0] ++ [0] ++ [1;0] ++ W2^^(q+7) ++ [0] ++ [1;0] ++ W2^^(r0+2) ++ YE.

Definition rflat (r:aroot) : list Sym :=
  match r with
  | RLev tb x t => levGl true tb x ++ aflat (negb tb) t
  | ARII1 q r0 tb' m q' r' t => X1l q r0 ++ levGl true tb' (LE2 m q' r') ++ aflat (negb tb') t
  | ARII2 q r0 tb' m q' r' t => X2l q r0 ++ levGl true tb' (LE2 m q' r') ++ aflat (negb tb') t
  | ARII3 q r0 tb' m q' r' t => X3l q r0 ++ bodyl (LE2 m q' r') tb' ++ door3 ++ aflat (negb tb') t
  | ARII4 q r0 tb' m q' r' t => X4l q r0 ++ bodyl (LE2 m q' r') tb' ++ door3 ++ aflat (negb tb') t
  | RRaw w => w
  end.

Theorem rflat_sound r : renc r = rflat r *> const 0.
Proof.
  destruct r; cbn [renc rflat]; rewrite ?aflat_sound.
  - rewrite levG_l. flt.
  - unfold X1f, X1l. rewrite levG_l. flt.
  - unfold X2f, X2l. rewrite levG_l. flt.
  - unfold X3f, X3l. cbn [Yd]. rewrite body_l. flt.
  - unfold X4f, X4l. cbn [Yd]. rewrite body_l. flt.
  - reflexivity.
Qed.

(* resumable bounded run: SCont c = fuel exhausted at c *)
Fixpoint srunc (f:nat) (c:scfg) : sres :=
  match f with
  | O => SCont c
  | S f => match sstep c with SCont c' => srunc f c' | r => r end
  end.

Definition srunc_ok (t:nat) (l:side) (c:scfg) (r:sres) : Prop :=
  match r with
  | SCont c' => den t l c -->* den t l c'
  | SExit q Rs => den t l c -->* l <{{q}} (flat t Rs *> const 0)
  | SHalt => exists ch, den t l c -->* ch /\ halted tm ch
  | SFail => True
  end.

Lemma srunc_sound f : forall t l c, srunc_ok t l c (srunc f c).
Proof.
  induction f as [|f IH]; intros t l c; cbn [srunc]; [ apply evstep_refl | ].
  pose proof (sstep_sound t l c) as H. unfold sstep_ok in H.
  destruct (sstep c) as [c'|q Rs| |]; cbn [srunc_ok].
  - pose proof (IH t l c') as H'. unfold srunc_ok in *.
    destruct (srunc f c'); try exact I.
    + eapply evstep_trans; eauto.
    + eapply evstep_trans; eauto.
    + destruct H' as [ch [H1 H2]]. exists ch. split; [eapply evstep_trans; eauto | exact H2].
  - rewrite H. apply evstep_refl.
  - exists (den t l c). split; [apply evstep_refl | exact H].
  - exact I.
Qed.

Fixpoint srunk (k f:nat) (c:scfg) : sres :=
  match k with
  | O => SCont c
  | S k => match srunc f c with SCont c' => srunk k f c' | r => r end
  end.

Lemma srunk_sound k f : forall t l c, srunc_ok t l c (srunk k f c).
Proof.
  induction k as [|k IH]; intros t l c; cbn [srunk]; [ apply evstep_refl | ].
  pose proof (srunc_sound f t l c) as H.
  destruct (srunc f c) as [c'|q Rs| |]; cbn [srunc_ok] in H |- *; try exact H.
  pose proof (IH t l c') as H'. unfold srunc_ok in *.
  destruct (srunk k f c'); try exact I.
  - eapply evstep_trans; eauto.
  - eapply evstep_trans; eauto.
  - destruct H' as [ch [H1 H2]]. exists ch. split; [eapply evstep_trans; eauto | exact H2].
Qed.

(* oracle budget: 50 x 20000 steps per excursion *)
Definition orun (c:scfg) : sres := srunk 50 hfuel c.

Inductive ores : Type := ONext (w:list Sym) | OHalt | OFail.

(* the exact root visit of an explicit word: B excursion at RD0, A excursion,
   next word = result without its leading [0] *)
Definition orac (w:list Sym) : ores :=
  match orun (B, [], List.map Cl (RD0 ++ w), R) with
  | SHalt => OHalt
  | SExit q Rs =>
      if qeqb q F then
        match orun (A, [], Rs, R) with
        | SHalt => OHalt
        | SExit q' Rs' =>
            if qeqb q' F then
              match flat 0 Rs' with
              | S0 :: w' => ONext w'
              | [] => ONext []
              | _ => OFail
              end
            else OFail
        | _ => OFail
        end
      else OFail
  | _ => OFail
  end.

Lemma den0 q Rs (l:side) : den 0 l (q, [], Rs, R) = l {{q}}> (flat 0 Rs *> const 0).
Proof. reflexivity. Qed.

Theorem orac_next w w' : orac w = ONext w' -> visitR (w *> const 0) (w' *> const 0).
Proof.
  unfold orac. intro H.
  pose proof (fun l => srunk_sound 50 hfuel 0 l (B, [], List.map Cl (RD0 ++ w), R)) as S1.
  fold (orun (B, [], List.map Cl (RD0 ++ w), R)) in S1.
  destruct (orun (B, [], List.map Cl (RD0 ++ w), R)) as [|q Rs| |]; try discriminate.
  destruct (qeqb q F) eqn:Hq; [ | discriminate ]. apply qeqb_eq in Hq. subst q.
  pose proof (fun l => srunk_sound 50 hfuel 0 l (A, [], Rs, R)) as S2.
  fold (orun (A, [], Rs, R)) in S2.
  destruct (orun (A, [], Rs, R)) as [|q' Rs'| |]; try discriminate.
  destruct (qeqb q' F) eqn:Hq'; [ | discriminate ]. apply qeqb_eq in Hq'. subst q'.
  exists (flat 0 Rs *> const 0). split.
  - intros l. specialize (S1 l). cbn [srunc_ok] in S1. rewrite den0, flat_Cl', Str_app_assoc in S1.
    apply evstep_progress; [ exact S1 | intro E; inversion E ].
  - intros l. specialize (S2 l). cbn [srunc_ok] in S2. rewrite den0 in S2.
    assert (E: flat 0 Rs' *> const 0 = [0] *> (w' *> const 0)).
    { destruct (flat 0 Rs') as [|[] w1]; try discriminate.
      - injection H as <-. cbn. apply const_unfold.
      - injection H as <-. reflexivity. }
    rewrite E in S2. apply evstep_progress; [ exact S2 | intro E2; inversion E2 ].
Qed.

Theorem orac_halt w l :
  orac w = OHalt ->
  (forall M, exists l', l <{{F}} M -->* l' {{A}}> M) ->
  halts tm (l {{B}}> RD0 *> (w *> const 0)).
Proof.
  unfold orac. intros H Hd.
  pose proof (srunk_sound 50 hfuel 0 l (B, [], List.map Cl (RD0 ++ w), R)) as S1.
  fold (orun (B, [], List.map Cl (RD0 ++ w), R)) in S1.
  destruct (orun (B, [], List.map Cl (RD0 ++ w), R)) as [|q Rs| |]; try discriminate.
  - destruct (qeqb q F) eqn:Hq; [ | discriminate ]. apply qeqb_eq in Hq. subst q.
    cbn [srunc_ok] in S1. rewrite den0, flat_Cl', Str_app_assoc in S1.
    destruct (Hd (flat 0 Rs *> const 0)) as [l' Hl].
    pose proof (srunk_sound 50 hfuel 0 l' (A, [], Rs, R)) as S2.
    fold (orun (A, [], Rs, R)) in S2.
    destruct (orun (A, [], Rs, R)) as [|q' Rs'| |]; try discriminate.
    + destruct (qeqb q' F); [ | discriminate ].
      destruct (flat 0 Rs') as [|[] w1]; discriminate.
    + cbn [srunc_ok] in S2. rewrite den0 in S2. destruct S2 as [ch [S2 S3]].
      apply (halts_evstep _ _ _ (halted_halts _ _ S3)).
      eapply evstep_trans; [ exact S1 | ]. eapply evstep_trans; [ exact Hl | exact S2 ].
  - cbn [srunc_ok] in S1. rewrite den0, flat_Cl', Str_app_assoc in S1.
    destruct S1 as [ch [S1 S2]]. exact (halts_evstep _ _ _ (halted_halts _ _ S2) S1).
Qed.

(* ================================================================ *)
(* Part 3d: re-parse (renormalisation) of an explicit word into the abstract
   grammar.  The parser is a heuristic; it is never trusted: reparse keeps its
   result only if flattening it gives back the word exactly (rflat check). *)

Definition symeqb (a b:Sym) : bool :=
  match a, b with S0, S0 | S1, S1 => true | _, _ => false end.

Fixpoint lsymeqb (u v:list Sym) : bool :=
  match u, v with
  | [], [] => true
  | a :: u', b :: v' => symeqb a b && lsymeqb u' v'
  | _, _ => false
  end.

Lemma lsymeqb_eq u : forall v, lsymeqb u v = true -> u = v.
Proof.
  induction u as [|a u IH]; intros [|b v] H; cbn in H; try discriminate; [ reflexivity | ].
  apply andb_prop in H. destruct H as [H1 H2].
  destruct a, b; cbn in H1; try discriminate; f_equal; auto.
Qed.

Fixpoint strip (p w:list Sym) : option (list Sym) :=
  match p, w with
  | [], _ => Some w
  | a :: p', b :: w' => if symeqb a b then strip p' w' else None
  | _, _ => None
  end.

(* number of leading 1 0 pairs *)
Fixpoint c10 (w:list Sym) : nat * list Sym :=
  match w with
  | S1 :: S0 :: w' => let (n, r) := c10 w' in (S n, r)
  | _ => (0%nat, w)
  end.

Definition allones (w:list Sym) : option nat :=
  if forallb (fun b => symeqb b S1) w then Some (length w) else None.

(* last run + door3: n pairs = 2s + tb + 4 *)
Definition plast (w:list Sym) : option (bool * nat * list Sym) :=
  let (n, r) := c10 w in
  if n <? 4 then None else
  let tb := Nat.odd n in Some (tb, Nat.div2 (n - 4 - (if tb then 1 else 0)), r).

Inductive pitem := PL (x:lev) (tb:bool) | PO (o:bool) (m q s:nat) | PE (o:bool) (m q s:nat).

Definition obind {X Y} (o:option X) (f:X -> option Y) : option Y :=
  match o with Some x => f x | None => None end.

(* one item of type ta at the front of w *)
Definition pitem1 (ta:bool) (w:list Sym) : option (pitem * list Sym) :=
  match strip (DEL ta true) w with
  | Some w1 =>
    let (n1, w2) := c10 w1 in
    if Nat.odd n1 then
      (* LE2 *)
      obind (strip MID w2) (fun w3 => let (n2, w4) := c10 w3 in
      obind (strip MID w4) (fun w5 => obind (plast w5) (fun '(tb, s, w6) =>
        Some (PL (LE2 (Nat.div2 (n1 - 5)) (Nat.div2 n2) s) tb, w6))))
    else
      match strip DEG w2 with
      | Some w3 => obind (plast w3) (fun '(tb, s, w4) => Some (PL (LED (Nat.div2 (n1 - 2)) s) tb, w4))
      | None =>
        obind (strip [0] w2) (fun w3 => let (n2, w4) := c10 w3 in
        if Nat.odd n2 then
          obind (strip MID2 w4) (fun w5 => obind (plast w5) (fun '(tb, s, w6) =>
            if n2 =? 1 then Some (PL (LE1x (Nat.div2 (n1 - 2)) s) tb, w6)
            else Some (PL (LE1 (Nat.div2 (n1 - 2)) (Nat.div2 (n2 - 3)) s) tb, w6)))
        else
          obind (strip [0] w4) (fun w5 => obind (plast w5) (fun '(tb, s, w6) =>
            Some (PE tb (Nat.div2 (n1 - 4)) (Nat.div2 (n2 - 4)) s, w6))))
      end
  | None =>
    obind (strip (DEL ta false) w) (fun w1 =>
    let (n1, w2) := c10 w1 in
    if Nat.odd n1 then
      match strip DEG w2 with
      | Some w3 => obind (plast w3) (fun '(tb, s, w4) => Some (PL (LOD (Nat.div2 n1) s) tb, w4))
      | None =>
        obind (strip [0] w2) (fun w3 => let (n2, w4) := c10 w3 in
        if Nat.odd n2 then
          obind (strip MID2 w4) (fun w5 => obind (plast w5) (fun '(tb, s, w6) =>
            if n2 =? 1 then Some (PL (LO1x (Nat.div2 n1) s) tb, w6)
            else Some (PL (LO1 (Nat.div2 n1) (Nat.div2 (n2 - 3)) s) tb, w6)))
        else
          obind (strip [0] w4) (fun w5 => obind (plast w5) (fun '(tb, s, w6) =>
            Some (PO tb (Nat.div2 n1) (Nat.div2 (n2 - 6)) s, w6))))
      end
    else
      obind (strip MID w2) (fun w3 => let (n2, w4) := c10 w3 in
      obind (strip MID w4) (fun w5 => obind (plast w5) (fun '(tb, s, w6) =>
        Some (PL (LO2 (Nat.div2 (n1 - 4)) (Nat.div2 n2) s) tb, w6)))))
  end.

(* frontier W_i [1]^u (B type) *)
Fixpoint pfront (i:nat) (w:list Sym) : option ast :=
  match i with
  | O => obind (strip (FWl 0) w) (fun r => obind (allones r) (fun u => Some (AW 0 u)))
  | S i' =>
    match obind (strip (FWl i) w) (fun r => obind (allones r) (fun u => Some (AW i u))) with
    | Some a => Some a
    | None => pfront i' w
    end
  end.

Definition junk (ta:bool) (w:list Sym) : ast := APfx w ta (ARaw [] 0).

Fixpoint ptail (f:nat) (ta:bool) (w:list Sym) : ast :=
  match f with
  | O => junk ta w
  | S f =>
    match pitem1 ta w with
    | Some (PL x tb, r) => ALev tb x (ptail f (negb tb) r)
    | Some (PO o m q s, r) => AP0O o m q s (ptail f o r)
    | Some (PE o m q s, r) => AP0E o m q s (ptail f o r)
    | None =>
      match (if ta then None else
             match obind (strip FX13 w) allones with Some u => Some (AX u) | None => pfront 13 w end) with
      | Some a => a
      | None => junk ta w
      end
    end
  end.

Definition rparse (w:list Sym) : aroot :=
  match pitem1 true w with
  | Some (PL x tb, r) => RLev tb x (ptail (length r) (negb tb) r)
  | _ => RRaw w
  end.

Definition reparse (w:list Sym) : aroot :=
  let a := rparse w in if lsymeqb (rflat a) w then a else RRaw w.

Theorem reparse_sound w : renc (reparse w) = w *> const 0.
Proof.
  unfold reparse. destruct (lsymeqb (rflat (rparse w)) w) eqn:E.
  - apply lsymeqb_eq in E. rewrite rflat_sound, E. reflexivity.
  - reflexivity.
Qed.

(* ================================================================ *)
(* Part 4: the abstract orbit, the driver hypothesis and the reduction *)

Inductive ares : Type := ANext (r:aroot) | AHalt | AGap.

(* one abstract root visit: Halt if the explicit halting set is hit,
   otherwise the rule-computed successor, Gap if no rule applies *)
Definition rres (r:aroot) : ares :=
  if rhalt r then AHalt else
  match rstep r with
  | Some r' => ANext r'
  | None => match orac (rflat r) with ONext w' => ANext (reparse w') | OHalt => AHalt | OFail => AGap end
  end.

Fixpoint aorb (k:nat) (r:aroot) : ares :=
  match k with
  | O => rres r
  | S k => match rres r with ANext r' => aorb k r' | x => x end
  end.

Definition NoGap (r:aroot) : Prop := forall k, aorb k r <> AGap.

Section Driver.
(* D n / D' n: the tape left of the root word before the first / second
   excursion of root visit n.  The driver (the part of the machine left of
   the root) returns the head to the root word after each excursion and
   prepends 0101 between visits (the fresh-B orbit convention of visitR). *)
Variables D D' : nat -> side.
Hypothesis drv1 : forall n M, D n <{{F}} M -->* D' n {{A}}> M.
Hypothesis drv2 : forall n Y, D' n <{{F}} [0] *> Y -->* D (S n) {{B}}> RD0 *> Y.

Definition Cf (i:nat * aroot) : state * tape := D (fst i) {{B}}> RD0 *> renc (snd i).

Lemma visitR_drv n X Y : visitR X Y ->
  D n {{B}}> RD0 *> X -->+ D (S n) {{B}}> RD0 *> Y.
Proof.
  intros [M [H1 H2]].
  eapply progress_evstep_trans; [ exact (H1 (D n)) | ].
  eapply evstep_trans; [ apply drv1 | ].
  eapply evstep_trans; [ apply progress_evstep, (H2 (D' n)) | apply drv2 ].
Qed.

Lemma Cf_next n r r' : rres r = ANext r' -> Cf (n, r) -->+ Cf (S n, r').
Proof.
  unfold rres. destruct (rhalt r); [ discriminate | ].
  destruct (rstep r) as [r1|] eqn:E.
  - intros H. injection H as <-.
    unfold Cf. cbn [fst snd].
    exact (visitR_drv n _ _ (rstep_sound _ _ E)).
  - destruct (orac (rflat r)) as [w'| |] eqn:Eo; try discriminate.
    intros H. injection H as <-. unfold Cf. cbn [fst snd].
    apply visitR_drv. rewrite rflat_sound, reparse_sound. exact (orac_next _ _ Eo).
Qed.

Lemma Cf_halt n r : rres r = AHalt -> halts tm (Cf (n, r)).
Proof.
  unfold rres. destruct (rhalt r) eqn:Hh.
  - intros _. unfold Cf. cbn [fst snd]. apply (rhalt_sound r (D n) Hh).
    intros M. exists (D' n). apply drv1.
  - destruct (rstep r); [ discriminate | ].
    destruct (orac (rflat r)) eqn:Eo; try discriminate. intros _.
    unfold Cf. cbn [fst snd]. rewrite rflat_sound.
    apply (orac_halt _ (D n) Eo). intros M. exists (D' n). apply drv1.
Qed.

(* abstract halting implies TM halting (no hypothesis on gaps) *)
Theorem abs_halt_sound k : forall n r, aorb k r = AHalt -> halts tm (Cf (n, r)).
Proof.
  induction k as [|k IH]; intros n r H; cbn [aorb] in H.
  - exact (Cf_halt n r H).
  - destruct (rres r) as [r'| |] eqn:E; try discriminate.
    + eapply halts_evstep; [ exact (IH (S n) r' H) | apply progress_evstep, Cf_next, E ].
    + exact (Cf_halt n r E).
Qed.

(* an abstract orbit that never halts and never gaps is simulated forever *)
Theorem abs_nonhalt n r :
  (forall k, aorb k r <> AHalt /\ aorb k r <> AGap) -> ~ halts tm (Cf (n, r)).
Proof.
  intros H.
  apply progress_nonhalt_cond with (C := Cf)
    (P := fun i => forall k, aorb k (snd i) <> AHalt /\ aorb k (snd i) <> AGap).
  - intros [n0 r0] Hi. cbn [snd] in Hi.
    destruct (rres r0) as [r1| |] eqn:E.
    + exists (S n0, r1). split; [ exact (Cf_next n0 r0 r1 E) | ].
      intros k. cbn [snd]. specialize (Hi (S k)). cbn [aorb] in Hi. rewrite E in Hi. exact Hi.
    + exfalso. destruct (Hi 0%nat) as [H1 _]. cbn [aorb] in H1. contradiction.
    + exfalso. destruct (Hi 0%nat) as [_ H1]. cbn [aorb] in H1. contradiction.
  - exact H.
Qed.

Definition fstep (i:nat * aroot) : option (nat * aroot) :=
  match rres (snd i) with ANext r' => Some (S (fst i), r') | _ => None end.

Lemma iter_aorb i : NoGap (snd i) -> iter_halts fstep i -> exists k, aorb k (snd i) = AHalt.
Proof.
  intros Hg I. induction I as [[n r] E | [n r] y E I IH]; unfold fstep in E; cbn [fst snd] in *.
  - exists 0%nat. cbn [aorb]. specialize (Hg 0%nat). cbn [aorb] in Hg.
    destruct (rres r); [ discriminate | reflexivity | contradiction ].
  - destruct (rres r) as [r'| |] eqn:Er; try discriminate. injection E as <-.
    cbn [snd] in IH. destruct IH as [k Hk].
    + intros k. specialize (Hg (S k)). cbn [aorb] in Hg. rewrite Er in Hg. exact Hg.
    + exists (S k). cbn [aorb]. rewrite Er. exact Hk.
Qed.

(* THE REDUCTION (fresh-B driven orbit): if the abstract orbit never meets a
   gap, the driven TM configuration halts iff the abstract orbit hits the
   explicit halting set. *)
Theorem reduction n r : NoGap r -> (halts tm (Cf (n, r)) <-> exists k, aorb k r = AHalt).
Proof.
  intros Hg. split.
  - intros Hh.
    assert (Hs: forall i, NoGap (snd i) ->
      match fstep i with
      | Some i' => Cf i -->+ Cf i' /\ NoGap (snd i')
      | None => halts tm (Cf i)
      end).
    { intros [n0 r0] H0. unfold fstep. cbn [fst snd] in *.
      destruct (rres r0) as [r1| |] eqn:E.
      - split; [ exact (Cf_next n0 r0 r1 E) | ].
        intros k. specialize (H0 (S k)). cbn [aorb] in H0. rewrite E in H0. exact H0.
      - exact (Cf_halt n0 r0 E).
      - exfalso. apply (H0 0%nat). cbn [aorb]. exact E. }
    assert (Hi: iter_halts fstep (n, r)).
    { exact (proj1 (halts_iff tm (nat * aroot) (n, r) fstep Cf (fun i => NoGap (snd i)) Hs Hg) Hh). }
    exact (iter_aorb (n, r) Hg Hi).
  - intros [k Hk]. exact (abs_halt_sound k n r Hk).
Qed.

End Driver.

(* the real fresh-B orbit word after 79 visits (start4 of the main file) *)
Definition r79 : aroot := RLev false (LE1 24 1 21) (AP0E false 1 20 0 (AW 1 1)).

Lemma r79_enc : renc r79 = X79.
Proof. rewrite X79_eq. reflexivity. Qed.

(* executable run of the abstract machine: number of visits and the outcome *)
Fixpoint arun (f n:nat) (r:aroot) : nat * ares :=
  match f with
  | O => (n, ANext r)
  | S f => match rres r with ANext r' => arun f (S n) r' | x => (n, x) end
  end.

Definition whash (w:list Sym) : N :=
  fold_left (fun h (b:Sym) => N.modulo (h * 3 + match b with S0 => 1 | S1 => 2 end) 1000000007) w 0%N.

Definition summ (x:nat * ares) : nat * N * N :=
  match x with
  | (n, ANext r) => (n, N.of_nat (length (rflat r)), whash (rflat r))
  | (n, AHalt) => (n, 1%N, 0%N)
  | (n, AGap) => (n, 0%N, 0%N)
  end.

(* rule-only orbit from r79: first gap after 59 visits (root II->I with a P0 child) *)
Fixpoint rrun (f n:nat) (r:aroot) : nat * aroot :=
  match f with O => (n, r) | S f => match rstep r with Some r' => rrun f (S n) r' | None => (n, r) end end.
Eval vm_compute in (rrun 5000 0 r79).
Eval vm_compute in (summ (arun 1000 0 r79)).
Eval vm_compute in (summ (arun 5000 0 r79)).
Eval vm_compute in (N.of_nat (length (rflat r79)), whash (rflat r79)).

(* statistics: (rule visits, oracle visits re-parsed into the grammar, oracle visits left raw) *)
Definition isRaw (r:aroot) : bool := match r with RRaw _ => true | _ => false end.
Fixpoint astats (f:nat) (r:aroot) (a b c:N) : N * N * N * bool :=
  match f with
  | O => (a, b, c, isRaw r)
  | S f =>
    if rhalt r then (a, b, c, false) else
    match rstep r with
    | Some r' => astats f r' (a+1)%N b c
    | None =>
      match orac (rflat r) with
      | ONext w' => let r' := reparse w' in
                    if isRaw r' then astats f r' a b (c+1)%N else astats f r' a (b+1)%N c
      | _ => (a, b, c, false)
      end
    end
  end.
Eval vm_compute in (astats 5000 r79 0 0 0).

(* a known halting fin-family word (F_OP0_11_279_93_h4_288_78_41_10_5_5_2, root word
   after RD0; exact simulation halts in visit 1113, second excursion) *)
Definition hw1 : list Sym := [0;0;1;0;1;1;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;1;1;0;1;0;0;1;0;1;1;1;0;1;0;1;0;1;0;1;0;1;0;0;1;0;1;0;1;0;1;0;1;0;0;0;1;0;1;1].
Fixpoint hrun (f n:nat) (r:aroot) : nat * bool * bool :=
  (* visits before the halt, halt found by the explicit set (rhalt), halt found *)
  match f with
  | O => (n, false, false)
  | S f => if rhalt r then (n, true, true) else
           match rres r with ANext r' => hrun f (S n) r' | AHalt => (n, false, true) | AGap => (n, false, false) end
  end.
Eval vm_compute in (hrun 3000 0 (reparse hw1)).

Lemma hw1_abs : aorb 1112 (reparse hw1) = AHalt.
Proof. vm_compute. reflexivity. Qed.

(* hence, for every driver, the driven configuration of hw1 halts *)
Corollary hw1_halts D D' n :
  (forall n M, D n <{{F}} M -->* D' n {{A}}> M) ->
  (forall n Y, D' n <{{F}} [0] *> Y -->* D (S n) {{B}}> RD0 *> Y) ->
  halts tm (D n {{B}}> RD0 *> (hw1 *> const 0)).
Proof.
  intros H1 H2. rewrite <- reparse_sound.
  exact (abs_halt_sound D D' H1 H2 1112 n (reparse hw1) hw1_abs).
Qed.


End TM_1RB0LF.

Print Assumptions TM_1RB0LF.P2_run.
Print Assumptions TM_1RB0LF.G1_run.
Print Assumptions TM_1RB0LF.G2_run.
Print Assumptions TM_1RB0LF.S3_run.
Print Assumptions TM_1RB0LF.S4_run.
Print Assumptions TM_1RB0LF.S5_run.
Print Assumptions TM_1RB0LF.S6_run.
Print Assumptions TM_1RB0LF.S7_run.
Print Assumptions TM_1RB0LF.excE_A1.
Print Assumptions TM_1RB0LF.excE_A2.
Print Assumptions TM_1RB0LF.excE_B1.
Print Assumptions TM_1RB0LF.excE_B2.
Print Assumptions TM_1RB0LF.excP2_A_o.
Print Assumptions TM_1RB0LF.excP2_A_e.
Print Assumptions TM_1RB0LF.excP2_B_o.
Print Assumptions TM_1RB0LF.excP2_B_e.
Print Assumptions TM_1RB0LF.excP1_A.
Print Assumptions TM_1RB0LF.excP1_B.
Print Assumptions TM_1RB0LF.visit_spec.
Print Assumptions TM_1RB0LF.L1_group.
Print Assumptions TM_1RB0LF.L1_run.
Print Assumptions TM_1RB0LF.excX_A.
Print Assumptions TM_1RB0LF.excX_B.
Print Assumptions TM_1RB0LF.excD_A.
Print Assumptions TM_1RB0LF.excD_B.
Print Assumptions TM_1RB0LF.fixE.
Print Assumptions TM_1RB0LF.fixO.
Print Assumptions TM_1RB0LF.L1_EO_gen.
Print Assumptions TM_1RB0LF.L1_OP2_E.
Print Assumptions TM_1RB0LF.L1_OPD_E_P2.
Print Assumptions TM_1RB0LF.L1_OP1_gen.
Print Assumptions TM_1RB0LF.L1_OP1.
Print Assumptions TM_1RB0LF.L1_OP1_cfg.
Print Assumptions TM_1RB0LF.L1x_group_gen.
Print Assumptions TM_1RB0LF.L1x_group.
Print Assumptions TM_1RB0LF.LkEO_A1.
Print Assumptions TM_1RB0LF.LkEO_A2.
Print Assumptions TM_1RB0LF.LkEO_B1.
Print Assumptions TM_1RB0LF.LkEO_B2.
Print Assumptions TM_1RB0LF.LkEO_visit.
Print Assumptions TM_1RB0LF.r8_A_upd.
Print Assumptions TM_1RB0LF.r8_B_upd.
Print Assumptions TM_1RB0LF.r8_A_loc.
Print Assumptions TM_1RB0LF.r8_B_loc.
Print Assumptions TM_1RB0LF.r8_visit.
Print Assumptions TM_1RB0LF.r8_run.
Print Assumptions TM_1RB0LF.r8_run_ok.
Print Assumptions TM_1RB0LF.rule9_A1.
Print Assumptions TM_1RB0LF.rule9_A2.
Print Assumptions TM_1RB0LF.rule9_B1.
Print Assumptions TM_1RB0LF.rule9_B2.
Print Assumptions TM_1RB0LF.rule9_visit.
Print Assumptions TM_1RB0LF.rule10_A.
Print Assumptions TM_1RB0LF.rule10_B.
Print Assumptions TM_1RB0LF.rule10_enc_A.
Print Assumptions TM_1RB0LF.rule10_enc_B.
Print Assumptions TM_1RB0LF.rule11_A.
Print Assumptions TM_1RB0LF.rule11_B.
Print Assumptions TM_1RB0LF.rule11_list.
Print Assumptions TM_1RB0LF.rule12_step.
Print Assumptions TM_1RB0LF.rule12_run.
Print Assumptions TM_1RB0LF.L1_phaseII_run.
Print Assumptions TM_1RB0LF.L1_phaseII_step.
Print Assumptions TM_1RB0LF.R14_E.
Print Assumptions TM_1RB0LF.R14_O.
Print Assumptions TM_1RB0LF.R14_excE1.
Print Assumptions TM_1RB0LF.gw_A_000.
Print Assumptions TM_1RB0LF.gw_A_010.
Print Assumptions TM_1RB0LF.gw_A_100.
Print Assumptions TM_1RB0LF.gw_A_110.
Print Assumptions TM_1RB0LF.gw_B_000.
Print Assumptions TM_1RB0LF.gw_B_001.
Print Assumptions TM_1RB0LF.gw_B_010.
Print Assumptions TM_1RB0LF.gw_B_011.
Print Assumptions TM_1RB0LF.gw_B_100.
Print Assumptions TM_1RB0LF.gw_B_101.
Print Assumptions TM_1RB0LF.gw_B_110.
Print Assumptions TM_1RB0LF.gw_B_111.
Print Assumptions TM_1RB0LF.gw_C_000.
Print Assumptions TM_1RB0LF.gw_C_001.
Print Assumptions TM_1RB0LF.gw_C_010.
Print Assumptions TM_1RB0LF.gw_C_100.
Print Assumptions TM_1RB0LF.gw_C_101.
Print Assumptions TM_1RB0LF.gw_D_000.
Print Assumptions TM_1RB0LF.gw_D_001.
Print Assumptions TM_1RB0LF.gw_D_010.
Print Assumptions TM_1RB0LF.gw_D_011.
Print Assumptions TM_1RB0LF.gw_D_100.
Print Assumptions TM_1RB0LF.gw_D_101.
Print Assumptions TM_1RB0LF.gw_D_110.
Print Assumptions TM_1RB0LF.gw_D_111.
Print Assumptions TM_1RB0LF.gw_F_000.
Print Assumptions TM_1RB0LF.gw_F_001.
Print Assumptions TM_1RB0LF.gw_F_011.
Print Assumptions TM_1RB0LF.gw_F_100.
Print Assumptions TM_1RB0LF.gw_F_101.
Print Assumptions TM_1RB0LF.gw_F_111.
Print Assumptions TM_1RB0LF.HB_EP2.
Print Assumptions TM_1RB0LF.HB_EP1.
Print Assumptions TM_1RB0LF.HA_OP2.
Print Assumptions TM_1RB0LF.HA_OP1.
Print Assumptions TM_1RB0LF.HB_O.
Print Assumptions TM_1RB0LF.R14_EP2.
Print Assumptions TM_1RB0LF.R14_OP2.
Print Assumptions TM_1RB0LF.R14_EP1.
Print Assumptions TM_1RB0LF.R14_OP1.
Print Assumptions TM_1RB0LF.D0A_A.
Print Assumptions TM_1RB0LF.D0B_A.
Print Assumptions TM_1RB0LF.D2B_EP1.
Print Assumptions TM_1RB0LF.D2B_EP2.
Print Assumptions TM_1RB0LF.PA_v0B.
Print Assumptions TM_1RB0LF.PA_v2B_E.
Print Assumptions TM_1RB0LF.PA_v2B_O.
Print Assumptions TM_1RB0LF.CB_E0b.
Print Assumptions TM_1RB0LF.CB_EP2_2a.
Print Assumptions TM_1RB0LF.CB_EP2_2b.
Print Assumptions TM_1RB0LF.CB_OP1_0b.
Print Assumptions TM_1RB0LF.G1E.
Print Assumptions TM_1RB0LF.G2E.
Print Assumptions TM_1RB0LF.G1O.
Print Assumptions TM_1RB0LF.G2O.
Print Assumptions TM_1RB0LF.wrapA.
Print Assumptions TM_1RB0LF.CB_EP1_2a.
Print Assumptions TM_1RB0LF.CB_EP1_2b.
Print Assumptions TM_1RB0LF.CB_OP2_0b.
Print Assumptions TM_1RB0LF.PIIA_v0.
Print Assumptions TM_1RB0LF.PIIA_v1.
Print Assumptions TM_1RB0LF.PIIA_v2E.
Print Assumptions TM_1RB0LF.PIIA_v2O.
Print Assumptions TM_1RB0LF.PIIA_EP2.
Print Assumptions TM_1RB0LF.PIIA_EP1.
Print Assumptions TM_1RB0LF.PIIA_OP1.
Print Assumptions TM_1RB0LF.shift10.
Print Assumptions TM_1RB0LF.lastrun_cut9.
Print Assumptions TM_1RB0LF.PIIA_OP2.
Print Assumptions TM_1RB0LF.PIIA_OP2_gE.
Print Assumptions TM_1RB0LF.PIIA_OP2_gO.
Print Assumptions TM_1RB0LF.DB_EP1_1a.
Print Assumptions TM_1RB0LF.DB_EP1_1b.
Print Assumptions TM_1RB0LF.DB_EP1_2a.
Print Assumptions TM_1RB0LF.DB_EP1_2b.
Print Assumptions TM_1RB0LF.excP1_A00.
Print Assumptions TM_1RB0LF.DigB_EP1_pass1.
Print Assumptions TM_1RB0LF.DigB_EP1_pass2.
Print Assumptions TM_1RB0LF.locA.
Print Assumptions TM_1RB0LF.rot01.
Print Assumptions TM_1RB0LF.passR.
Print Assumptions TM_1RB0LF.passL.
Print Assumptions TM_1RB0LF.Wl_head.
Print Assumptions TM_1RB0LF.passRW.
Print Assumptions TM_1RB0LF.passLW.
Print Assumptions TM_1RB0LF.digH_upd1.
Print Assumptions TM_1RB0LF.digH_upd3.
Print Assumptions TM_1RB0LF.digH_A.
Print Assumptions TM_1RB0LF.digH_B.
Print Assumptions TM_1RB0LF.digQ_upd1.
Print Assumptions TM_1RB0LF.digQ_upd3.
Print Assumptions TM_1RB0LF.digQ_A.
Print Assumptions TM_1RB0LF.digQ_B.
Print Assumptions TM_1RB0LF.digC_upd1.
Print Assumptions TM_1RB0LF.digC_upd3.
Print Assumptions TM_1RB0LF.digC_upd1_0.
Print Assumptions TM_1RB0LF.digC_upd3_0.
Print Assumptions TM_1RB0LF.digC_A.
Print Assumptions TM_1RB0LF.digC_A0.
Print Assumptions TM_1RB0LF.digC_B.
Print Assumptions TM_1RB0LF.digC_B0.
Print Assumptions TM_1RB0LF.digE_A.
Print Assumptions TM_1RB0LF.digE_B.
Print Assumptions TM_1RB0LF.digP3O_upd1.
Print Assumptions TM_1RB0LF.digP3O_upd3.
Print Assumptions TM_1RB0LF.digP3O_A.
Print Assumptions TM_1RB0LF.digP3O_B.
Print Assumptions TM_1RB0LF.digP4O_upd1.
Print Assumptions TM_1RB0LF.digP4O_upd3.
Print Assumptions TM_1RB0LF.digP4O_A.
Print Assumptions TM_1RB0LF.digP4O_B.
Print Assumptions TM_1RB0LF.digP2rO_upd1.
Print Assumptions TM_1RB0LF.digP2rO_upd3.
Print Assumptions TM_1RB0LF.digP2rO_A.
Print Assumptions TM_1RB0LF.digP2rO_B.
Print Assumptions TM_1RB0LF.mkA.
Print Assumptions TM_1RB0LF.mkA0.
Print Assumptions TM_1RB0LF.mkB.
Print Assumptions TM_1RB0LF.mkB0.
Print Assumptions TM_1RB0LF.digC4_upd.
Print Assumptions TM_1RB0LF.digC4_upd0.
Print Assumptions TM_1RB0LF.digC2W_upd.
Print Assumptions TM_1RB0LF.digC2W_upd0.
Print Assumptions TM_1RB0LF.digC0W_upd.
Print Assumptions TM_1RB0LF.digC0W_upd0.
Print Assumptions TM_1RB0LF.digC4_A.
Print Assumptions TM_1RB0LF.digC4_A0.
Print Assumptions TM_1RB0LF.digC4_B.
Print Assumptions TM_1RB0LF.digC4_B0.
Print Assumptions TM_1RB0LF.digC2W_A.
Print Assumptions TM_1RB0LF.digC2W_A0.
Print Assumptions TM_1RB0LF.digC2W_B.
Print Assumptions TM_1RB0LF.digC2W_B0.
Print Assumptions TM_1RB0LF.digC0W_A.
Print Assumptions TM_1RB0LF.digC0W_A0.
Print Assumptions TM_1RB0LF.digC0W_B.
Print Assumptions TM_1RB0LF.digC0W_B0.
Print Assumptions TM_1RB0LF.digC2h_upd.
Print Assumptions TM_1RB0LF.digC0h_upd.
Print Assumptions TM_1RB0LF.digC2h_A.
Print Assumptions TM_1RB0LF.digC2h_B.
Print Assumptions TM_1RB0LF.digC0h_A.
Print Assumptions TM_1RB0LF.digC0h_B.
Print Assumptions TM_1RB0LF.excP0_B_e.
Print Assumptions TM_1RB0LF.excP0_B_o.
Print Assumptions TM_1RB0LF.excP0_A_e.
Print Assumptions TM_1RB0LF.excP0_A_o.
Print Assumptions TM_1RB0LF.fr_OPD_B.
Print Assumptions TM_1RB0LF.fr_II_I_B.
Print Assumptions TM_1RB0LF.fr_birthB2_B.
Print Assumptions TM_1RB0LF.front_visit.
Print Assumptions TM_1RB0LF.vis_O.
Print Assumptions TM_1RB0LF.vis_E.
Print Assumptions TM_1RB0LF.frontier_orbit.
Print Assumptions TM_1RB0LF.vis_first.
Print Assumptions TM_1RB0LF.vis_O_gen.
Print Assumptions TM_1RB0LF.vis_E_gen.
Print Assumptions TM_1RB0LF.lift.
Print Assumptions TM_1RB0LF.vis_birthE.
Print Assumptions TM_1RB0LF.newlevel_orbit.
Print Assumptions TM_1RB0LF.birth_cycle.
Print Assumptions TM_1RB0LF.fx_0.
Print Assumptions TM_1RB0LF.fx_1.
Print Assumptions TM_1RB0LF.fx_2.
Print Assumptions TM_1RB0LF.fx_3.
Print Assumptions TM_1RB0LF.fx_4.
Print Assumptions TM_1RB0LF.fx_5.
Print Assumptions TM_1RB0LF.fx_6.
Print Assumptions TM_1RB0LF.fx_7.
Print Assumptions TM_1RB0LF.fx_8.
Print Assumptions TM_1RB0LF.fx_9.
Print Assumptions TM_1RB0LF.fx_10.
Print Assumptions TM_1RB0LF.fx_11.
Print Assumptions TM_1RB0LF.fx_12.
Print Assumptions TM_1RB0LF.fx_13.
Print Assumptions TM_1RB0LF.fx_14.
Print Assumptions TM_1RB0LF.fx_15.
Print Assumptions TM_1RB0LF.fx_16.
Print Assumptions TM_1RB0LF.fx_17.
Print Assumptions TM_1RB0LF.fx_18.
Print Assumptions TM_1RB0LF.fx_19.
Print Assumptions TM_1RB0LF.fx_20.
Print Assumptions TM_1RB0LF.fx_21.
Print Assumptions TM_1RB0LF.fx_22.
Print Assumptions TM_1RB0LF.fx_23.
Print Assumptions TM_1RB0LF.fx_24.
Print Assumptions TM_1RB0LF.fx_25.
Print Assumptions TM_1RB0LF.fx_26.
Print Assumptions TM_1RB0LF.fx_27.
Print Assumptions TM_1RB0LF.fx_28.
Print Assumptions TM_1RB0LF.fx_29.
Print Assumptions TM_1RB0LF.fx_30.
Print Assumptions TM_1RB0LF.fx_31.
Print Assumptions TM_1RB0LF.fx_32.
Print Assumptions TM_1RB0LF.fx_33.
Print Assumptions TM_1RB0LF.fx_34.
Print Assumptions TM_1RB0LF.fx_35.
Print Assumptions TM_1RB0LF.fx_36.
Print Assumptions TM_1RB0LF.fx_37.
Print Assumptions TM_1RB0LF.fx_38.
Print Assumptions TM_1RB0LF.fx_39.
Print Assumptions TM_1RB0LF.fx_40.
Print Assumptions TM_1RB0LF.fx_41.
Print Assumptions TM_1RB0LF.fx_42.
Print Assumptions TM_1RB0LF.fx_43.
Print Assumptions TM_1RB0LF.fx_44.
Print Assumptions TM_1RB0LF.fx_45.
Print Assumptions TM_1RB0LF.fx_46.
Print Assumptions TM_1RB0LF.fx_47.
Print Assumptions TM_1RB0LF.fx_48.
Print Assumptions TM_1RB0LF.fx_49.
Print Assumptions TM_1RB0LF.fx_50.
Print Assumptions TM_1RB0LF.fx_51.
Print Assumptions TM_1RB0LF.fx_52.
Print Assumptions TM_1RB0LF.fx_53.
Print Assumptions TM_1RB0LF.fx_54.
Print Assumptions TM_1RB0LF.fx_55.
Print Assumptions TM_1RB0LF.fx_56.
Print Assumptions TM_1RB0LF.fx_57.
Print Assumptions TM_1RB0LF.fx_58.
Print Assumptions TM_1RB0LF.fx_59.
Print Assumptions TM_1RB0LF.fx_60.
Print Assumptions TM_1RB0LF.fx_61.
Print Assumptions TM_1RB0LF.fx_62.
Print Assumptions TM_1RB0LF.fx_63.
Print Assumptions TM_1RB0LF.fx_64.
Print Assumptions TM_1RB0LF.fx_65.
Print Assumptions TM_1RB0LF.fx_66.
Print Assumptions TM_1RB0LF.fx_67.
Print Assumptions TM_1RB0LF.fx_68.
Print Assumptions TM_1RB0LF.fx_69.
Print Assumptions TM_1RB0LF.fx_70.
Print Assumptions TM_1RB0LF.fx_71.
Print Assumptions TM_1RB0LF.fx_72.
Print Assumptions TM_1RB0LF.fx_73.
Print Assumptions TM_1RB0LF.fx_74.
Print Assumptions TM_1RB0LF.fx_75.
Print Assumptions TM_1RB0LF.fx_76.
Print Assumptions TM_1RB0LF.fx_77.
Print Assumptions TM_1RB0LF.fx_78.
Print Assumptions TM_1RB0LF.fx_79.
Print Assumptions TM_1RB0LF.fx_80.
Print Assumptions TM_1RB0LF.fx_81.
Print Assumptions TM_1RB0LF.fx_82.
Print Assumptions TM_1RB0LF.fx_83.
Print Assumptions TM_1RB0LF.fx_84.
Print Assumptions TM_1RB0LF.fx_85.
Print Assumptions TM_1RB0LF.fx_86.
Print Assumptions TM_1RB0LF.fx_87.
Print Assumptions TM_1RB0LF.fx_88.
Print Assumptions TM_1RB0LF.fx_89.
Print Assumptions TM_1RB0LF.fx_90.
Print Assumptions TM_1RB0LF.fx_91.
Print Assumptions TM_1RB0LF.fx_92.
Print Assumptions TM_1RB0LF.fx_93.
Print Assumptions TM_1RB0LF.fx_94.
Print Assumptions TM_1RB0LF.fx_95.
Print Assumptions TM_1RB0LF.fx_96.
Print Assumptions TM_1RB0LF.fx_97.
Print Assumptions TM_1RB0LF.fx_98.
Print Assumptions TM_1RB0LF.fx_99.
Print Assumptions TM_1RB0LF.fx_100.
Print Assumptions TM_1RB0LF.fx_101.
Print Assumptions TM_1RB0LF.fx_102.
Print Assumptions TM_1RB0LF.fx_103.
Print Assumptions TM_1RB0LF.fx_104.
Print Assumptions TM_1RB0LF.fx_105.
Print Assumptions TM_1RB0LF.fx_106.
Print Assumptions TM_1RB0LF.fx_107.
Print Assumptions TM_1RB0LF.fx_108.
Print Assumptions TM_1RB0LF.fx_109.
Print Assumptions TM_1RB0LF.fx_110.
Print Assumptions TM_1RB0LF.fx_111.
Print Assumptions TM_1RB0LF.fx_112.
Print Assumptions TM_1RB0LF.fx_113.
Print Assumptions TM_1RB0LF.fx_114.
Print Assumptions TM_1RB0LF.fx_115.
Print Assumptions TM_1RB0LF.fx_116.
Print Assumptions TM_1RB0LF.fx_117.
Print Assumptions TM_1RB0LF.fx_118.
Print Assumptions TM_1RB0LF.fx_119.
Print Assumptions TM_1RB0LF.fx_120.
Print Assumptions TM_1RB0LF.fx_121.
Print Assumptions TM_1RB0LF.fx_122.
Print Assumptions TM_1RB0LF.fx_123.
Print Assumptions TM_1RB0LF.fx_124.
Print Assumptions TM_1RB0LF.fx_125.
Print Assumptions TM_1RB0LF.fx_126.
Print Assumptions TM_1RB0LF.fx_127.
Print Assumptions TM_1RB0LF.fx_128.
Print Assumptions TM_1RB0LF.fx_129.
Print Assumptions TM_1RB0LF.fx_130.
Print Assumptions TM_1RB0LF.fx_131.
Print Assumptions TM_1RB0LF.fx_132.
Print Assumptions TM_1RB0LF.fx_133.
Print Assumptions TM_1RB0LF.fx_134.
Print Assumptions TM_1RB0LF.fx_135.
Print Assumptions TM_1RB0LF.fx_136.
Print Assumptions TM_1RB0LF.fx_137.
Print Assumptions TM_1RB0LF.fx_138.
Print Assumptions TM_1RB0LF.fx_139.
Print Assumptions TM_1RB0LF.fx_140.
Print Assumptions TM_1RB0LF.fx_141.
Print Assumptions TM_1RB0LF.fx_142.
Print Assumptions TM_1RB0LF.fx_143.
Print Assumptions TM_1RB0LF.fx_144.
Print Assumptions TM_1RB0LF.fx_145.
Print Assumptions TM_1RB0LF.fx_146.
Print Assumptions TM_1RB0LF.fx_147.
Print Assumptions TM_1RB0LF.fx_148.
Print Assumptions TM_1RB0LF.fx_149.
Print Assumptions TM_1RB0LF.fx_150.
Print Assumptions TM_1RB0LF.fx_151.
Print Assumptions TM_1RB0LF.fx_152.
Print Assumptions TM_1RB0LF.fx_153.
Print Assumptions TM_1RB0LF.fx_154.
Print Assumptions TM_1RB0LF.fx_155.
Print Assumptions TM_1RB0LF.fx_156.
Print Assumptions TM_1RB0LF.fx_157.
Print Assumptions TM_1RB0LF.fx_158.
Print Assumptions TM_1RB0LF.fx_159.
Print Assumptions TM_1RB0LF.fx_160.
Print Assumptions TM_1RB0LF.fx_161.
Print Assumptions TM_1RB0LF.fx_162.
Print Assumptions TM_1RB0LF.fx_163.
Print Assumptions TM_1RB0LF.fx_164.
Print Assumptions TM_1RB0LF.fx_165.
Print Assumptions TM_1RB0LF.fx_166.
Print Assumptions TM_1RB0LF.fx_167.
Print Assumptions TM_1RB0LF.fx_168.
Print Assumptions TM_1RB0LF.fx_169.
Print Assumptions TM_1RB0LF.fx_170.
Print Assumptions TM_1RB0LF.fx_171.
Print Assumptions TM_1RB0LF.fx_172.
Print Assumptions TM_1RB0LF.fx_173.
Print Assumptions TM_1RB0LF.fx_174.
Print Assumptions TM_1RB0LF.fx_175.
Print Assumptions TM_1RB0LF.fx_176.
Print Assumptions TM_1RB0LF.fx_177.
Print Assumptions TM_1RB0LF.fx_178.
Print Assumptions TM_1RB0LF.fx_179.
Print Assumptions TM_1RB0LF.fx_180.
Print Assumptions TM_1RB0LF.fx_181.
Print Assumptions TM_1RB0LF.fx_182.
Print Assumptions TM_1RB0LF.fx_183.
Print Assumptions TM_1RB0LF.fx_184.
Print Assumptions TM_1RB0LF.fx_185.
Print Assumptions TM_1RB0LF.fx_186.
Print Assumptions TM_1RB0LF.fx_187.
Print Assumptions TM_1RB0LF.fx_188.
Print Assumptions TM_1RB0LF.fx_189.
Print Assumptions TM_1RB0LF.fx_190.
Print Assumptions TM_1RB0LF.fx_191.
Print Assumptions TM_1RB0LF.fx_192.
Print Assumptions TM_1RB0LF.fx_193.
Print Assumptions TM_1RB0LF.fx_194.
Print Assumptions TM_1RB0LF.fx_195.
Print Assumptions TM_1RB0LF.fx_196.
Print Assumptions TM_1RB0LF.fx_197.
Print Assumptions TM_1RB0LF.fx_198.
Print Assumptions TM_1RB0LF.fx_199.
Print Assumptions TM_1RB0LF.fx_200.
Print Assumptions TM_1RB0LF.fx_201.
Print Assumptions TM_1RB0LF.fx_202.
Print Assumptions TM_1RB0LF.fx_203.
Print Assumptions TM_1RB0LF.fx_204.
Print Assumptions TM_1RB0LF.fx_205.
Print Assumptions TM_1RB0LF.fx_206.
Print Assumptions TM_1RB0LF.fx_207.
Print Assumptions TM_1RB0LF.fx_208.
Print Assumptions TM_1RB0LF.fx_209.
Print Assumptions TM_1RB0LF.fx_210.
Print Assumptions TM_1RB0LF.fx_211.
Print Assumptions TM_1RB0LF.fx_212.
Print Assumptions TM_1RB0LF.fx_213.
Print Assumptions TM_1RB0LF.fx_214.
Print Assumptions TM_1RB0LF.fx_215.
Print Assumptions TM_1RB0LF.fx_216.
Print Assumptions TM_1RB0LF.fx_217.
Print Assumptions TM_1RB0LF.fx_218.
Print Assumptions TM_1RB0LF.fx_219.
Print Assumptions TM_1RB0LF.fx_220.
Print Assumptions TM_1RB0LF.fx_221.
Print Assumptions TM_1RB0LF.fx_222.
Print Assumptions TM_1RB0LF.fx_223.
Print Assumptions TM_1RB0LF.fx_224.
Print Assumptions TM_1RB0LF.fx_225.
Print Assumptions TM_1RB0LF.fx_226.
Print Assumptions TM_1RB0LF.fx_227.
Print Assumptions TM_1RB0LF.fx_228.
Print Assumptions TM_1RB0LF.fx_229.
Print Assumptions TM_1RB0LF.fx_230.
Print Assumptions TM_1RB0LF.fx_231.
Print Assumptions TM_1RB0LF.fx_232.
Print Assumptions TM_1RB0LF.fx_233.
Print Assumptions TM_1RB0LF.fx_234.
Print Assumptions TM_1RB0LF.fx_235.
Print Assumptions TM_1RB0LF.fx_236.
Print Assumptions TM_1RB0LF.fx_237.
Print Assumptions TM_1RB0LF.fx_238.
Print Assumptions TM_1RB0LF.fx_239.
Print Assumptions TM_1RB0LF.fx_240.
Print Assumptions TM_1RB0LF.fx_241.
Print Assumptions TM_1RB0LF.fx_242.
Print Assumptions TM_1RB0LF.fx_243.
Print Assumptions TM_1RB0LF.fx_244.
Print Assumptions TM_1RB0LF.fx_245.
Print Assumptions TM_1RB0LF.fx_246.
Print Assumptions TM_1RB0LF.fx_247.
Print Assumptions TM_1RB0LF.fx_248.
Print Assumptions TM_1RB0LF.fx_249.
Print Assumptions TM_1RB0LF.fx_250.
Print Assumptions TM_1RB0LF.fx_251.
Print Assumptions TM_1RB0LF.ar_B_101_pre.
Print Assumptions TM_1RB0LF.ar_B_101.
Print Assumptions TM_1RB0LF.ar_B_101_t1.
Print Assumptions TM_1RB0LF.ar_B_101_t2.
Print Assumptions TM_1RB0LF.ar_B_101001_pre.
Print Assumptions TM_1RB0LF.ar_B_101001.
Print Assumptions TM_1RB0LF.ar_B_101001_t1.
Print Assumptions TM_1RB0LF.ar_B_101001_t2.
Print Assumptions TM_1RB0LF.ar_A_00101101_pre.
Print Assumptions TM_1RB0LF.ar_A_00101101.
Print Assumptions TM_1RB0LF.ar_A_00101101_t1.
Print Assumptions TM_1RB0LF.ar_A_00101101_t2.
Print Assumptions TM_1RB0LF.ar_B_0101101_pre.
Print Assumptions TM_1RB0LF.ar_B_0101101.
Print Assumptions TM_1RB0LF.ar_B_0101101_t1.
Print Assumptions TM_1RB0LF.ar_B_0101101_t2.
Print Assumptions TM_1RB0LF.ar_A_01101_pre.
Print Assumptions TM_1RB0LF.ar_A_01101.
Print Assumptions TM_1RB0LF.ar_A_01101_t1.
Print Assumptions TM_1RB0LF.ar_A_01101_t2.
Print Assumptions TM_1RB0LF.ar_B_010101001_pre.
Print Assumptions TM_1RB0LF.ar_B_010101001.
Print Assumptions TM_1RB0LF.ar_B_010101001_t1.
Print Assumptions TM_1RB0LF.ar_B_010101001_t2.
Print Assumptions TM_1RB0LF.ar_B_01001011_pre.
Print Assumptions TM_1RB0LF.ar_B_01001011.
Print Assumptions TM_1RB0LF.ar_B_01001011_t1.
Print Assumptions TM_1RB0LF.ar_B_01001011_t2.
Print Assumptions TM_1RB0LF.ar_B_01001001_pre.
Print Assumptions TM_1RB0LF.ar_B_01001001.
Print Assumptions TM_1RB0LF.ar_B_01001001_t1.
Print Assumptions TM_1RB0LF.ar_B_01001001_t2.
Print Assumptions TM_1RB0LF.ar_B_010111101_pre.
Print Assumptions TM_1RB0LF.ar_B_010111101.
Print Assumptions TM_1RB0LF.ar_B_010111101_t1.
Print Assumptions TM_1RB0LF.ar_B_010111101_t2.
Print Assumptions TM_1RB0LF.ar_B_01010101_pre.
Print Assumptions TM_1RB0LF.ar_B_01010101.
Print Assumptions TM_1RB0LF.ar_B_01010101_t1.
Print Assumptions TM_1RB0LF.ar_B_01010101_t2.
Print Assumptions TM_1RB0LF.ar_A_01010101_pre.
Print Assumptions TM_1RB0LF.ar_A_01010101.
Print Assumptions TM_1RB0LF.ar_A_01010101_t1.
Print Assumptions TM_1RB0LF.ar_A_01010101_t2.
Print Assumptions TM_1RB0LF.ar_B_010111011_pre.
Print Assumptions TM_1RB0LF.ar_B_010111011.
Print Assumptions TM_1RB0LF.ar_B_010111011_t1.
Print Assumptions TM_1RB0LF.ar_B_010111011_t2.
Print Assumptions TM_1RB0LF.ar_B_010010111_pre.
Print Assumptions TM_1RB0LF.ar_B_010010111.
Print Assumptions TM_1RB0LF.ar_B_010010111_t1.
Print Assumptions TM_1RB0LF.ar_B_010010111_t2.
Print Assumptions TM_1RB0LF.ar_A_01010111_pre.
Print Assumptions TM_1RB0LF.ar_A_01010111.
Print Assumptions TM_1RB0LF.ar_A_01010111_t1.
Print Assumptions TM_1RB0LF.ar_A_01010111_t2.
Print Assumptions TM_1RB0LF.ar_A_011101101_pre.
Print Assumptions TM_1RB0LF.ar_A_011101101.
Print Assumptions TM_1RB0LF.ar_A_011101101_t1.
Print Assumptions TM_1RB0LF.ar_A_011101101_t2.
Print Assumptions TM_1RB0LF.ar_A_011101011_pre.
Print Assumptions TM_1RB0LF.ar_A_011101011.
Print Assumptions TM_1RB0LF.ar_A_011101011_t1.
Print Assumptions TM_1RB0LF.ar_A_011101011_t2.
Print Assumptions TM_1RB0LF.ar_A_010101010_pre.
Print Assumptions TM_1RB0LF.ar_A_010101010.
Print Assumptions TM_1RB0LF.ar_A_010101010_t1.
Print Assumptions TM_1RB0LF.ar_A_010101010_t2.
Print Assumptions TM_1RB0LF.ar_A_01101011_pre.
Print Assumptions TM_1RB0LF.ar_A_01101011.
Print Assumptions TM_1RB0LF.ar_A_01101011_t2.
Print Assumptions TM_1RB0LF.ar_B_01011011_pre.
Print Assumptions TM_1RB0LF.ar_B_01011011.
Print Assumptions TM_1RB0LF.ar_B_01011011_t1.
Print Assumptions TM_1RB0LF.ar_B_01011011_t2.
Print Assumptions TM_1RB0LF.ar_A_01110111_pre.
Print Assumptions TM_1RB0LF.ar_A_01110111.
Print Assumptions TM_1RB0LF.ar_A_01110111_t1.
Print Assumptions TM_1RB0LF.ar_A_01110111_t2.
Print Assumptions TM_1RB0LF.ar_B_1.
Print Assumptions TM_1RB0LF.ar_B_1_t1.
Print Assumptions TM_1RB0LF.ar_B_1_t2.
Print Assumptions TM_1RB0LF.ar_E_1001_pre.
Print Assumptions TM_1RB0LF.ar_E_1001.
Print Assumptions TM_1RB0LF.ar_E_1001_t1.
Print Assumptions TM_1RB0LF.ar_E_1001_t2.
Print Assumptions TM_1RB0LF.ar_B_11110111_pre.
Print Assumptions TM_1RB0LF.ar_B_11110111.
Print Assumptions TM_1RB0LF.ar_B_11110111_t1.
Print Assumptions TM_1RB0LF.ar_B_11110111_t2.
Print Assumptions TM_1RB0LF.ar_B_11110111_t3.
Print Assumptions TM_1RB0LF.ar_B_11110111_t4.
Print Assumptions TM_1RB0LF.ar_B_110101010_pre.
Print Assumptions TM_1RB0LF.ar_B_110101010.
Print Assumptions TM_1RB0LF.ar_B_110101010_t1.
Print Assumptions TM_1RB0LF.ar_B_110101010_t2.
Print Assumptions TM_1RB0LF.ar_B_111101101_pre.
Print Assumptions TM_1RB0LF.ar_B_111101101.
Print Assumptions TM_1RB0LF.ar_B_111101101_t1.
Print Assumptions TM_1RB0LF.ar_B_111101101_t2.
Print Assumptions TM_1RB0LF.ar_A_010101101_pre.
Print Assumptions TM_1RB0LF.ar_A_010101101.
Print Assumptions TM_1RB0LF.ar_A_010101101_t1.
Print Assumptions TM_1RB0LF.ar_A_010101101_t2.
Print Assumptions TM_1RB0LF.ar_B_010101010_pre.
Print Assumptions TM_1RB0LF.ar_B_010101010.
Print Assumptions TM_1RB0LF.ar_B_010101010_t1.
Print Assumptions TM_1RB0LF.ar_B_010101010_t2.
Print Assumptions TM_1RB0LF.ar_B_110101101_pre.
Print Assumptions TM_1RB0LF.ar_B_110101101.
Print Assumptions TM_1RB0LF.ar_B_110101101_t1.
Print Assumptions TM_1RB0LF.ar_B_110101101_t2.
Print Assumptions TM_1RB0LF.ar_E_1.
Print Assumptions TM_1RB0LF.ar_E_1_t1.
Print Assumptions TM_1RB0LF.ar_E_1_t2.
Print Assumptions TM_1RB0LF.ar_B_01.
Print Assumptions TM_1RB0LF.ar_B_01_t1.
Print Assumptions TM_1RB0LF.ar_B_01_t2.
Print Assumptions TM_1RB0LF.ar_B_010101011_pre.
Print Assumptions TM_1RB0LF.ar_B_010101011.
Print Assumptions TM_1RB0LF.ar_B_010101011_t1.
Print Assumptions TM_1RB0LF.ar_B_010101011_t2.
Print Assumptions TM_1RB0LF.ar_B_01011111_pre.
Print Assumptions TM_1RB0LF.ar_B_01011111.
Print Assumptions TM_1RB0LF.ar_B_01011111_t1.
Print Assumptions TM_1RB0LF.ar_B_01011111_t2.
Print Assumptions TM_1RB0LF.ar_A_011111_pre.
Print Assumptions TM_1RB0LF.ar_A_011111.
Print Assumptions TM_1RB0LF.ar_A_011111_t1.
Print Assumptions TM_1RB0LF.ar_A_011111_t2.
Print Assumptions TM_1RB0LF.visit_gen.
Print Assumptions TM_1RB0LF.rloc.
Print Assumptions TM_1RB0LF.rE.
Print Assumptions TM_1RB0LF.rP2_o.
Print Assumptions TM_1RB0LF.rD.
Print Assumptions TM_1RB0LF.rP1.
Print Assumptions TM_1RB0LF.rX.
Print Assumptions TM_1RB0LF.root_visit.
Print Assumptions TM_1RB0LF.P0O_visit.
Print Assumptions TM_1RB0LF.P0E_visit.
Print Assumptions TM_1RB0LF.visit1.
Print Assumptions TM_1RB0LF.tailty1.
Print Assumptions TM_1RB0LF.bnd_dec.
Print Assumptions TM_1RB0LF.visB_visitB.
Print Assumptions TM_1RB0LF.T_step.
Print Assumptions TM_1RB0LF.Main.
Print Assumptions TM_1RB0LF.excP1_Ae.
Print Assumptions TM_1RB0LF.excP1_Bo.
Print Assumptions TM_1RB0LF.excX_Ae.
Print Assumptions TM_1RB0LF.excX_Bo.
Print Assumptions TM_1RB0LF.rP1e.
Print Assumptions TM_1RB0LF.rXe.
Print Assumptions TM_1RB0LF.visit1G.
Print Assumptions TM_1RB0LF.rootG.
Print Assumptions TM_1RB0LF.T2_step.
Print Assumptions TM_1RB0LF.Main2.
Print Assumptions TM_1RB0LF.fwg0_B.
Print Assumptions TM_1RB0LF.fwg0_A.
Print Assumptions TM_1RB0LF.fwg1_B.
Print Assumptions TM_1RB0LF.fwg1_A.
Print Assumptions TM_1RB0LF.fwg2_B.
Print Assumptions TM_1RB0LF.fwg2_A.
Print Assumptions TM_1RB0LF.fwg3_B.
Print Assumptions TM_1RB0LF.fwg3_A.
Print Assumptions TM_1RB0LF.fwg4_B.
Print Assumptions TM_1RB0LF.fwg4_A.
Print Assumptions TM_1RB0LF.fwg5_B.
Print Assumptions TM_1RB0LF.fwg5_A.
Print Assumptions TM_1RB0LF.fwg6_B.
Print Assumptions TM_1RB0LF.fwg6_A.
Print Assumptions TM_1RB0LF.fwg7_B.
Print Assumptions TM_1RB0LF.fwg7_A.
Print Assumptions TM_1RB0LF.fwg8_B.
Print Assumptions TM_1RB0LF.fwg8_A.
Print Assumptions TM_1RB0LF.fwg9_B.
Print Assumptions TM_1RB0LF.fwg9_A.
Print Assumptions TM_1RB0LF.fwg10_B.
Print Assumptions TM_1RB0LF.fwg10_A.
Print Assumptions TM_1RB0LF.fwg11_B.
Print Assumptions TM_1RB0LF.fwg11_A.
Print Assumptions TM_1RB0LF.fwg12_B.
Print Assumptions TM_1RB0LF.fwg12_A.
Print Assumptions TM_1RB0LF.fwg13_B.
Print Assumptions TM_1RB0LF.fwg13_A.
Print Assumptions TM_1RB0LF.vis_birth_g.
Print Assumptions TM_1RB0LF.vis_first_g.
Print Assumptions TM_1RB0LF.front_visit_g.
Print Assumptions TM_1RB0LF.T3_step.
Print Assumptions TM_1RB0LF.Main3.
Print Assumptions TM_1RB0LF.digE_T.
Print Assumptions TM_1RB0LF.stepH.
Print Assumptions TM_1RB0LF.stepQ.
Print Assumptions TM_1RB0LF.stepC.
Print Assumptions TM_1RB0LF.stepP3O.
Print Assumptions TM_1RB0LF.stepP3E.
Print Assumptions TM_1RB0LF.stepP4O.
Print Assumptions TM_1RB0LF.stepP4E.
Print Assumptions TM_1RB0LF.stepP2rO.
Print Assumptions TM_1RB0LF.stepP2rE.
Print Assumptions TM_1RB0LF.T4_step.
Print Assumptions TM_1RB0LF.Main4.
Print Assumptions TM_1RB0LF.X79_eq.
Print Assumptions TM_1RB0LF.start3.
Print Assumptions TM_1RB0LF.start4.
Print Assumptions TM_1RB0LF.rII1.
Print Assumptions TM_1RB0LF.rII2.
Print Assumptions TM_1RB0LF.rII3_A.
Print Assumptions TM_1RB0LF.rII3.
Print Assumptions TM_1RB0LF.rII4.
Print Assumptions TM_1RB0LF.rII5_A.
Print Assumptions TM_1RB0LF.lr_eq.
Print Assumptions TM_1RB0LF.rII5.
Print Assumptions TM_1RB0LF.ch_EP2.
Print Assumptions TM_1RB0LF.Y2EP2_H.
Print Assumptions TM_1RB0LF.rootII_EP2.
Print Assumptions TM_1RB0LF.rootII5_OP2.
Print Assumptions TM_1RB0LF.rootII5_EP1.
Print Assumptions TM_1RB0LF.rootII5_OP1.
Print Assumptions TM_1RB0LF.stA_upd_o.
Print Assumptions TM_1RB0LF.stA_upd_e.
Print Assumptions TM_1RB0LF.stB_upd_o.
Print Assumptions TM_1RB0LF.stB_upd_e.
Print Assumptions TM_1RB0LF.stageA_O.
Print Assumptions TM_1RB0LF.stageA_E.
Print Assumptions TM_1RB0LF.stageA_cycle.
Print Assumptions TM_1RB0LF.vis1_lp_pass.
Print Assumptions TM_1RB0LF.vis1_lp_stop.
Print Assumptions TM_1RB0LF.DD_pass.
Print Assumptions TM_1RB0LF.G7_pass.
Print Assumptions TM_1RB0LF.G7_stop.
Print Assumptions TM_1RB0LF.DD_R14.
Print Assumptions TM_1RB0LF.T4_split.
Print Assumptions TM_1RB0LF.bnd5_bnd.
Print Assumptions TM_1RB0LF.StkR5_StkR4.
Print Assumptions TM_1RB0LF.Good4_Good5.
Print Assumptions TM_1RB0LF.Main5.
Print Assumptions TM_1RB0LF.start5.
Print Assumptions TM_1RB0LF.VnT_trans.
Print Assumptions TM_1RB0LF.lock_v1.
Print Assumptions TM_1RB0LF.lock_v2.
Print Assumptions TM_1RB0LF.lock_v3.
Print Assumptions TM_1RB0LF.lock4.
Print Assumptions TM_1RB0LF.lockN.
Print Assumptions TM_1RB0LF.lockN_runs.
Print Assumptions TM_1RB0LF.lv_visit.
Print Assumptions TM_1RB0LF.VnT_one.
Print Assumptions TM_1RB0LF.ph1_step.
Print Assumptions TM_1RB0LF.ph1_run.
Print Assumptions TM_1RB0LF.ph12.
Print Assumptions TM_1RB0LF.ph2_run.
Print Assumptions TM_1RB0LF.level_clock.
Print Assumptions TM_1RB0LF.topQ_closed.
Print Assumptions TM_1RB0LF.slope_gen.
Print Assumptions TM_1RB0LF.slope_E.
Print Assumptions TM_1RB0LF.slope_F45.
Print Assumptions TM_1RB0LF.slope_F125.
Print Assumptions TM_1RB0LF.p0a_upd1_o.
Print Assumptions TM_1RB0LF.p0a_upd1_e.
Print Assumptions TM_1RB0LF.p0a_upd3_o.
Print Assumptions TM_1RB0LF.p0a_upd3_e.
Print Assumptions TM_1RB0LF.P0abs_O.
Print Assumptions TM_1RB0LF.P0abs_E.
Print Assumptions TM_1RB0LF.P0abs_cycle.
Print Assumptions TM_1RB0LF.P0abs_run.
Print Assumptions TM_1RB0LF.PUSH_run.
Print Assumptions TM_1RB0LF.PUSH0_run.
Print Assumptions TM_1RB0LF.POP_run.
Print Assumptions TM_1RB0LF.P4_run.
Print Assumptions TM_1RB0LF.pe1_upd1.
Print Assumptions TM_1RB0LF.pe1_upd3.
Print Assumptions TM_1RB0LF.POPEND_1.
Print Assumptions TM_1RB0LF.pe2_upd1.
Print Assumptions TM_1RB0LF.pe2_upd3.
Print Assumptions TM_1RB0LF.POPEND_2.
Print Assumptions TM_1RB0LF.pe3_upd1.
Print Assumptions TM_1RB0LF.pe3_upd3.
Print Assumptions TM_1RB0LF.POPEND_3.
Print Assumptions TM_1RB0LF.pe4_upd1.
Print Assumptions TM_1RB0LF.pe4_upd3.
Print Assumptions TM_1RB0LF.POPEND_4.
Print Assumptions TM_1RB0LF.pe5_upd1.
Print Assumptions TM_1RB0LF.pe5_upd3.
Print Assumptions TM_1RB0LF.POPEND_5.
Print Assumptions TM_1RB0LF.pe6_upd1.
Print Assumptions TM_1RB0LF.pe6_upd3.
Print Assumptions TM_1RB0LF.POPEND_6.
Print Assumptions TM_1RB0LF.exh_upd_v3.
Print Assumptions TM_1RB0LF.exh_upd_v5.
Print Assumptions TM_1RB0LF.exh_va.
Print Assumptions TM_1RB0LF.exh_vb.
Print Assumptions TM_1RB0LF.exh_vc.
Print Assumptions TM_1RB0LF.exh_vd.
Print Assumptions TM_1RB0LF.P0_exhaust.
Print Assumptions TM_1RB0LF.junkB1.
Print Assumptions TM_1RB0LF.junkB2.
Print Assumptions TM_1RB0LF.pow10_2.
Print Assumptions TM_1RB0LF.P0_exhaust_real.
Print Assumptions TM_1RB0LF.POP_runE.
Print Assumptions TM_1RB0LF.POP_full_1.
Print Assumptions TM_1RB0LF.POP_full_2.
Print Assumptions TM_1RB0LF.POP_full_3.
Print Assumptions TM_1RB0LF.POP_full_4.
Print Assumptions TM_1RB0LF.POP_full_5.
Print Assumptions TM_1RB0LF.POP_full_6.
Print Assumptions TM_1RB0LF.pe0_upd1.
Print Assumptions TM_1RB0LF.pe0_upd3.
Print Assumptions TM_1RB0LF.POPEND_0.
Print Assumptions TM_1RB0LF.POP_full_0.
Print Assumptions TM_1RB0LF.DualP2Cone.EP2_cone.
Print Assumptions TM_1RB0LF.DualP2Cone.BO_cone.
Print Assumptions TM_1RB0LF.DualP2Cone.F45_cone.
Print Assumptions TM_1RB0LF.DualP2Cone.F125_cone.
Print Assumptions TM_1RB0LF.DualP2Cone.EP2_phase.
Print Assumptions TM_1RB0LF.DualP2Cone.EP2_exit.
Print Assumptions TM_1RB0LF.lrl_eq.
Print Assumptions TM_1RB0LF.y2l_eq.
Print Assumptions TM_1RB0LF.bndb_okg.
Print Assumptions TM_1RB0LF.W3_add.
Print Assumptions TM_1RB0LF.W3_add'.
Print Assumptions TM_1RB0LF.astep_sound.
Print Assumptions TM_1RB0LF.rstep_sound.
Print Assumptions TM_1RB0LF.qeqb_eq.
Print Assumptions TM_1RB0LF.pow_shift.
Print Assumptions TM_1RB0LF.sweepR.
Print Assumptions TM_1RB0LF.sweepL.
Print Assumptions TM_1RB0LF.sstep_sound.
Print Assumptions TM_1RB0LF.srun_sound.
Print Assumptions TM_1RB0LF.hlev.
Print Assumptions TM_1RB0LF.hP0O.
Print Assumptions TM_1RB0LF.flat_Cl'.
Print Assumptions TM_1RB0LF.hvis_sound.
Print Assumptions TM_1RB0LF.ahalt_sound.
Print Assumptions TM_1RB0LF.hroot_A.
Print Assumptions TM_1RB0LF.rhalt_sound.
Print Assumptions TM_1RB0LF.body_l.
Print Assumptions TM_1RB0LF.levG_l.
Print Assumptions TM_1RB0LF.Wl_l.
Print Assumptions TM_1RB0LF.aflat_sound.
Print Assumptions TM_1RB0LF.rflat_sound.
Print Assumptions TM_1RB0LF.srunc_sound.
Print Assumptions TM_1RB0LF.srunk_sound.
Print Assumptions TM_1RB0LF.den0.
Print Assumptions TM_1RB0LF.orac_next.
Print Assumptions TM_1RB0LF.orac_halt.
Print Assumptions TM_1RB0LF.lsymeqb_eq.
Print Assumptions TM_1RB0LF.reparse_sound.
Print Assumptions TM_1RB0LF.visitR_drv.
Print Assumptions TM_1RB0LF.Cf_next.
Print Assumptions TM_1RB0LF.Cf_halt.
Print Assumptions TM_1RB0LF.abs_halt_sound.
Print Assumptions TM_1RB0LF.abs_nonhalt.
Print Assumptions TM_1RB0LF.iter_aorb.
Print Assumptions TM_1RB0LF.reduction.
Print Assumptions TM_1RB0LF.r79_enc.
Print Assumptions TM_1RB0LF.hw1_abs.
Print Assumptions TM_1RB0LF.hw1_halts.
