(* Part 8 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: Good invariant for the fresh-B orbit, Parts 1-11.
   Lines 5849-6904 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P04_Digest.
From BusyCoq Require Export M_1RB0LF_P05_Births.

Open Scope list.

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
