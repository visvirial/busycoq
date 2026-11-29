(* Part 9 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: Good5 invariant, Parts A, A2, A3, B, Main5.
   Lines 6905-7314 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P03_Deep.
From BusyCoq Require Export M_1RB0LF_P08_Good.

Open Scope list.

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
