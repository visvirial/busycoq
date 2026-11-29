From BusyCoq Require Import Individual62.

(* Machine 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE.
   Macro rules on P a b, Q j m c, D a b, the anchor X(N) = P 0 N, and the exact reduction
     halts tm c0 <-> exists n M, orbit n 7 = Some M /\ H M
   where orbit iterates the anchor map, and H M <-> exists k, M + 2k + 9 = 10 * 2^k.
   Non-halting is NOT proven here; it reduces to the orbit of 7 never meeting H. *)
Require Import Lia.
Require Import ZArith.
Require Import String.

Definition tm := Eval compute in (TM_from_str "1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE").

Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Open Scope list.

Definition P a b := const 0 <{{A}} [0;1]^^a *> [1]^^b *> const 0.
Definition Q j m c := const 0 <* [1] <* [1;0]^^j {{A}}> [0] *> [0;1]^^m *> [1]^^c *> const 0.
Definition D a b := const 0 <{{D}} [0;1]^^a *> [1]^^b *> const 0.

Lemma BR l r n : l {{B}}> [0;1]^^n *> r -->* l <* [0;1]^^n {{B}}> r.
Proof. shift_rule. execute. Qed.
Lemma ER l r n : l {{E}}> [0;1]^^n *> r -->* l <* [0;1]^^n {{E}}> r.
Proof. shift_rule. execute. Qed.
Lemma DL l r n : l <* [0;1]^^n <{{D}} r -->* l <{{D}} [0;1]^^n *> r.
Proof. shift_rule. execute. Qed.
Lemma AL l r n : l <* [1;0]^^n <{{A}} r -->* l <{{A}} [1;1]^^n *> r.
Proof. shift_rule. execute. Qed.
Lemma CL l r n : l <* [0;1]^^n <{{C}} r -->* l <{{C}} [1;1]^^n *> r.
Proof. shift_rule. execute. Qed.
Lemma BL l r n : l <* [1;0]^^n <{{B}} r -->* l <{{B}} [1;0]^^n *> r.
Proof. shift_rule. execute. Qed.

Lemma PQ a c : P a (c+4) -->* Q (a+1) 1 c.
Proof.
  unfold P,Q. rewrite (Nat.add_comm c 4).
  execute_with_shift_rule.
Qed.

Lemma QQ j m c : Q (j+1) m (c+2) -->* Q j (m+2) c.
Proof.
  unfold Q. rewrite (Nat.add_comm c 2), (Nat.add_comm j 1).
  execute_with_shift_rule.
Qed.

Lemma QP m c : Q 0 m (c+2) -->* P (m+2) c.
Proof.
  unfold Q,P. rewrite (Nat.add_comm c 2).
  execute_with_shift_rule.
Qed.

Lemma Q0 m : Q 0 m 1 -->* P (m+1) 0.
Proof.
  unfold Q,P.
  execute_with_shift_rule.
Qed.
Lemma QD j m : Q (j+1) (m+1) 1 -->* D (j+2) (m*2+4).
Proof.
  unfold Q,D. rewrite (Nat.add_comm j 1), (Nat.add_comm m 1).
  execute. follow BR. execute. follow DL. execute. follow BR. execute. follow CL. execute. follow BL. step.
  rewrite lpow_shift21, <-lpow_shift2, lpow_mul. change ([1]^^2) with [1;1].
  repeat rewrite (lpow_shift2 1 1). finish.
Qed.
Lemma P0 a : P (a+1) 0 -->* D 3 (a*2).
Proof.
  unfold P,D. rewrite (Nat.add_comm a 1).
  execute. follow BR. execute. follow CL. execute.
  rewrite lpow_mul. change ([1]^^2) with [1;1]. repeat rewrite (lpow_shift2 1 1). execute.
Qed.
Lemma P3 a : P a 3 -->* D (a+3) 0.
Proof.
  unfold P,D.
  execute. follow BR. execute. follow DL. execute. follow ER. execute. follow DL. step. step. rewrite <-lpow_shift2. finish.
Qed.
Lemma P1_halts a : halts tm (P a 1).
Proof.
  unfold P.
  eapply halts_evstep.
  2:{ repeat step. follow BR. repeat step. follow DL. repeat step. follow ER. repeat step. constructor. }
  apply halted_halts. constructor.
Qed.
Lemma DD a b : D a (b+2) -->* D (a+2) b.
Proof.
  unfold D. rewrite (Nat.add_comm b 2).
  execute. follow BR. execute. follow DL. step. step. rewrite <-lpow_shift2. finish.
Qed.
Lemma DX a : D a 0 -->* P 0 (a*2+5).
Proof.
  unfold D,P.
  execute. follow BR. execute. follow CL.
  rewrite lpow_mul. change ([1]^^2) with [1;1]. repeat rewrite (lpow_shift2 1 1). rewrite <-lpow_shift21e. execute.
Qed.

Lemma init : c0 -->* P 0 7.
Proof.
  unfold P.
  do 19 step.
  finish.
Qed.

(* ---- composite rules ---- *)

Lemma QQs n j m c : Q (j+n) m (c+n*2) -->* Q j (m+n*2) c.
Proof.
  gen j m c.
  induction n; intros j m c.
  - repeat rewrite Nat.add_0_r. finish.
  - replace (j+S n) with ((j+n)+1) by lia.
    replace (c+S n*2) with ((c+n*2)+2) by lia.
    follow QQ.
    follow IHn.
    replace (m+2+n*2) with (m+S n*2) by lia.
    finish.
Qed.

Lemma Inc a c : P a (c+a*2+8) -->* P (a*2+5) c.
Proof.
  replace (c+a*2+8) with ((c+a*2+4)+4) by lia.
  follow PQ.
  replace (a+1) with (0+(a+1)) by lia.
  replace (c+a*2+4) with ((c+2)+(a+1)*2) by lia.
  follow QQs.
  follow QP.
  replace (1+(a+1)*2+2) with (a*2+5) by lia.
  finish.
Qed.

Lemma Ov1 t s : P (t+s) (t*2+5) -->* D (s+2) (t*4+4).
Proof.
  replace (t*2+5) with ((t*2+1)+4) by lia.
  follow PQ.
  replace (t+s+1) with ((s+1)+t) by lia.
  replace (t*2+1) with (1+t*2) by lia.
  follow QQs.
  replace (1+t*2) with ((t*2)+1) by lia.
  follow QD.
  replace (t*2*2+4) with (t*4+4) by lia.
  finish.
Qed.

Lemma Ov2 a : P a (a*2+7) -->* D 3 (a*4+6).
Proof.
  replace (a*2+7) with ((a*2+3)+4) by lia.
  follow PQ.
  replace (a+1) with (0+(a+1)) by lia.
  replace (a*2+3) with (1+(a+1)*2) by lia.
  follow QQs.
  follow Q0.
  replace (1+(a+1)*2+1) with ((a*2+3)+1) by lia.
  follow P0.
  replace ((a*2+3)*2) with (a*4+6) by lia.
  finish.
Qed.

Lemma Dn n a : D a (n*2) -->* D (a+n*2) 0.
Proof.
  gen a.
  induction n; intros a.
  - rewrite Nat.add_0_r. finish.
  - replace (S n*2) with (n*2+2) by lia.
    follow DD.
    follow IHn.
    replace (a+2+n*2) with (a+S n*2) by lia.
    finish.
Qed.

Lemma DXn n a : D a (n*2) -->* P 0 (a*2+n*4+5).
Proof.
  follow Dn.
  follow DX.
  replace ((a+n*2)*2+5) with (a*2+n*4+5) by lia.
  finish.
Qed.

(* overflow, all odd b = t*2+3 with 3 <= b <= 2a+7: P a b -->* P 0 (2a+3b+2) *)
Lemma Ov a t : t <= a+2 -> P a (t*2+3) -->* P 0 (a*2+t*6+11).
Proof.
  intro H.
  destruct t as [|t].
  - follow P3.
    follow (DXn 0 (a+3)).
    finish.
  - destruct (Nat.eq_dec t (a+1)) as [E|E].
    + subst t.
      replace (S (a+1)*2+3) with (a*2+7) by lia.
      follow Ov2.
      replace (a*4+6) with ((a*2+3)*2) by lia.
      follow DXn.
      replace (3*2+(a*2+3)*4+5) with (a*2+S (a+1)*6+11) by lia.
      finish.
    + replace a with (t+(a-t)) by lia.
      replace (S t*2+3) with (t*2+5) by lia.
      follow Ov1.
      replace (t*4+4) with ((t*2+2)*2) by lia.
      follow DXn.
      replace ((a-t+2)*2+(t*2+2)*4+5) with ((t+(a-t))*2+S t*6+11) by lia.
      finish.
Qed.

Lemma Halt a : halts tm (P a 1).
Proof. apply P1_halts. Qed.

(* ---- level form: a_k = 5*2^k-5 (a_0 = 0 is the anchor X(N) = P 0 N) ---- *)

Fixpoint ai (k:nat) : nat :=
  match k with
  | O => 0
  | S k0 => ai k0 * 2 + 5
  end.

Lemma ai_spec k : ai k + 5 = 5*2^k.
Proof.
  induction k.
  - reflexivity.
  - cbn[ai]. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma Inc' k b :
  b >= ai k * 2 + 8 ->
  P (ai k) b -->* P (ai (S k)) (b - (ai k * 2 + 8)).
Proof.
  intro H.
  replace (P (ai k) b) with (P (ai k) ((b - (ai k*2+8)) + ai k*2 + 8)) by (f_equal; lia).
  follow Inc.
  finish.
Qed.

Lemma Ov' k b :
  Nat.Odd b -> 3 <= b -> b <= ai k * 2 + 7 ->
  P (ai k) b -->* P 0 (ai k * 2 + b * 3 + 2).
Proof.
  intros [t Ht] H1 H2.
  subst b.
  replace (2*t+1) with ((t-1)*2+3) by lia.
  follow Ov. { lia. }
  replace (ai k*2+(t-1)*6+11) with (ai k*2+((t-1)*2+3)*3+2) by lia.
  finish.
Qed.

Lemma Halt' k : halts tm (P (ai k) 1).
Proof. apply Halt. Qed.

Lemma init' : c0 -->* P 0 7.
Proof. apply init. Qed.


(* ---- progress versions, needed for the halting reduction ---- *)

Lemma PQp a c : P a (c+4) -->+ Q (a+1) 1 c.
Proof.
  unfold P,Q. rewrite (Nat.add_comm c 4).
  destruct a; cbn[lpow app].
  - step. execute_with_shift_rule.
  - step. execute_with_shift_rule.
Qed.

Lemma IncP a c : P a (c+a*2+8) -->+ P (a*2+5) c.
Proof.
  replace (c+a*2+8) with ((c+a*2+4)+4) by lia.
  eapply progress_evstep_trans. { apply PQp. }
  replace (a+1) with (0+(a+1)) by lia.
  replace (c+a*2+4) with ((c+2)+(a+1)*2) by lia.
  follow QQs.
  follow QP.
  replace (1+(a+1)*2+2) with (a*2+5) by lia.
  finish.
Qed.

(* configurations in state A and in state D are distinct, so a nonempty run is guaranteed *)
Lemma PD_plus a b x y c' : P a b -->* D x y -> D x y -->* c' -> P a b -->+ c'.
Proof.
  intros H1 H2.
  eapply progress_evstep_trans; [ | exact H2 ].
  apply evstep_progress; [ exact H1 | ].
  unfold P,D. intro E. inversion E.
Qed.

Lemma Ov_D a t : t <= a+2 ->
  exists x n, P a (t*2+3) -->* D x (n*2) /\ x*2+n*4+5 = a*2+t*6+11.
Proof.
  intro H.
  destruct t as [|t].
  - exists (a+3), 0%nat. split.
    + apply P3.
    + lia.
  - destruct (Nat.eq_dec t (a+1)) as [E|E].
    + subst t. exists 3%nat, (a*2+3). split.
      * replace (S (a+1)*2+3) with (a*2+7) by lia.
        follow Ov2.
        replace (a*4+6) with ((a*2+3)*2) by lia.
        finish.
      * lia.
    + exists (a-t+2), (t*2+2). split.
      * replace (P a (S t*2+3)) with (P (t+(a-t)) (t*2+5)) by (f_equal; lia).
        follow Ov1.
        replace (t*4+4) with ((t*2+2)*2) by lia.
        finish.
      * lia.
Qed.

Lemma OvP a t : t <= a+2 -> P a (t*2+3) -->+ P 0 (a*2+t*6+11).
Proof.
  intro H.
  destruct (Ov_D a t H) as [x [n [H1 H2]]].
  eapply PD_plus; [ exact H1 | ].
  follow DXn.
  rewrite H2. finish.
Qed.

(* ---- the anchor map ---- *)

(* climb through the inner counter levels: P a b -> P (2a+5) (b-2a-8) while b >= 2a+9 *)
Fixpoint climb (fuel a b : nat) : nat * nat :=
  match fuel with
  | O => (a, b)
  | S f => if a*2+9 <=? b then climb f (a*2+5) (b-(a*2+8)) else (a, b)
  end.

Lemma climb_spec fuel : forall a b, Nat.Odd b -> b <= fuel ->
  P a b -->* P (fst (climb fuel a b)) (snd (climb fuel a b)) /\
  Nat.Odd (snd (climb fuel a b)) /\
  snd (climb fuel a b) < fst (climb fuel a b) * 2 + 9.
Proof.
  induction fuel as [|f IH]; intros a b Hb Hf.
  - destruct Hb as [k Hk]. lia.
  - cbn [climb]. destruct (Nat.leb_spec (a*2+9) b) as [L|L].
    + assert (Ho : Nat.Odd (b-(a*2+8))).
      { destruct Hb as [k Hk]. exists (k-a-4). lia. }
      destruct (IH (a*2+5) (b-(a*2+8)) Ho ltac:(lia)) as [H1 [H2 H3]].
      split; [ | split; assumption ].
      eapply evstep_trans; [ | exact H1 ].
      replace (P a b) with (P a ((b-(a*2+8))+a*2+8)) by (f_equal; lia).
      apply Inc.
    + cbn [fst snd]. split; [ finish | split; [ assumption | lia ] ].
Qed.

(* anchor X(N) = P 0 N.  None = halts (the last level has b = 1); Some N' = next anchor X(N') *)
Definition anchor (N : nat) : option nat :=
  let r := climb N 0 N in
  if snd r =? 1 then None else Some (fst r * 2 + snd r * 3 + 2).

(* halting set *)
Definition H (N : nat) : Prop := anchor N = None.

Lemma anchor_step N : Nat.Odd N ->
  match anchor N with
  | Some N' => P 0 N -->+ P 0 N' /\ Nat.Odd N'
  | None => halts tm (P 0 N)
  end.
Proof.
  intro HN.
  destruct (climb_spec N 0 N HN (le_n N)) as [H1 [H2 H3]].
  unfold anchor.
  destruct (climb N 0 N) as [a b]. cbn [fst snd] in *.
  destruct (Nat.eqb_spec b 1) as [E|E].
  - subst b. eapply halts_evstep; [ apply Halt | exact H1 ].
  - destruct H2 as [t Ht]. split.
    + eapply evstep_progress_trans; [ exact H1 | ].
      replace b with ((t-1)*2+3) by lia.
      replace (a*2+((t-1)*2+3)*3+2) with (a*2+(t-1)*6+11) by lia.
      apply OvP. lia.
    + exists (a+t*3+2). lia.
Qed.

Lemma halts_iff_iter : halts tm c0 <-> iter_halts anchor 7.
Proof.
  rewrite (halts_evstep_iff _ _ _ init).
  apply halts_iff with (C := fun N => P 0 N) (P := Nat.Odd).
  - intros i Hi. apply anchor_step. exact Hi.
  - exists 3%nat. reflexivity.
Qed.

(* orbit n N = n-th iterate of the anchor map, None if a halt was hit earlier *)
Fixpoint orbit (n N : nat) : option nat :=
  match n with
  | O => Some N
  | S n0 => match anchor N with Some N' => orbit n0 N' | None => None end
  end.

Lemma iter_halts_orbit N : iter_halts anchor N <-> exists n M, orbit n N = Some M /\ H M.
Proof.
  split.
  - intro I. induction I as [x E | x y E I [n [M [O HM]]]].
    + exists 0%nat, x. split; [ reflexivity | exact E ].
    + exists (S n), M. split; [ | exact HM ]. cbn. rewrite E. exact O.
  - intros [n [M [O HM]]]. revert N O.
    induction n as [|n IHn]; intros N O.
    + cbn in O. inversion O; subst. constructor. exact HM.
    + cbn in O. destruct (anchor N) as [N'|] eqn:E; [ | discriminate ].
      eapply iter_halts_S; [ exact E | ]. apply IHn. exact O.
Qed.

Theorem M167198_reduction :
  halts tm c0 <-> exists n M, orbit n 7 = Some M /\ H M.
Proof.
  rewrite halts_iff_iter. apply iter_halts_orbit.
Qed.

Corollary M167198_nonhalt_if :
  (forall n M, orbit n 7 = Some M -> anchor M <> None) -> ~ halts tm c0.
Proof.
  intros Hn Hh. apply M167198_reduction in Hh.
  destruct Hh as [n [M [O HM]]]. exact (Hn n M O HM).
Qed.

Corollary M167198_halt_if n M : orbit n 7 = Some M -> H M -> halts tm c0.
Proof.
  intros O HM. apply M167198_reduction. exists n, M. auto.
Qed.

(* sanity checks of the anchor map *)
Example anchor_7 : anchor 7 = Some 23. Proof. reflexivity. Qed.
Example orbit_2 : orbit 2 7 = Some 57. Proof. reflexivity. Qed.
Example H_small : H 9 /\ H 27 /\ H 65 /\ H 143 /\ anchor 11 <> None.
Proof. vm_compute. repeat split; discriminate. Qed.

Check M167198_reduction.
Print Assumptions init'.
Print Assumptions Inc'.
Print Assumptions Ov'.
Print Assumptions Halt'.
Print Assumptions halts_iff_iter.
Print Assumptions M167198_reduction.
Print Assumptions M167198_nonhalt_if.
Print Assumptions M167198_halt_if.

(* ---- closed form of the halting set: H N <-> N + 2k + 9 = 10 * 2^k for some k ---- *)

(* T j d = total length consumed by the d counter levels starting at level j *)
Fixpoint T (j d : nat) : nat :=
  match d with
  | O => 0
  | S d0 => (ai j * 2 + 8) + T (S j) d0
  end.

Lemma T_spec d : forall j, T j d + ai j * 2 + d * 2 = ai (j+d) * 2.
Proof.
  induction d as [|d IH]; intro j.
  - cbn [T]. replace (j+0) with j by lia. lia.
  - cbn [T]. specialize (IH (S j)).
    replace (j + S d) with (S j + d) by lia.
    cbn [ai] in *. lia.
Qed.

Lemma climb_T d : forall j fuel b, b = 1 + T j d -> b <= fuel ->
  climb fuel (ai j) b = (ai (j+d), 1%nat).
Proof.
  induction d as [|d IH]; intros j fuel b Hb Hf.
  - cbn [T Nat.add] in Hb. subst b. destruct fuel as [|f]; [ lia | ].
    cbn [climb]. replace (j+0) with j by lia.
    destruct (Nat.leb_spec (ai j*2+9) 1); [ lia | reflexivity ].
  - cbn [T] in Hb. destruct fuel as [|f]; [ lia | ].
    cbn [climb]. destruct (Nat.leb_spec (ai j*2+9) b) as [L|L]; [ | lia ].
    change (ai j * 2 + 5) with (ai (S j)).
    replace (j + S d) with (S j + d) by lia.
    apply IH; lia.
Qed.

Lemma climb_T_inv fuel : forall j b, snd (climb fuel (ai j) b) = 1%nat ->
  exists d, b = 1 + T j d.
Proof.
  induction fuel as [|f IH]; intros j b E.
  - cbn in E. exists 0%nat. cbn. lia.
  - cbn [climb] in E. destruct (Nat.leb_spec (ai j*2+9) b) as [L|L].
    + change (ai j * 2 + 5) with (ai (S j)) in E.
      destruct (IH (S j) _ E) as [d Hd].
      exists (S d). cbn [T]. lia.
    + cbn in E. exists 0%nat. cbn. lia.
Qed.

Lemma ai_pow k : ai k * 2 + 10 = 10 * 2^k.
Proof. pose proof (ai_spec k). lia. Qed.

Theorem H_closed N : H N <-> exists k, N + k*2 + 9 = 10 * 2^k.
Proof.
  unfold H, anchor.
  change (climb N 0 N) with (climb N (ai 0) N).
  split.
  - intro E.
    destruct (Nat.eqb_spec (snd (climb N (ai 0) N)) 1) as [E1|E1]; [ | discriminate ].
    destruct (climb_T_inv N 0 N E1) as [k Hk].
    exists k. pose proof (T_spec k 0) as HT. pose proof (ai_pow k).
    cbn [ai] in HT. replace (0+k) with k in HT by lia. lia.
  - intros [k Hk].
    pose proof (T_spec k 0) as HT. pose proof (ai_pow k).
    cbn [ai] in HT. replace (0+k) with k in HT by lia.
    rewrite (climb_T k 0 N N) by lia.
    reflexivity.
Qed.

Corollary M167198_reduction_closed :
  halts tm c0 <-> exists n M k, orbit n 7 = Some M /\ M + k*2 + 9 = 10 * 2^k.
Proof.
  rewrite M167198_reduction. split.
  - intros [n [M [O HM]]]. apply H_closed in HM. destruct HM as [k Hk].
    exists n, M, k. auto.
  - intros [n [M [k [O Hk]]]]. exists n, M. split; [ exact O | ].
    apply H_closed. exists k. exact Hk.
Qed.

Check M167198_reduction_closed.
Print Assumptions H_closed.
Print Assumptions M167198_reduction_closed.
