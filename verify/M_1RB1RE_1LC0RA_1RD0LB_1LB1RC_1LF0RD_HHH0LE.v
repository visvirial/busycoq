From BusyCoq Require Import Individual62.
(* 87254 = 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE : macro reduction (not a non-halting proof).
   Exact step counts (checked by direct simulation, verify_rules.py; not part of the Coq statements):
     PE   Pc n -->* Ec n 1                         4
     EI   Ec (4+x) k -->* Ic x 2 k                 2k+10
     IncI Ic (2+y) m (S r) -->* Ic y (2+m) r       4m+8
     IncEnd Ic (2+y) m 0 -->* Ec y (2+m)           4m+8
     IOv  Ic 0 m (S r) -->* Lc m r                 2m+3
     IOv0 Ic 0 m 0 -->* Bc (1+2m) 1                4m+8
     E2   Ec 2 k -->* Lc 0 k                       2k+5
     LcBc Lc m s -->* Bc (1+2m) (2+s)              2m+2s+7
     BInc Bc (2+u) v -->* Bc u (2+v)               4v+6
     BP   Bc 1 v -->* Pc (4+2v)                    4v+7
     Halt Ec 0 k : 2k+1 steps, then F reads 0 (undefined)
     init c0 -->* Pc 4                             8
     Pass Ec (x+2k+6) k -->* Ec x (2k+4)           4k^2+22k+26
     Ov   1<=b<=k+2: Ec (2b) k -->* Pc (2k+6b+2)   12b^2+8bk+18b-3
*)
Require Import Lia.
Require Import ZArith.
Require Import String.

Definition tm := Eval compute in (TM_from_str "1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE").

Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Open Scope list.

Lemma FL l r n:
  l <* [1;0]^^n <{{F}} r -->*
  l <{{F}} [1;0]^^n *> r.
Proof. shift_rule. execute. Qed.

Lemma CL l r n:
  l <* [1;0]^^n <{{C}} r -->*
  l <{{C}} [1;0]^^n *> r.
Proof. shift_rule. execute. Qed.

Lemma BR l r n:
  l {{B}}> [1;0]^^n *> r -->*
  l <* [1;0]^^n {{B}}> r.
Proof. shift_rule. execute. Qed.

Lemma DR l r n:
  l {{D}}> [1;0]^^n *> r -->*
  l <* [1;1]^^n {{D}}> r.
Proof. shift_rule. execute. Qed.

Lemma l11 n (X: Stream Sym): [1;1]^^n *> X = [1]^^n *> [1]^^n *> X.
Proof.
  induction n.
  - reflexivity.
  - cbn. rewrite IHn. rewrite lpow_shift1. reflexivity.
Qed.

Lemma AR l r n:
  l {{A}}> [0;1]^^n *> r -->*
  l <* [0;1]^^n {{A}}> r.
Proof. shift_rule. execute. Qed.

Lemma ones2 n (X:Stream Sym): [1]^^(2*n) *> X = [1;1]^^n *> X.
Proof.
  induction n.
  - reflexivity.
  - replace (2*S n) with (S (S (2*n))) by lia.
    cbn [lpow]. rewrite !Str_app_assoc. rewrite IHn. reflexivity.
Qed.

Lemma Inc l y m rt:
  l <* [1]^^(2+y) <* [1;0]^^m {{E}}> [1;0] *> rt -->*
  l <* [1]^^y <* [1;0]^^(2+m) {{E}}> rt.
Proof.
  execute.
  follow CL.
  execute.
  follow BR.
  execute.
  rewrite lpow_shift2.
  finish.
Qed.

Definition Pc n := const 0 <* [1]^^n {{C}}> const 0.
Definition Ec x k := const 0 <* [1]^^x <* [1;0]^^k {{E}}> const 0.
Definition Ic y m r := const 0 <* [1]^^y <* [1;0]^^m {{E}}> [1] *> [0;1]^^r *> const 0.
Definition Bc u v := const 0 <* [1]^^u <* [1;0]^^v {{B}}> const 0.
Definition Lc m s := const 0 <{{C}} [1;0]^^m *> [1;1;1] *> [0;1]^^s *> const 0.

Lemma PE n: Pc n -->* Ec n 1.
Proof. unfold Pc,Ec. execute. Qed.

Lemma EI x k: Ec (4+x) k -->* Ic x 2 k.
Proof. unfold Ec,Ic. execute. follow FL. execute. rewrite lpow_rotate. finish. Qed.

Lemma IncI y m r: Ic (2+y) m (S r) -->* Ic y (2+m) r.
Proof. unfold Ic. follow Inc. cbn. finish. Qed.

Lemma IncEnd y m: Ic (2+y) m 0 -->* Ec y (2+m).
Proof. unfold Ic,Ec. execute. follow CL. execute. follow BR. do 2 step. rewrite lpow_shift2. finish. Qed.

Lemma IOv m r: Ic 0 m (S r) -->* Lc m r.
Proof. unfold Ic,Lc. execute. follow CL. finish. Qed.

Lemma IOv0 m: Ic 0 m 0 -->* Bc (1+2*m) 1.
Proof. unfold Ic,Bc. execute. follow CL. execute. follow DR. do 4 step. rewrite <- l11. rewrite lpow_shift21e. finish. Qed.

Lemma E2 k: Ec 2 k -->* Lc 0 k.
Proof. unfold Ec,Lc. execute. follow FL. rewrite (lpow_rotate [0] 1). execute. Qed.

Lemma LcBc m s: Lc m s -->* Bc (1+2*m) (2+s).
Proof. unfold Lc,Bc. execute. follow DR. execute. follow AR. step. rewrite (lpow_rotate [1] 0). rewrite (lpow_shift2 1 0). rewrite <- l11. rewrite lpow_shift21e. finish. Qed.

Lemma BInc u v: Bc (2+u) v -->* Bc u (2+v).
Proof. unfold Bc. execute. follow CL. execute. follow BR. do 2 step. rewrite lpow_shift2. finish. Qed.

Lemma BP v: Bc 1 v -->* Pc (4+2*v).
Proof. unfold Bc,Pc. execute. follow CL. execute. follow DR. step. rewrite <- l11. repeat rewrite lpow_shift21e. finish. Qed.

Lemma init: c0 -->* Pc 4.
Proof. unfold Pc. do 8 step. finish. Qed.

Lemma Halt k: halts tm (Ec 0 k).
Proof.
  unfold Ec.
  eapply halts_evstep.
  2:{ step. follow FL. apply evstep_refl. }
  apply halted_halts. constructor.
Qed.

Lemma IncS n y m r: Ic (y+2*n) m (n+r) -->* Ic y (m+2*n) r.
Proof.
  gen y m.
  induction n; intros y m.
  - replace (y+2*0) with y by lia. replace (m+2*0) with m by lia. finish.
  - replace (y+2*S n) with (2+(y+2*n)) by lia.
    replace (S n + r) with (S (n+r)) by lia.
    follow IncI.
    follow IHn.
    replace (2+m+2*n) with (m+2*S n) by lia.
    finish.
Qed.

Lemma Pass x k: Ec (x+2*k+6) k -->* Ec x (2*k+4).
Proof.
  replace (x+2*k+6) with (4+((x+2)+2*k)) by lia.
  follow EI.
  replace k with (k+0) at 2 by lia.
  follow IncS.
  replace (x+2) with (2+x) by lia.
  follow IncEnd.
  replace (2+(2+2*k)) with (2*k+4) by lia.
  finish.
Qed.

Lemma BS n v: Bc (1+2*n) v -->* Bc 1 (v+2*n).
Proof.
  gen v.
  induction n; intros v.
  - replace (v+2*0) with v by lia. finish.
  - replace (1+2*S n) with (2+(1+2*n)) by lia.
    follow BInc.
    follow IHn.
    replace (2+v+2*n) with (v+2*S n) by lia.
    finish.
Qed.

Lemma Ov b k: 1 <= b <= k+2 -> Ec (2*b) k -->* Pc (2*k+6*b+2).
Proof.
  intro H.
  destruct (Nat.eq_dec b 1) as [H1|H1].
  - subst b. follow E2. follow LcBc.
    follow BP.
    replace (4+2*(2+k)) with (2*k+6*1+2) by lia.
    finish.
  - destruct (Nat.eq_dec b (k+2)) as [H2|H2].
    + subst b.
      replace (2*(k+2)) with (4+(0+2*k)) by lia.
      follow EI.
      replace k with (k+0) at 2 by lia.
      follow IncS.
      follow IOv0.
      follow BS.
      follow BP.
      replace (4+2*(1+2*(2+2*k))) with (2*k+6*(k+2)+2) by lia.
      finish.
    + destruct b as [|a']; [lia|].
      destruct a' as [|a]; [lia|].
      (* b = a+2, a <= k-1 *)
      replace (2*S (S a)) with (4+(0+2*a)) by lia.
      follow EI.
      pose proof (IncS a 0 2 (S (k-a-1))) as HH.
      replace (a + S (k-a-1)) with k in HH by lia.
      follow HH.
      follow IOv.
      follow LcBc.
      follow BS.
      follow BP.
      replace (4+2*(2+(k-a-1)+2*(2+2*a))) with (2*k+6*S (S a)+2) by lia.
      finish.
Qed.

(* ---------- abstract level:  <i,x> := Ec x (ki i),  ki i = 5*2^i - 4 ---------- *)

Fixpoint ki (i:nat) : nat :=
  match i with
  | O => 1
  | S i0 => 2*(ki i0)+4
  end.

Lemma ki_spec i: ki i + 4 = 5*2^i.
Proof.
  induction i.
  - reflexivity.
  - cbn[ki]. rewrite Nat.pow_succ_r'. lia.
Qed.

Fixpoint Si (i:nat) : nat :=
  match i with
  | O => O
  | S i0 => Si i0 + (2*(ki i0)+6)
  end.

Lemma Si_spec i: Si i + 2*i + 10 = 10*2^i.
Proof.
  induction i.
  - reflexivity.
  - cbn[Si]. pose proof (ki_spec i). rewrite Nat.pow_succ_r'. lia.
Qed.

Definition Q i x := Ec x (ki i).

Lemma LvUp i x:
  x >= 2*(ki i)+6 ->
  Q i x -->* Q (S i) (x-(2*(ki i)+6)).
Proof.
  intro H. unfold Q.
  replace x with ((x-(2*(ki i)+6))+2*(ki i)+6) at 1 by lia.
  follow Pass.
  cbn[ki]. replace (2*ki i+4) with (2*ki i+4) by lia.
  finish.
Qed.

Lemma Climb i x: Q 0 (x + Si i) -->* Q i x.
Proof.
  gen x.
  induction i; intros x.
  - cbn. replace (x+0) with x by lia. finish.
  - cbn[Si].
    replace (x + (Si i + (2*ki i+6))) with ((x + (2*ki i+6)) + Si i) by lia.
    follow IHi.
    pose proof (LvUp i (x+(2*ki i+6)) ltac:(lia)) as HH.
    replace (x + (2*ki i+6) - (2*ki i+6)) with x in HH by lia.
    follow HH.
    finish.
Qed.

Lemma LvOv i b:
  1 <= b <= ki i + 2 ->
  Q i (2*b) -->* Q i (6*b+2*i+4).
Proof.
  intro H. unfold Q at 1.
  follow (Ov b (ki i) H).
  follow PE.
  pose proof (Si_spec i). pose proof (ki_spec i).
  replace (2*ki i+6*b+2) with ((6*b+2*i+4) + Si i) by lia.
  change (Ec (6*b+2*i+4+Si i) 1) with (Q 0 (6*b+2*i+4+Si i)).
  follow Climb.
  finish.
Qed.

Lemma LvHalt i: halts tm (Q i 0).
Proof. apply Halt. Qed.

Lemma init': c0 -->* Q 0 4.
Proof. follow init. follow PE. finish. Qed.


(*
  start from <0,4>
  x >= 2k(i)+6           : <i,x>  --> <i+1, x-2k(i)-6>
  x = 2b, 1<=b<=k(i)+2   : <i,x>  --> <i, 6b+2i+4>    (= <i, 3x+2i+4>)
  x = 0                  : <i,x>  --> halt
  k(i) = 5*2^i-4
*)

(* ---------- full reduction: anchors Pc (2h), map on halves h ---------- *)

(* climb fuel i h: from <i, 2h>, climb levels while 2h >= 2 ki i + 6;
   at the final level: h = 0 halts (None), else the next anchor is Pc (2 h') with
   h' = ki i + 3h + 1. *)
Fixpoint climb (fuel i h : nat) : option nat :=
  match fuel with
  | O => None
  | S f =>
    if ki i + 3 <=? h then climb f (S i) (h - (ki i + 3))
    else match h with
         | O => None
         | S _ => Some (ki i + 3*h + 1)
         end
  end.

Definition g (h : nat) : option nat := climb (S h) 0 h.

Definition C (h : nat) := Pc (2*h).

Lemma climb_spec fuel: forall i h, h < fuel ->
  match climb fuel i h with
  | Some h' => Q i (2*h) -->* C h'
  | None => halts tm (Q i (2*h))
  end.
Proof.
  induction fuel; intros i h Hf; [lia|].
  cbn[climb].
  destruct (ki i + 3 <=? h) eqn:E.
  - apply Nat.leb_le in E.
    specialize (IHfuel (S i) (h - (ki i + 3)) ltac:(lia)).
    pose proof (LvUp i (2*h) ltac:(lia)) as HU.
    replace (2*h - (2*ki i+6)) with (2*(h-(ki i+3))) in HU by lia.
    destruct (climb fuel (S i) (h - (ki i + 3))).
    + follow HU. apply IHfuel.
    + eapply halts_evstep; eauto.
  - apply Nat.leb_gt in E.
    destruct h as [|h0].
    + apply LvHalt.
    + unfold Q, C.
      follow (Ov (S h0) (ki i) ltac:(lia)).
      replace (2*ki i+6*S h0+2) with (2*(ki i + 3*S h0 + 1)) by lia.
      finish.
Qed.

Lemma PEp n: Pc n -->+ Ec n 1.
Proof. unfold Pc,Ec. start_progress. Qed.

Lemma g_spec h:
  match g h with
  | Some h' => C h -->+ C h'
  | None => halts tm (C h)
  end.
Proof.
  unfold g.
  pose proof (climb_spec (S h) 0 h ltac:(lia)) as HS.
  destruct (climb (S h) 0 h).
  - unfold C at 1. eapply progress_evstep_trans. 1: apply PEp. apply HS.
  - unfold C. eapply halts_evstep. 1: apply HS. apply PE.
Qed.

Lemma init_C: c0 -->* C 2.
Proof. apply init. Qed.

Theorem reduction: halts tm c0 <-> iter_halts g 2%nat.
Proof.
  rewrite (halts_evstep_iff _ _ _ init_C).
  apply halts_iff with (P := fun _ => True).
  - intros h _. pose proof (g_spec h) as H. destruct (g h); auto.
  - exact I.
Qed.

(* explicit orbit form *)
Fixpoint orb (x n : nat) : option nat :=
  match n with
  | O => Some x
  | S n0 => match orb x n0 with Some h => g h | None => None end
  end.

Definition orbit n := orb 2%nat n.

Lemma orb_S x n: orb x (S n) = match orb x n with Some h => g h | None => None end.
Proof. reflexivity. Qed.

Lemma orb_shift x y: g x = Some y -> forall m, orb y m = orb x (S m).
Proof.
  intros Hx m. induction m.
  - change (orb x 1%nat) with (g x). rewrite Hx. reflexivity.
  - rewrite orb_S. rewrite IHm. rewrite (orb_S x (S m)). reflexivity.
Qed.

Lemma iter_halts_orb x: iter_halts g x <-> exists n, orb x n = None.
Proof.
  split.
  - induction 1 as [x Hx|x y Hx _ [n IH]].
    + exists 1%nat. change (g x = None). exact Hx.
    + exists (S n). rewrite <- (orb_shift x y Hx). exact IH.
  - intros [n Hn]. gen x. induction n; intros x Hn.
    + discriminate.
    + destruct (g x) as [y|] eqn:Ex.
      * apply iter_halts_S with y; [exact Ex|].
        apply IHn. rewrite (orb_shift x y Ex). exact Hn.
      * apply iter_halts_O. exact Ex.
Qed.

Theorem reduction_orbit: halts tm c0 <-> exists n, orbit n = None.
Proof.
  rewrite reduction. apply iter_halts_orb.
Qed.

(* sanity: first anchors h = 2, 8, 19, 35, 46 i.e. N = 4, 16, 38, 70, 92 as in the direct run *)
Example orbit_check: orbit 1 = Some 8%nat /\ orbit 2 = Some 19%nat /\ orbit 3 = Some 35%nat /\ orbit 4 = Some 46%nat.
Proof. repeat split; reflexivity. Qed.

Check init'.
Check LvUp.
Check LvOv.
Check LvHalt.
Check reduction.
Check reduction_orbit.
Print Assumptions LvOv.
Print Assumptions reduction.
Print Assumptions reduction_orbit.
