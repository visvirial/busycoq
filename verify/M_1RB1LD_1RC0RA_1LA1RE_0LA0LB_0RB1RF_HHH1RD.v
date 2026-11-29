From BusyCoq Require Import Individual62.
(* 28830 = 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD : macro reduction (NOT a non-halting proof).
   Anchors (visual order):  P a b = [A]0 (01)^a 1^b   Q c d = [B]0 (01)^c 1^d
                            R x y = 1^x (01)^y [B]0   S x y = 1^x 00 (10)^y [A]0
   Phases: X m j c = 1^m [A]0 (01)^j 1^c (P a b = X 0 a b), Y u v w = 1^u [B]1 (01)^v 1^w,
           Z x y z = 1^x (01)^y [B]0 0 1^z, Zp x y z = 1^x 0 (01)^y [B]0 0 1^z.
   Exact step counts (checked by direct simulation, tools_triage/reduction/28830/verify_rules.py;
   not part of the Coq statements):
     XX  X m (j+2) (c+1) -> X (m+3) (j+1) c   4j+7      XS  X m (j+2) 0 -> S (m+3) j       2j+5
     X10 X m 1 0 -> Y m 2 1                   10        X11 X m 1 1 halts (F0 after 4 steps)
     X12 X m 1 2 -> Y (m+2) 1 0               8         X13 X m 1 3 -> Y (m+4) 0 0         6
     XY  X m 1 (c+4) -> Y (m+4) 1 c           6
     YY  Y (u+3) v (w+1) -> Y u (v+2) w       4v+5      YR  Y u v 0 -> R u (v+1)           2v+2
     Y0  Y 0 v (w+1) -> P (v+1) w             4v+3      Y1  Y 1 v (w+1) -> P (v+2) w       4v+5
     Y2  Y 2 v (w+1) -> Q (v+2) w             4v+5
     Q1  Q 1 d -> P 1 (d+2)                   4         QY  Q (c+2) d -> Y 2 (c+2) d       12
     RZ  R x (y+1) -> Z x y 2                 4         ZZ  Z x (y+1) z -> Z x y (z+2)     4
     R00 R 0 0 -> P 1 1   R10 R 1 0 -> Q 1 1   RY R (x+2) 0 -> Y x 1 1                    4 each
     Z0  Z 0 0 z -> P 1 (z+1)  Z1 Z 1 0 z -> Q 1 (z+1)  ZY Z (x+2) 0 z -> Y x 1 (z+1)       4 each
     SZ  S x y -> Zp x y 2                    5         ZpZp Zp x (y+1) z -> Zp x y (z+2)  4
     Zp0 Zp 0 0 z -> P 1 (z+1) 4   Zp1 Zp 1 0 z -> P 2 (z+1) 6   Zp2 Zp 2 0 z -> Q 2 (z+1) 6
     ZpY Zp (x+3) 0 z -> Y x 2 (z+1)          6         init c0 -> R 1 0                   1
     Xs  X m (j+1+n) (c+n) -> X (m+3n) (j+1) c   4nj+2n^2+5n
     Ys  Y (u+3n) v (w+n) -> Y u (v+2n) w        4nv+4n^2+n
   Main theorems: reduction (halts <-> iter_halts next (aR 1 0)), reduction_orbit,
   reduction_hits (halts <-> the anchor orbit reaches some P(a,a), a >= 1). *)
Require Import Lia.
Require Import ZArith.
Require Import String.

Definition tm := Eval compute in (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD").

Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Open Scope list.

(* left-side lists are written nearest-to-head first *)
Definition CP a b := const 0 <{{A}} [0;1]^^a *> [1]^^b *> const 0.                 (* [A]0 (01)^a 1^b *)
Definition CQ c d := const 0 <{{B}} [0;1]^^c *> [1]^^d *> const 0.                 (* [B]0 (01)^c 1^d *)
Definition CR x y := const 0 <* [1]^^x <* [1;0]^^y {{B}}> const 0.                 (* 1^x (01)^y [B]0 *)
Definition CS x y := const 0 <* [1]^^x <* [0] <* [1;0]^^y <* [0] {{A}}> const 0.  (* 1^x 0 (01)^y 0 [A]0 = 1^x 00 (10)^y [A]0 *)
Definition CX m j c := const 0 <* [1]^^m {{A}}> [0] *> [0;1]^^j *> [1]^^c *> const 0. (* 1^m [A]0 (01)^j 1^c *)
Definition CY u v w := const 0 <* [1]^^u {{B}}> [1] *> [0;1]^^v *> [1]^^w *> const 0. (* 1^u [B]1 (01)^v 1^w *)
Definition CZ x y z := const 0 <* [1]^^x <* [1;0]^^y {{B}}> [0;0] *> [1]^^z *> const 0.        (* 1^x (01)^y [B]0 0 1^z *)
Definition CZp x y z := const 0 <* [1]^^x <* [0] <* [1;0]^^y {{B}}> [0;0] *> [1]^^z *> const 0. (* 1^x 0 (01)^y [B]0 0 1^z *)
Lemma XX m j c : CX m (S (S j)) (S c) -->* CX (3+m) (S j) c.
Proof. unfold CX. execute_with_shift_rule. Qed.
Lemma AR l r n : l {{A}}> [0;1]^^n *> r -->* l <* [0;1]^^n {{A}}> r.
Proof. shift_rule. execute. Qed.
Lemma XS m j : CX m (S (S j)) 0 -->* CS (3+m) j.
Proof. unfold CX,CS. execute. follow AR. rewrite lpow_rotate. finish. Qed.
Lemma X10 m : CX m 1 0 -->* CY m 2 1.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma X11 m : halts tm (CX m 1 1).
Proof.
  unfold CX.
  eapply halts_evstep.
  2:{ repeat step. apply evstep_refl. }
  apply halted_halts. constructor.
Qed.
Lemma X12 m : CX m 1 2 -->* CY (2+m) 1 0.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma X13 m : CX m 1 3 -->* CY (4+m) 0 0.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma XY m c : CX m 1 (4+c) -->* CY (4+m) 1 c.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma YY u v w : CY (3+u) v (S w) -->* CY u (2+v) w.
Proof. unfold CY. execute_with_shift_rule. Qed.
Lemma YR u v : CY u v 0 -->* CR u (S v).
Proof. unfold CY,CR. execute_with_shift_rule. Qed.
Lemma Y0 v w : CY 0 v (S w) -->* CP (1+v) w.
Proof. unfold CY,CP. execute_with_shift_rule. Qed.
Lemma Y1 v w : CY 1 v (S w) -->* CP (2+v) w.
Proof. unfold CY,CP. execute_with_shift_rule. Qed.
Lemma Y2 v w : CY 2 v (S w) -->* CQ (2+v) w.
Proof. unfold CY,CQ. execute_with_shift_rule. Qed.
Lemma Q1 d : CQ 1 d -->* CP 1 (2+d).
Proof. unfold CQ,CP. execute_with_shift_rule. Qed.
Lemma QY c d : CQ (2+c) d -->* CY 2 (2+c) d.
Proof. unfold CQ,CY. execute_with_shift_rule. Qed.
Lemma RZ x y : CR x (S y) -->* CZ x y 2.
Proof. unfold CR,CZ. execute_with_shift_rule. Qed.
Lemma R00 : CR 0 0 -->* CP 1 1.
Proof. unfold CR,CP. execute_with_shift_rule. Qed.
Lemma R10 : CR 1 0 -->* CQ 1 1.
Proof. unfold CR,CQ. execute_with_shift_rule. Qed.
Lemma RY x : CR (2+x) 0 -->* CY x 1 1.
Proof. unfold CR,CY. execute_with_shift_rule. Qed.
Lemma ZZ x y z : CZ x (S y) z -->* CZ x y (2+z).
Proof. unfold CZ. execute_with_shift_rule. Qed.
Lemma Z0 z : CZ 0 0 z -->* CP 1 (S z).
Proof. unfold CZ,CP. execute_with_shift_rule. Qed.
Lemma Z1 z : CZ 1 0 z -->* CQ 1 (S z).
Proof. unfold CZ,CQ. execute_with_shift_rule. Qed.
Lemma ZY x z : CZ (2+x) 0 z -->* CY x 1 (S z).
Proof. unfold CZ,CY. execute_with_shift_rule. Qed.
Lemma SZ x y : CS x y -->* CZp x y 2.
Proof. unfold CS,CZp. execute_with_shift_rule. Qed.
Lemma ZpZp x y z : CZp x (S y) z -->* CZp x y (2+z).
Proof. unfold CZp. execute_with_shift_rule. Qed.
Lemma Zp0 z : CZp 0 0 z -->* CP 1 (S z).
Proof. unfold CZp,CP. execute_with_shift_rule. Qed.
Lemma Zp1 z : CZp 1 0 z -->* CP 2 (S z).
Proof. unfold CZp,CP. execute_with_shift_rule. Qed.
Lemma Zp2 z : CZp 2 0 z -->* CQ 2 (S z).
Proof. unfold CZp,CQ. execute_with_shift_rule. Qed.
Lemma ZpY x z : CZp (3+x) 0 z -->* CY x 2 (S z).
Proof. unfold CZp,CY. execute_with_shift_rule. Qed.
Lemma init : c0 -->* CR 1 0.
Proof. unfold CR. step. finish. Qed.
Lemma XXp m j c : CX m (S (S j)) (S c) -->+ CX (3+m) (S j) c.
Proof. unfold CX. execute_with_shift_rule. Qed.
Lemma XSp m j : CX m (S (S j)) 0 -->+ CS (3+m) j.
Proof. unfold CX,CS. start_progress. follow AR. rewrite lpow_rotate. finish. Qed.
Lemma X10p m : CX m 1 0 -->+ CY m 2 1.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma X12p m : CX m 1 2 -->+ CY (2+m) 1 0.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma X13p m : CX m 1 3 -->+ CY (4+m) 0 0.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma XYp m c : CX m 1 (4+c) -->+ CY (4+m) 1 c.
Proof. unfold CX,CY. execute_with_shift_rule. Qed.
Lemma Q1p d : CQ 1 d -->+ CP 1 (2+d).
Proof. unfold CQ,CP. execute_with_shift_rule. Qed.
Lemma QYp c d : CQ (2+c) d -->+ CY 2 (2+c) d.
Proof. unfold CQ,CY. execute_with_shift_rule. Qed.
Lemma RZp x y : CR x (S y) -->+ CZ x y 2.
Proof. unfold CR,CZ. execute_with_shift_rule. Qed.
Lemma R00p : CR 0 0 -->+ CP 1 1.
Proof. unfold CR,CP. execute_with_shift_rule. Qed.
Lemma R10p : CR 1 0 -->+ CQ 1 1.
Proof. unfold CR,CQ. execute_with_shift_rule. Qed.
Lemma RYp x : CR (2+x) 0 -->+ CY x 1 1.
Proof. unfold CR,CY. execute_with_shift_rule. Qed.
Lemma SZp x y : CS x y -->+ CZp x y 2.
Proof. unfold CS,CZp. execute_with_shift_rule. Qed.

(* ---------- iterated rules ---------- *)

Lemma Xs n : forall m j c, CX m (S j + n) (c + n) -->* CX (3*n + m) (S j) c.
Proof.
  induction n; intros m j c.
  - rewrite !Nat.add_0_r. finish.
  - replace (S j + S n) with (S (S (j+n))) by lia.
    replace (c + S n) with (S (c+n)) by lia.
    follow XX.
    replace (S (j+n)) with (S j + n) by lia.
    follow IHn.
    replace (3*n + (3+m)) with (3*S n + m) by lia.
    finish.
Qed.

Lemma ZZs n : forall x y z, CZ x (y + n) z -->* CZ x y (z + 2*n).
Proof.
  induction n; intros x y z.
  - rewrite !Nat.add_0_r. finish.
  - replace (y + S n) with (S (y+n)) by lia.
    follow ZZ. follow IHn.
    replace (2+z+2*n) with (z + 2*S n) by lia.
    finish.
Qed.

Lemma ZpZps n : forall x y z, CZp x (y + n) z -->* CZp x y (z + 2*n).
Proof.
  induction n; intros x y z.
  - rewrite !Nat.add_0_r. finish.
  - replace (y + S n) with (S (y+n)) by lia.
    follow ZpZp. follow IHn.
    replace (2+z+2*n) with (z + 2*S n) by lia.
    finish.
Qed.

Lemma RZs x y : CR x (S y) -->+ CZ x 0 (2 + 2*y).
Proof.
  eapply progress_evstep_trans. 1: apply RZp.
  replace y with (0 + y) at 1 by lia.
  follow ZZs. replace (2 + 2*y) with (2 + 2*y) by lia. finish.
Qed.

Lemma SZs x y : CS x y -->+ CZp x 0 (2 + 2*y).
Proof.
  eapply progress_evstep_trans. 1: apply SZp.
  replace y with (0 + y) at 1 by lia.
  follow ZpZps. finish.
Qed.

(* ---------- abstract anchors ---------- *)

Inductive anc := aP (a b : nat) | aQ (c d : nat) | aR (x y : nat) | aS (x y : nat).

(* aP a b = P(a+1,b), aQ c d = Q(c+1,d), aR x y = R(x,y), aS x y = S(x,y) *)
Definition cfg (s : anc) : Q * tape :=
  match s with
  | aP a b => CP (S a) b
  | aQ c d => CQ (S c) d
  | aR x y => CR x y
  | aS x y => CS x y
  end.

(* end of a Y phase: CY u v w *)
Fixpoint yend (u v w : nat) {struct u} : anc :=
  match w with
  | O => aR u (S v)
  | S w' =>
    match u with
    | O => aP v w'
    | S O => aP (S v) w'
    | S (S O) => aQ (S v) w'
    | S (S (S u')) => yend u' (2+v) w'
    end
  end.

(* X phase: CX m (S j) c ;  None = halt *)
Fixpoint xph (c m j : nat) {struct c} : option anc :=
  match j, c with
  | S j', O => Some (aS (3+m) j')
  | S j', S c' => xph c' (3+m) j'
  | O, O => Some (yend m 2 1)
  | O, S O => None
  | O, S (S O) => Some (aR (2+m) 2)
  | O, S (S (S O)) => Some (aR (4+m) 1)
  | O, S (S (S (S c'))) => Some (yend (4+m) 1 c')
  end.

Definition next (s : anc) : option anc :=
  match s with
  | aP a b => xph b 0 a
  | aQ O d => Some (aP O (2+d))
  | aQ (S c) d => Some (yend 2 (2+c) d)
  | aR O y => Some (aP O (S (2*y)))
  | aR (S O) y => Some (aQ O (S (2*y)))
  | aR (S (S x)) y => Some (yend x 1 (S (2*y)))
  | aS O y => Some (aP O (3+2*y))
  | aS (S O) y => Some (aP 1 (3+2*y))
  | aS (S (S O)) y => Some (aQ 1 (3+2*y))
  | aS (S (S (S x))) y => Some (yend x 2 (3+2*y))
  end.

Lemma yend_spec u : forall v w, CY u v w -->* cfg (yend u v w).
Proof.
  induction u as [u IH] using Wf_nat.lt_wf_ind. intros v w.
  destruct w as [|w].
  - destruct u as [|[|[|u]]]; cbn [yend cfg]; apply YR.
  - destruct u as [|[|[|u]]]; cbn [yend cfg].
    + apply Y0.
    + apply Y1.
    + apply Y2.
    + follow YY. apply IH. lia.
Qed.

Lemma xph_spec c : forall m j,
  match xph c m j with
  | Some s => CX m (S j) c -->+ cfg s
  | None => halts tm (CX m (S j) c)
  end.
Proof.
  induction c as [|c IH]; intros m j.
  - destruct j as [|j]; cbn [xph].
    + eapply progress_evstep_trans. 1: apply X10p. apply yend_spec.
    + apply XSp.
  - destruct j as [|j].
    + destruct c as [|[|[|c]]]; cbn [xph cfg].
      * apply X11.
      * eapply progress_evstep_trans. 1: apply X12p. apply YR.
      * eapply progress_evstep_trans. 1: apply X13p. apply YR.
      * eapply progress_evstep_trans. 1: apply XYp. apply yend_spec.
    + cbn [xph]. specialize (IH (3+m) j).
      destruct (xph c (3+m) j).
      * eapply progress_trans. 1: apply XXp. exact IH.
      * eapply halts_evstep. 1: exact IH. apply XX.
Qed.

Lemma next_spec s :
  match next s with
  | Some s' => cfg s -->+ cfg s'
  | None => halts tm (cfg s)
  end.
Proof.
  destruct s as [a b|c d|x y|x y]; cbn [next].
  - apply (xph_spec b 0 a).
  - destruct c as [|c]; cbn [cfg].
    + apply Q1p.
    + eapply progress_evstep_trans. 1: apply QYp. apply yend_spec.
  - destruct y as [|y].
    + destruct x as [|[|x]]; cbn [cfg].
      * apply R00p.
      * apply R10p.
      * eapply progress_evstep_trans. 1: apply RYp. apply yend_spec.
    + destruct x as [|[|x]]; cbn [cfg]; (eapply progress_evstep_trans; [apply RZs|]).
      * replace (S (2 * S y)) with (S (2 + 2*y)) by lia. apply Z0.
      * replace (S (2 * S y)) with (S (2 + 2*y)) by lia. apply Z1.
      * follow ZY. replace (S (2 * S y)) with (S (2 + 2*y)) by lia. apply yend_spec.
  - destruct x as [|[|[|x]]]; cbn [cfg]; (eapply progress_evstep_trans; [apply SZs|]).
    + apply Zp0.
    + apply Zp1.
    + apply Zp2.
    + follow ZpY. apply yend_spec.
Qed.

Lemma init_cfg : c0 -->* cfg (aR 1 0).
Proof. apply init. Qed.

Theorem reduction : halts tm c0 <-> iter_halts next (aR 1 0).
Proof.
  rewrite (halts_evstep_iff _ _ _ init_cfg).
  apply halts_iff with (P := fun _ => True).
  - intros s _. pose proof (next_spec s) as H. destruct (next s); auto.
  - exact I.
Qed.

(* ---------- orbit form and halting set ---------- *)

Fixpoint orb (x : anc) (n : nat) : option anc :=
  match n with
  | O => Some x
  | S n0 => match orb x n0 with Some h => next h | None => None end
  end.

Definition orbit n := orb (aR 1 0) n.

Lemma orb_S x n: orb x (S n) = match orb x n with Some h => next h | None => None end.
Proof. reflexivity. Qed.

Lemma orb_shift x y: next x = Some y -> forall m, orb y m = orb x (S m).
Proof.
  intros Hx m. induction m.
  - change (orb x 1%nat) with (next x). rewrite Hx. reflexivity.
  - rewrite orb_S. rewrite IHm. rewrite (orb_S x (S m)). reflexivity.
Qed.

Lemma iter_halts_orb x: iter_halts next x <-> exists n, orb x n = None.
Proof.
  split.
  - induction 1 as [x Hx|x y Hx _ [n IH]].
    + exists 1%nat. change (next x = None). exact Hx.
    + exists (S n). rewrite <- (orb_shift x y Hx). exact IH.
  - intros [n Hn]. gen x. induction n; intros x Hn.
    + discriminate.
    + destruct (next x) as [y|] eqn:Ex.
      * apply iter_halts_S with y; [exact Ex|].
        apply IHn. rewrite (orb_shift x y Ex). exact Hn.
      * apply iter_halts_O. exact Ex.
Qed.

Theorem reduction_orbit: halts tm c0 <-> exists n, orbit n = None.
Proof. rewrite reduction. apply iter_halts_orb. Qed.

Lemma xph_None c : forall m j, xph c m j = None <-> c = S j.
Proof.
  induction c as [|c IH]; intros m j.
  - destruct j; cbn; split; congruence.
  - destruct j as [|j].
    + destruct c as [|[|[|c]]]; cbn; split; congruence.
    + cbn [xph]. rewrite IH. lia.
Qed.

(* the only halting anchor is P(a,a), a >= 1  (aP a (S a)) *)
Lemma next_None s : next s = None <-> exists a, s = aP a (S a).
Proof.
  destruct s as [a b|[|c] d|[|[|x]] y|[|[|[|x]]] y]; cbn [next];
    try (split; [discriminate | intros [? H]; discriminate H]).
  rewrite xph_None. split.
  - intros ->. eauto.
  - intros [a' H]. injection H as -> ->. reflexivity.
Qed.

Lemma iter_halts_hit x: iter_halts next x <-> exists n a, orb x n = Some (aP a (S a)).
Proof.
  split.
  - induction 1 as [x Hx|x y Hx _ [n [a IH]]].
    + apply next_None in Hx. destruct Hx as [a ->]. exists 0%nat, a. reflexivity.
    + exists (S n), a. rewrite <- (orb_shift x y Hx). exact IH.
  - intros [n [a Hn]]. apply iter_halts_orb. exists (S n).
    rewrite orb_S, Hn. apply next_None. eauto.
Qed.

(* halts iff the anchor orbit of R(1,0) reaches some P(a,a) *)
Theorem reduction_hits: halts tm c0 <-> exists n a, orbit n = Some (aP a (S a)).
Proof. rewrite reduction. apply iter_halts_hit. Qed.

(* sanity: first anchors of the direct run: R(1,0) Q(1,1) P(1,3) R(4,1) Q(3,2) Q(5,1) Q(7,0) R(2,8) P(2,16) P(7,8) R(20,2) *)
Example orbit_check:
  orbit 1 = Some (aQ 0 1) /\ orbit 2 = Some (aP 0 3) /\ orbit 3 = Some (aR 4 1) /\
  orbit 4 = Some (aQ 2 2) /\ orbit 7 = Some (aR 2 8) /\ orbit 8 = Some (aP 1 16) /\
  orbit 9 = Some (aP 6 8) /\ orbit 10 = Some (aR 20 2).
Proof. repeat split; reflexivity. Qed.

Check reduction.
Check reduction_orbit.
Check reduction_hits.
Print Assumptions reduction.
Print Assumptions reduction_orbit.
Print Assumptions reduction_hits.
