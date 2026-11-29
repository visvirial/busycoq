From BusyCoq Require Import Individual62.
(* Generic framework for the "3N - c*2^k" climb/overflow anchor maps
   (machines 167198 = 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE and
   87254 = 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE, see CollatzReduction_inst.v).

   Shape of the macro dynamics:
     level configurations  L c x   (c = inner counter value, x = free length)
     anchor configurations C N
       C N           -->*  L c0 N                        (entry)
       L c x         -->*  L (next c) (x - cost c)      if cost c + m <= x     (climb)
       L c hx        halts                               (halting level)
       L c x         -->*  C (ov c x)                    if x < cost c + m, x <> hx  (overflow)
   The anchor map N -> N' (None = halts) is  anchor N := climb (S N) c0 N.
   Affine instance: next c = (a1+1) c + beta, cost c = p c + q, which gives
   closed forms with (a1+1)^k for the counter, the span and the halting set.
   Only the reduction  halts <-> orbit hits the halting set  is proven, not non-halting. *)
Require Import Lia.
Require Import Arith.
Local Open Scope nat_scope.

(* ====================================================================== *)
(* 1. orbits of an option-valued map                                       *)
(* ====================================================================== *)

Section Orbit.
Variable A : Type.
Variable f : A -> option A.

(* orbit n x = n-th iterate, None as soon as a halt (f = None) was hit *)
Fixpoint orbit (n : nat) (x : A) : option A :=
  match n with
  | O => Some x
  | S n0 => match f x with Some y => orbit n0 y | None => None end
  end.

Lemma orbit_S_last n : forall x,
  orbit (S n) x = match orbit n x with Some y => f y | None => None end.
Proof.
  induction n as [|n IH]; intro x.
  - cbn. destruct (f x); reflexivity.
  - change (orbit (S (S n)) x) with
      (match f x with Some y => orbit (S n) y | None => None end).
    change (orbit (S n) x) with
      (match f x with Some y => orbit n y | None => None end).
    destruct (f x) as [y|]; [ apply IH | reflexivity ].
Qed.

Lemma iter_halts_orbit x :
  iter_halts f x <-> exists n y, orbit n x = Some y /\ f y = None.
Proof.
  split.
  - intro I. induction I as [x E | x y E I [n [M [O HM]]]].
    + exists 0%nat, x. split; [ reflexivity | exact E ].
    + exists (S n), M. split; [ | exact HM ]. cbn. rewrite E. exact O.
  - intros [n [M [O HM]]]. revert x O.
    induction n as [|n IHn]; intros x O.
    + cbn in O. inversion O; subst. constructor. exact HM.
    + cbn in O. destruct (f x) as [y|] eqn:E; [ | discriminate ].
      eapply iter_halts_S; [ exact E | ]. apply IHn. exact O.
Qed.

Lemma iter_halts_orbit_None x :
  iter_halts f x <-> exists n, orbit n x = None.
Proof.
  rewrite iter_halts_orbit. split.
  - intros [n [y [O E]]]. exists (S n). rewrite orbit_S_last, O. exact E.
  - intros [n O]. revert x O. induction n as [|n IH]; intros x O.
    + discriminate.
    + cbn in O. destruct (f x) as [y|] eqn:E.
      * destruct (IH y O) as [n' [z [O' E']]].
        exists (S n'), z. cbn. rewrite E. auto.
      * exists 0%nat, x. auto.
Qed.

End Orbit.

Arguments orbit {A} f n x.

(* ====================================================================== *)
(* 2. generic climb / overflow map                                         *)
(* ====================================================================== *)

Section Climb.
Variables (next cost : nat -> nat) (m hx : nat) (ov : nat -> nat -> nat).

(* climb from level counter c with free length x *)
Fixpoint climb (fuel c x : nat) : option nat :=
  match fuel with
  | O => None
  | S f =>
    if cost c + m <=? x then climb f (next c) (x - cost c)
    else if x =? hx then None else Some (ov c x)
  end.

(* anchor map started at counter c0 *)
Definition anchor (c0 N : nat) : option nat := climb (S N) c0 N.

(* counter after k climbs, and total length consumed by k climbs *)
Fixpoint lvl (k c : nat) : nat :=
  match k with
  | O => c
  | S k0 => lvl k0 (next c)
  end.

Fixpoint span (k c : nat) : nat :=
  match k with
  | O => 0
  | S k0 => cost c + span k0 (next c)
  end.

Hypothesis cost_pos : forall c, 1 <= cost c.

Lemma span_ge k : forall c, k <= span k c.
Proof.
  induction k as [|k IH]; intro c; cbn [span]; [ lia | ].
  specialize (IH (next c)). specialize (cost_pos c). lia.
Qed.

(* the result does not depend on the fuel, once fuel > x *)
Lemma climb_fuel f1 : forall f2 c x, x < f1 -> x < f2 -> climb f1 c x = climb f2 c x.
Proof.
  induction f1 as [|f1 IH]; intros f2 c x H1 H2; [ lia | ].
  destruct f2 as [|f2]; [ lia | ].
  cbn [climb]. destruct (Nat.leb_spec (cost c + m) x) as [L|L].
  - apply IH; specialize (cost_pos c); lia.
  - reflexivity.
Qed.

(* iteration of the climb: k levels are passed when the remainder r keeps m <= r *)
Lemma climb_span k : forall c x f, m <= x ->
  climb (f + k) c (x + span k c) = climb f (lvl k c) x.
Proof.
  induction k as [|k IH]; intros c x f Hx.
  - cbn [span lvl]. replace (f+0) with f by lia. replace (x+0) with x by lia. reflexivity.
  - replace (f + S k) with (S (f + k)) by lia.
    cbn [climb span lvl].
    destruct (Nat.leb_spec (cost c + m) (x + (cost c + span k (next c)))) as [L|L]; [ | lia ].
    replace (x + (cost c + span k (next c)) - cost c) with (x + span k (next c)) by lia.
    apply IH. exact Hx.
Qed.

(* one step at a level where no climb is possible *)
Lemma climb_top f c x : x < cost c + m ->
  climb (S f) c x = if x =? hx then None else Some (ov c x).
Proof.
  intro H. cbn [climb]. destruct (Nat.leb_spec (cost c + m) x); [ lia | reflexivity ].
Qed.

Hypothesis hx_lo : m <= hx.
Hypothesis hx_hi : forall c, hx < cost c + m.

(* halting set of the climb in closed form: x = hx + span k c *)
Lemma climb_None_iff f : forall c x, x < f ->
  (climb f c x = None <-> exists k, x = hx + span k c).
Proof.
  intros c x Hf. split.
  - revert c x Hf. induction f as [|f IH]; intros c x Hf E; [ lia | ].
    cbn [climb] in E. destruct (Nat.leb_spec (cost c + m) x) as [L|L].
    + destruct (IH (next c) (x - cost c) ltac:(specialize (cost_pos c); lia) E) as [k Hk].
      exists (S k). cbn [span]. lia.
    + destruct (Nat.eqb_spec x hx) as [Ex|Ex]; [ | discriminate ].
      exists 0%nat. cbn [span]. lia.
  - intros [k Hk].
    rewrite (climb_fuel f (S x + k) c x Hf) by lia.
    replace (climb (S x + k) c x) with (climb (S x + k) c (hx + span k c))
      by (rewrite <- Hk; reflexivity).
    rewrite climb_span by exact hx_lo.
    rewrite climb_top by apply hx_hi.
    rewrite Nat.eqb_refl. reflexivity.
Qed.

(* the value of the anchor map in closed form: final level k, remainder r *)
Lemma climb_Some_iff f : forall c x y, x < f ->
  (climb f c x = Some y <->
   exists k r, x = r + span k c /\ (k = 0 \/ m <= r) /\ r < cost (lvl k c) + m /\
               r <> hx /\ y = ov (lvl k c) r).
Proof.
  intros c x y Hf. split.
  - revert c x Hf. induction f as [|f IH]; intros c x Hf E; [ lia | ].
    cbn [climb] in E. destruct (Nat.leb_spec (cost c + m) x) as [L|L].
    + destruct (IH (next c) (x - cost c) ltac:(specialize (cost_pos c); lia) E)
        as [k [r [H1 [H2 [H3 [H4 H5]]]]]].
      exists (S k), r. cbn [span lvl]. repeat split; try assumption; [ lia | ].
      right. destruct H2 as [H2|H2]; [ subst k; cbn [span] in H1; lia | exact H2 ].
    + destruct (Nat.eqb_spec x hx) as [Ex|Ex]; [ discriminate | ].
      inversion E; subst y.
      exists 0%nat, x. cbn [span lvl]. repeat split; auto; lia.
  - intros [k [r [H1 [H2 [H3 [H4 H5]]]]]].
    destruct f as [|f]; [ lia | ].
    destruct H2 as [H2|H2].
    + subst k. cbn [span lvl] in *. replace x with r by lia.
      rewrite climb_top by exact H3.
      destruct (Nat.eqb_spec r hx); [ contradiction | ]. subst y. reflexivity.
    + rewrite (climb_fuel (S f) (S x + k) c x Hf) by lia.
      replace (climb (S x + k) c x) with (climb (S x + k) c (r + span k c))
        by (rewrite <- H1; reflexivity).
      rewrite climb_span by exact H2.
      rewrite climb_top by exact H3.
      destruct (Nat.eqb_spec r hx); [ contradiction | ]. subst y. reflexivity.
Qed.

Theorem anchor_None_iff c0 N : anchor c0 N = None <-> exists k, N = hx + span k c0.
Proof. unfold anchor. apply climb_None_iff. lia. Qed.

Theorem anchor_Some_iff c0 N N' :
  anchor c0 N = Some N' <->
  exists k r, N = r + span k c0 /\ (k = 0 \/ m <= r) /\ r < cost (lvl k c0) + m /\
              r <> hx /\ N' = ov (lvl k c0) r.
Proof. unfold anchor. apply climb_Some_iff. lia. Qed.

End Climb.

(* ====================================================================== *)
(* 3. affine counters: next c = (a1+1) c + beta, cost c = p c + q          *)
(* ====================================================================== *)

Section Affine.
Variables a1 beta p q : nat.

Definition aff_next (c : nat) : nat := (a1+1)*c + beta.
Definition aff_cost (c : nat) : nat := p*c + q.

(* (alpha-1) c_k + beta = ((alpha-1) c_0 + beta) alpha^k *)
Lemma lvl_closed k : forall c,
  a1 * lvl aff_next k c + beta = (a1*c + beta) * (a1+1)^k.
Proof.
  induction k as [|k IH]; intro c.
  - cbn. lia.
  - cbn [lvl]. rewrite IH. unfold aff_next. rewrite Nat.pow_succ_r'. ring.
Qed.

(* (alpha-1)^2 span_k + p K + (alpha-1) p beta k = p K alpha^k + (alpha-1)^2 q k,
   K = (alpha-1) c_0 + beta *)
Lemma span_closed k : forall c,
  a1*a1 * span aff_next aff_cost k c + p*(a1*c+beta) + a1*p*beta*k
  = p*(a1*c+beta)*(a1+1)^k + a1*a1*q*k.
Proof.
  induction k as [|k IH]; intro c.
  - cbn. lia.
  - cbn [span]. specialize (IH (aff_next c)).
    unfold aff_next, aff_cost in *. rewrite Nat.pow_succ_r'.
    replace (a1 * ((a1 + 1) * c + beta) + beta) with ((a1+1)*(a1*c+beta)) in IH by ring.
    nia.
Qed.

(* the doubling case alpha = 2, a1 = 1 *)
Lemma lvl_closed2 k c : a1 = 1 -> lvl aff_next k c + beta = (c + beta) * 2^k.
Proof. intro E. pose proof (lvl_closed k c) as H. rewrite E in H. cbn [Nat.add] in H. lia. Qed.

Lemma span_closed2 k c : a1 = 1 ->
  span aff_next aff_cost k c + p*(c+beta) + p*beta*k = p*(c+beta)*2^k + q*k.
Proof. intro E. pose proof (span_closed k c) as H. rewrite E in H. cbn [Nat.add] in H. lia. Qed.

Variables (m hx : nat) (ov : nat -> nat -> nat).
Hypothesis q_pos : 1 <= q.
Hypothesis hx_lo : m <= hx.
Hypothesis hx_hi : hx < q + m.

Lemma aff_cost_pos c : 1 <= aff_cost c.
Proof. unfold aff_cost. lia. Qed.

Lemma aff_hx_hi c : hx < aff_cost c + m.
Proof. unfold aff_cost. lia. Qed.

(* closed form of the halting set, alpha >= 2 *)
Theorem aff_anchor_None_iff c0 N : 1 <= a1 ->
  anchor aff_next aff_cost m hx ov c0 N = None <->
  exists k, a1*a1*N + p*(a1*c0+beta) + a1*p*beta*k
            = a1*a1*hx + p*(a1*c0+beta)*(a1+1)^k + a1*a1*q*k.
Proof.
  intro Ha.
  rewrite (anchor_None_iff _ _ _ _ _ aff_cost_pos hx_lo aff_hx_hi).
  split.
  - intros [k Hk]. exists k. pose proof (span_closed k c0). subst N. nia.
  - intros [k Hk]. exists k. pose proof (span_closed k c0) as Hs.
    assert (E : a1*a1*N = a1*a1*(hx + span aff_next aff_cost k c0)) by nia.
    apply Nat.mul_cancel_l in E; [ exact E | nia ].
Qed.

Theorem aff_anchor_None_iff2 c0 N : a1 = 1 ->
  anchor aff_next aff_cost m hx ov c0 N = None <->
  exists k, N + p*(c0+beta) + p*beta*k = hx + p*(c0+beta)*2^k + q*k.
Proof.
  intro Ha. rewrite aff_anchor_None_iff by lia. rewrite Ha. cbn [Nat.add].
  split; intros [k Hk]; exists k; lia.
Qed.

End Affine.

(* ====================================================================== *)
(* 4. from machine rules to the reduction  halts <-> orbit hits None       *)
(* ====================================================================== *)

Section Machine.
Variable tm : TM.
Variables (L : nat -> nat -> Q * tape) (C : nat -> Q * tape).
Variables (J Pinv : nat -> Prop).
Variables (next cost : nat -> nat) (m hx : nat) (ov : nat -> nat -> nat).
Variables (lv0 N0 : nat).

Hypothesis cost_pos : forall c, 1 <= cost c.
Hypothesis Hinit : c0 -[ tm ]->* C N0.
Hypothesis HP0 : Pinv N0.
Hypothesis Hentry : forall N, Pinv N -> C N -[ tm ]->* L lv0 N /\ J N.
Hypothesis Hup : forall c x, J x -> cost c + m <= x ->
  L c x -[ tm ]->* L (next c) (x - cost c) /\ J (x - cost c).
Hypothesis Hhalt : forall c, halts tm (L c hx).
Hypothesis Hov : forall c x, J x -> x < cost c + m -> x <> hx ->
  L c x -[ tm ]->* C (ov c x) /\ Pinv (ov c x).
(* the cycle C N -> ... -> C N' must make progress somewhere *)
Hypothesis Hprog :
  (forall N, Pinv N -> C N -[ tm ]->+ L lv0 N) \/
  (forall c x, J x -> x < cost c + m -> x <> hx -> L c x -[ tm ]->+ C (ov c x)).

Lemma climb_run f : forall c x, J x -> x < f ->
  match climb next cost m hx ov f c x with
  | Some y => exists c' x', L c x -[ tm ]->* L c' x' /\ J x' /\
                x' < cost c' + m /\ x' <> hx /\ y = ov c' x'
  | None => halts tm (L c x)
  end.
Proof.
  induction f as [|f IH]; intros c x Jx Hf; [ lia | ].
  cbn [climb]. destruct (Nat.leb_spec (cost c + m) x) as [Le|Lt].
  - destruct (Hup c x Jx Le) as [R J'].
    specialize (IH (next c) (x - cost c) J' ltac:(specialize (cost_pos c); lia)).
    destruct (climb next cost m hx ov f (next c) (x - cost c)) as [y|].
    + destruct IH as [c' [x' [R' Rest]]]. exists c', x'. split; [ | exact Rest ].
      eapply evstep_trans; [ exact R | exact R' ].
    + eapply halts_evstep; [ exact IH | exact R ].
  - destruct (Nat.eqb_spec x hx) as [E|E].
    + subst x. apply Hhalt.
    + exists c, x. split; [ apply evstep_refl | auto ].
Qed.

Lemma anchor_step N : Pinv N ->
  match anchor next cost m hx ov lv0 N with
  | Some N' => C N -[ tm ]->+ C N' /\ Pinv N'
  | None => halts tm (C N)
  end.
Proof.
  intro HN. destruct (Hentry N HN) as [E JN].
  pose proof (climb_run (S N) lv0 N JN ltac:(lia)) as R.
  unfold anchor. destruct (climb next cost m hx ov (S N) lv0 N) as [y|].
  - destruct R as [c' [x' [R [Jx [Lt [Ne ->]]]]]].
    destruct (Hov c' x' Jx Lt Ne) as [O Po]. split; [ | exact Po ].
    destruct Hprog as [P1|P2].
    + eapply progress_evstep_trans; [ apply P1, HN | ].
      eapply evstep_trans; [ exact R | exact O ].
    + eapply evstep_progress_trans; [ eapply evstep_trans; [ exact E | exact R ] | ].
      apply P2; assumption.
  - eapply halts_evstep; [ exact R | exact E ].
Qed.

Theorem gen_reduction : halts tm c0 <-> iter_halts (anchor next cost m hx ov lv0) N0.
Proof.
  rewrite (halts_evstep_iff _ _ _ Hinit).
  apply halts_iff with (C := C) (P := Pinv).
  - exact anchor_step.
  - exact HP0.
Qed.

Theorem gen_reduction_orbit :
  halts tm c0 <-> exists n M, orbit (anchor next cost m hx ov lv0) n N0 = Some M /\
                              anchor next cost m hx ov lv0 M = None.
Proof. rewrite gen_reduction. apply iter_halts_orbit. Qed.

Theorem gen_reduction_orbit_None :
  halts tm c0 <-> exists n, orbit (anchor next cost m hx ov lv0) n N0 = None.
Proof. rewrite gen_reduction. apply iter_halts_orbit_None. Qed.

Hypothesis hx_lo : m <= hx.
Hypothesis hx_hi : forall c, hx < cost c + m.

(* halts iff the orbit of N0 meets {hx + span k lv0} *)
Theorem gen_reduction_closed :
  halts tm c0 <-> exists n M k, orbit (anchor next cost m hx ov lv0) n N0 = Some M /\
                                M = hx + span next cost k lv0.
Proof.
  rewrite gen_reduction_orbit. split.
  - intros [n [M [O HM]]].
    apply (anchor_None_iff _ _ _ _ _ cost_pos hx_lo hx_hi) in HM.
    destruct HM as [k Hk]. exists n, M, k. auto.
  - intros [n [M [k [O Hk]]]]. exists n, M. split; [ exact O | ].
    apply (anchor_None_iff _ _ _ _ _ cost_pos hx_lo hx_hi). exists k. exact Hk.
Qed.

End Machine.

Check gen_reduction.
Check gen_reduction_closed.
Check aff_anchor_None_iff.
Print Assumptions iter_halts_orbit_None.
Print Assumptions anchor_None_iff.
Print Assumptions anchor_Some_iff.
Print Assumptions span_closed.
Print Assumptions aff_anchor_None_iff.
Print Assumptions aff_anchor_None_iff2.
Print Assumptions gen_reduction_orbit.
Print Assumptions gen_reduction_orbit_None.
Print Assumptions gen_reduction_closed.
