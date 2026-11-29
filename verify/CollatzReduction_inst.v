From BusyCoq Require Import Individual62.
(* Instances of the framework CollatzReduction.v:
     167198 = 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE  (M_1RB1LC_..._HHH0RE.v)
     87254  = 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE  (M_1RB1RE_..._HHH0LE.v)
   For each machine:
   - the anchor map of the finished file equals the framework anchor map (pointwise),
   - the reduction is re-derived from gen_reduction_orbit using only the macro rules
     of the finished file (not its own reduction proof),
   - it is shown to agree with the reduction theorem stated in the finished file,
   - the closed halting set is re-derived from aff_anchor_None_iff2.
   The finished files are only Required, never modified. *)
From BusyCoq Require Import CollatzReduction.
From BusyCoq Require M_1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_HHH0RE.
From BusyCoq Require M_1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_HHH0LE.
Require Import Lia.
Require Import Arith.
Local Open Scope nat_scope.

Module M167 := M_1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_HHH0RE.
Module M87 := M_1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_HHH0LE.

(* ====================================================================== *)
(* 167198 : level (a, b) = P a b, anchor N = P 0 N                          *)
(*   a_{k+1} = 2 a_k + 5, a_0 = 0, cost 2a+8, m = 1, halt at b = 1,          *)
(*   overflow N' = 2a + 3b + 2, invariant: b odd                            *)
(* ====================================================================== *)

Definition next167 := aff_next 1 5.
Definition cost167 := aff_cost 2 8.
Definition ov167 (a b : nat) : nat := a*2 + b*3 + 2.
Definition A167 : nat -> option nat := anchor next167 cost167 1 1 ov167 0.

Lemma cost167_pos c : 1 <= cost167 c.
Proof. unfold cost167, aff_cost. lia. Qed.

Lemma climb167_eq fuel : forall f a b, b <= fuel -> b < f ->
  (let r := M167.climb fuel a b in
   if snd r =? 1 then None else Some (fst r * 2 + snd r * 3 + 2))
  = climb next167 cost167 1 1 ov167 f a b.
Proof.
  induction fuel as [|fuel IH]; intros f a b H1 H2;
    (destruct f as [|f]; [ lia | ]); cbn [M167.climb climb];
    unfold cost167, next167, aff_cost, aff_next.
  - replace b with 0 by lia.
    destruct (Nat.leb_spec (2*a+8+1) 0); [ lia | reflexivity ].
  - destruct (Nat.leb_spec (a*2+9) b) as [L1|L1];
      destruct (Nat.leb_spec (2*a+8+1) b) as [L2|L2]; try lia.
    + replace ((1+1)*a+5) with (a*2+5) by lia.
      replace (b - (2*a+8)) with (b - (a*2+8)) by lia.
      apply IH; lia.
    + reflexivity.
Qed.

Lemma anchor167_eq N : M167.anchor N = A167 N.
Proof. unfold M167.anchor, A167, anchor. apply climb167_eq; lia. Qed.

Lemma H167_eq N : M167.H N <-> A167 N = None.
Proof. unfold M167.H. rewrite anchor167_eq. reflexivity. Qed.

Lemma orbit167_eq n : forall N, M167.orbit n N = orbit A167 n N.
Proof.
  induction n as [|n IH]; intro N; [ reflexivity | ].
  cbn [M167.orbit orbit]. rewrite anchor167_eq.
  destruct (A167 N); [ apply IH | reflexivity ].
Qed.

(* the machine rules of the finished file, in the shape required by the framework *)
Lemma up167 c x : Nat.Odd x -> cost167 c + 1 <= x ->
  M167.P c x -[ M167.tm ]->* M167.P (next167 c) (x - cost167 c) /\ Nat.Odd (x - cost167 c).
Proof.
  unfold cost167, next167, aff_cost, aff_next. intros [t Ht] L. split.
  - replace (M167.P c x) with (M167.P c ((x - (2*c+8)) + c*2 + 8)) by (f_equal; lia).
    replace ((1+1)*c+5) with (c*2+5) by lia.
    apply M167.Inc.
  - exists (t-c-4). lia.
Qed.

Lemma ov167_plus c x : Nat.Odd x -> x < cost167 c + 1 -> x <> 1 ->
  M167.P c x -[ M167.tm ]->+ M167.P 0 (ov167 c x).
Proof.
  unfold cost167, ov167, aff_cost. intros [t Ht] L E.
  replace x with ((t-1)*2+3) by lia.
  replace (c*2+((t-1)*2+3)*3+2) with (c*2+(t-1)*6+11) by lia.
  apply M167.OvP. lia.
Qed.

Lemma ov167_star c x : Nat.Odd x -> x < cost167 c + 1 -> x <> 1 ->
  M167.P c x -[ M167.tm ]->* M167.P 0 (ov167 c x) /\ Nat.Odd (ov167 c x).
Proof.
  intros Hx L E. split.
  - apply progress_evstep. apply ov167_plus; assumption.
  - destruct Hx as [t Ht]. unfold ov167. exists (c+t*3+2). lia.
Qed.

(* the reduction, re-derived from the generic theorem *)
Theorem M167_generic :
  halts M167.tm c0 <-> exists n M, orbit A167 n 7 = Some M /\ A167 M = None.
Proof.
  unfold A167.
  apply (gen_reduction_orbit M167.tm M167.P (fun N => M167.P 0 N) Nat.Odd Nat.Odd
           next167 cost167 1 1 ov167 0 7).
  - exact cost167_pos.
  - exact M167.init.
  - exists 3. reflexivity.
  - intros N HN. split; [ apply evstep_refl | exact HN ].
  - exact up167.
  - intro c. apply M167.Halt.
  - exact ov167_star.
  - right. exact ov167_plus.
Qed.

(* agreement with the statement of the finished file *)
Lemma M167_agree :
  (exists n M, M167.orbit n 7 = Some M /\ M167.H M) <->
  (exists n M, orbit A167 n 7 = Some M /\ A167 M = None).
Proof.
  split; intros [n [M [O HM]]]; exists n, M;
    rewrite orbit167_eq, H167_eq in *; auto.
Qed.

Corollary M167198_reduction_via_framework :
  halts M167.tm c0 <-> exists n M, M167.orbit n 7 = Some M /\ M167.H M.
Proof. rewrite M167_agree. exact M167_generic. Qed.

(* closed halting set from the affine framework *)
Lemma H167_closed_generic N : A167 N = None <-> exists k, N + k*2 + 9 = 10 * 2^k.
Proof.
  unfold A167, next167, cost167.
  rewrite (aff_anchor_None_iff2 1 5 2 8 1 1 ov167 ltac:(lia) ltac:(lia) ltac:(lia) 0 N eq_refl).
  split; intros [k Hk]; exists k; lia.
Qed.

Lemma H167_closed_agree N :
  (exists k, N + k*2 + 9 = 10 * 2^k) <-> M167.H N.
Proof. rewrite H167_eq. symmetry. apply H167_closed_generic. Qed.

Corollary M167198_reduction_closed_via_framework :
  halts M167.tm c0 <-> exists n M k, M167.orbit n 7 = Some M /\ M + k*2 + 9 = 10 * 2^k.
Proof.
  rewrite M167_generic. split.
  - intros [n [M [O HM]]]. apply H167_closed_generic in HM. destruct HM as [k Hk].
    exists n, M, k. rewrite orbit167_eq. auto.
  - intros [n [M [k [O Hk]]]]. exists n, M. rewrite <- orbit167_eq.
    split; [ exact O | ]. apply H167_closed_generic. exists k. exact Hk.
Qed.

(* ====================================================================== *)
(* 87254 : level (c, h) = Ec (2h) c, anchor h = C h = Pc (2h)               *)
(*   k_{i+1} = 2 k_i + 4, k_0 = 1, cost k+3, m = 0, halt at h = 0,           *)
(*   overflow h' = k + 3h + 1, no invariant                                 *)
(* ====================================================================== *)

Definition next87 := aff_next 1 4.
Definition cost87 := aff_cost 1 3.
Definition ov87 (c h : nat) : nat := c + 3*h + 1.
Definition G87 : nat -> option nat := anchor next87 cost87 0 0 ov87 1.
Definition L87 (c h : nat) := M87.Ec (2*h) c.

Lemma cost87_pos c : 1 <= cost87 c.
Proof. unfold cost87, aff_cost. lia. Qed.

Lemma climb87_eq fuel : forall i h,
  M87.climb fuel i h = climb next87 cost87 0 0 ov87 fuel (M87.ki i) h.
Proof.
  induction fuel as [|fuel IH]; intros i h; [ reflexivity | ].
  cbn [M87.climb climb]. unfold cost87, next87, aff_cost, aff_next.
  destruct (Nat.leb_spec (M87.ki i + 3) h) as [L1|L1];
    destruct (Nat.leb_spec (1 * M87.ki i + 3 + 0) h) as [L2|L2]; try lia.
  - replace ((1+1) * M87.ki i + 4) with (M87.ki (S i)) by (cbn [M87.ki]; lia).
    replace (h - (1 * M87.ki i + 3)) with (h - (M87.ki i + 3)) by lia.
    apply IH.
  - destruct h; reflexivity.
Qed.

Lemma g87_eq h : M87.g h = G87 h.
Proof. unfold M87.g, G87, anchor. apply (climb87_eq (S h) 0 h). Qed.

Lemma orb87_eq n : forall x, M87.orb x n = orbit G87 n x.
Proof.
  induction n as [|n IH]; intro x; [ reflexivity | ].
  rewrite M87.orb_S, orbit_S_last, IH.
  destruct (orbit G87 n x); [ apply g87_eq | reflexivity ].
Qed.

Lemma up87 c x : True -> cost87 c + 0 <= x ->
  L87 c x -[ M87.tm ]->* L87 (next87 c) (x - cost87 c) /\ True.
Proof.
  unfold L87, cost87, next87, aff_cost, aff_next. intros _ L. split; [ | exact I ].
  replace (2*x) with (2*(x - (1*c+3)) + 2*c + 6) by lia.
  replace (x - (1*c+3)) with (x - (1*c+3)) by lia.
  replace ((1+1)*c+4) with (2*c+4) by lia.
  apply M87.Pass.
Qed.

Lemma ov87_star c x : True -> x < cost87 c + 0 -> x <> 0 ->
  L87 c x -[ M87.tm ]->* M87.C (ov87 c x) /\ True.
Proof.
  unfold L87, cost87, ov87, aff_cost, M87.C. intros _ L E. split; [ | exact I ].
  replace (2*(c+3*x+1)) with (2*c+6*x+2) by lia.
  apply M87.Ov. lia.
Qed.

Theorem M87_generic : halts M87.tm c0 <-> exists n, orbit G87 n 2 = None.
Proof.
  unfold G87.
  apply (gen_reduction_orbit_None M87.tm L87 M87.C (fun _ => True) (fun _ => True)
           next87 cost87 0 0 ov87 1 2).
  - exact cost87_pos.
  - exact M87.init_C.
  - exact I.
  - intros N _. split; [ apply M87.PE | exact I ].
  - exact up87.
  - intro c. exact (M87.Halt c).
  - exact ov87_star.
  - left. intros N _. apply M87.PEp.
Qed.

Lemma M87_agree :
  (exists n, M87.orbit n = None) <-> (exists n, orbit G87 n 2 = None).
Proof.
  unfold M87.orbit. split; intros [n O]; exists n; rewrite orb87_eq in *; exact O.
Qed.

Corollary M87254_reduction_via_framework : halts M87.tm c0 <-> exists n, M87.orbit n = None.
Proof. rewrite M87_agree. exact M87_generic. Qed.

Lemma M87_reduction_agree :
  iter_halts M87.g 2 <-> iter_halts G87 2.
Proof.
  rewrite (iter_halts_orbit_None _ M87.g), (iter_halts_orbit_None _ G87).
  assert (E : forall n x, orbit M87.g n x = orbit G87 n x).
  { induction n as [|n IH]; intro x; [ reflexivity | ].
    cbn [orbit]. rewrite g87_eq. destruct (G87 x); [ apply IH | reflexivity ]. }
  split; intros [n O]; exists n; rewrite E in *; exact O.
Qed.

(* closed halting set: h + k + 5 = 5 * 2^k, i.e. N = 2h = 10*2^k - 2k - 10 *)
Lemma H87_closed_generic h : G87 h = None <-> exists k, h + k + 5 = 5 * 2^k.
Proof.
  unfold G87, next87, cost87.
  rewrite (aff_anchor_None_iff2 1 4 1 3 0 0 ov87 ltac:(lia) ltac:(lia) ltac:(lia) 1 h eq_refl).
  split; intros [k Hk]; exists k; lia.
Qed.

Corollary M87254_reduction_closed_via_framework :
  halts M87.tm c0 <-> exists n h k, M87.orbit n = Some h /\ h + k + 5 = 5 * 2^k.
Proof.
  rewrite M87_generic. split.
  - intro O. apply (iter_halts_orbit_None _ G87) in O. apply iter_halts_orbit in O.
    destruct O as [n' [h [O HM]]]. apply H87_closed_generic in HM. destruct HM as [k Hk].
    exists n', h, k. unfold M87.orbit. rewrite orb87_eq. auto.
  - intros [n [h [k [O Hk]]]]. unfold M87.orbit in O. rewrite orb87_eq in O.
    apply (iter_halts_orbit_None _ G87), iter_halts_orbit. exists n, h. split; [ exact O | ].
    apply H87_closed_generic. exists k. exact Hk.
Qed.

(* sanity *)
Example A167_7 : A167 7 = Some 23. Proof. reflexivity. Qed.
Example G87_orbit : orbit G87 4 2 = Some 46. Proof. reflexivity. Qed.

Print Assumptions anchor167_eq.
Print Assumptions orbit167_eq.
Print Assumptions M167_generic.
Print Assumptions M167198_reduction_via_framework.
Print Assumptions H167_closed_generic.
Print Assumptions H167_closed_agree.
Print Assumptions M167198_reduction_closed_via_framework.
Print Assumptions g87_eq.
Print Assumptions orb87_eq.
Print Assumptions M87_generic.
Print Assumptions M87254_reduction_via_framework.
Print Assumptions M87_reduction_agree.
Print Assumptions H87_closed_generic.
Print Assumptions M87254_reduction_closed_via_framework.
