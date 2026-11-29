(* 10442  1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD : macro rules, anchor map stepf on (Y,j,c), reduction modulo NoStuck.
   Notes: tools_triage/reduction/10442/notes.md *)
From BusyCoq Require Import Individual62.
Require Import Lia.
Require Import ZArith.
Require Import String.
Definition tm := Eval compute in (TM_from_str "1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD").
Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).
Open Scope list.
(* canonical configuration  Y 1 [B]1 (01)^j 1^c 0^inf ; the side l is Y (nearest cell first) *)
Definition C (l : side) (j c : nat) := l <* [1] {{B}}> [1] *> [0;1]^^j *> [1]^^c *> const 0.

Lemma ones_shift n (b : side) : [1;1]^^n *> 1 >> b = 1 >> [1;1]^^n *> b.
Proof. induction n; cbn; [reflexivity|]. rewrite IHn. reflexivity. Qed.
Lemma pow2 (xs : list sym) i : xs^^(i*2) = (xs ++ xs)^^i.
Proof. rewrite lpow_mul. cbn. rewrite List.app_nil_r. reflexivity. Qed.
Lemma pow2' (xs : list sym) i : xs^^(i*2+1) = (xs ++ xs)^^i ++ xs.
Proof. rewrite lpow_add, pow2. cbn. rewrite List.app_nil_r. reflexivity. Qed.
Ltac ones := repeat rewrite lpow_mul; change ([1]^^2) with [1;1]; repeat rewrite lpow_shift2; repeat rewrite ones_shift.
Ltac rot := repeat rewrite lpow_shift1; ones.
Ltac solve_it := do 4 (try (execute_with_shift_rule; rot)).

Lemma P1 l j : C l j 1 -->+ C (l <* [0;1]^^j <* [1]) 1 0.
Proof. unfold C. execute_with_shift_rule. Qed.

Lemma H l j c : C (l <* [0;0]) j (c+2) -->+ C l (j+2) c.
Proof. unfold C. rewrite (Nat.add_comm c 2). execute_with_shift_rule. Qed.

Lemma G l j c : C (l <* [1;0;1;0]) j (c+2) -->+ C l (j+3) c.
Proof. unfold C. rewrite (Nat.add_comm c 2). execute_with_shift_rule. Qed.

Lemma Gp l i d : C (l <* [1;1;0;1;0;1;0]) (i*2+1) (d+3) -->+ C l (i*2+6) d.
Proof. unfold C. rewrite (Nat.add_comm d 3). rewrite pow2', (lpow_add _ (i*2) 6), pow2. solve_it. Qed.

Lemma T0 l j : C (l <* [1;0]) j 0 -->+ C l 1 (j*2+2).
Proof. unfold C. execute_with_shift_rule. ones. execute. Qed.

Lemma T11 l j : C (l <* [1;1]) j 0 -->+ C l 0 (j*2+4).
Proof. unfold C. execute_with_shift_rule. ones. execute. Qed.

Lemma Tz5 l j : C (l <* [0;0;0;0;0]) j 0 -->+ C l 1 (j*2+5).
Proof. unfold C. execute_with_shift_rule. ones. execute. Qed.

Lemma HALT2_run l j : C (l <* [0;0;1]) j 0 -->* l {{D}}> [1]^^(7+j*2) *> const 0.
Proof. unfold C. execute_with_shift_rule. ones. execute. Qed.

Lemma HALT2 l j : halts tm (C (l <* [0;0;1]) j 0).
Proof. eapply halts_evstep; [ | apply HALT2_run ]. apply halted_halts. constructor. Qed.

Lemma EXo l i d : C (l <* [0;0;0;0;0;0;0;0] <* [1]) (i*2+1) (d+3) -->+ C (l <* [0;1]^^(i*2+6) <* [0]^^(d+1)) 1 0.
Proof. unfold C. rewrite (Nat.add_comm d 3). rewrite pow2', (lpow_add _ (i*2) 6), pow2. solve_it. Qed.

Lemma EXe2 l i : C (l <* [0;0;0;0;0;0;0;0] <* [1]) (i*2) 2 -->+ C (l <* [0;1]^^(i*2+5) <* [1]) 1 0.
Proof. unfold C. rewrite lpow_add, !pow2. solve_it. Qed.

Lemma Z1 l i d : C (l <* [0;0;0;0;0;0;0;0;0;0] <* [1]) (i*2) (d+3) -->+ C l (i*2+7) d.
Proof. unfold C. rewrite (Nat.add_comm d 3). rewrite (lpow_add _ (i*2) 7), !pow2. solve_it. Qed.

Lemma Z2 l i : C (l <* [0;0;0;0;0;0;0;0;0;0;0;0;0] <* [1]) (i*2+1) 2 -->+ C l 1 (i*4+19).
Proof. unfold C. rewrite pow2'. solve_it. Qed.

Lemma Xa l i d : C (l <* [1;1;0]) (i*2) (d+3) -->+ C (l <* [0;1]^^(i*2+2) <* [0]^^(d+1)) 1 0.
Proof. unfold C. rewrite (Nat.add_comm d 3). rewrite lpow_add, !pow2. solve_it. Qed.

Lemma Xb l i : C (l <* [1;1;0;0;0;0;0;0]) (i*2) 2 -->+ C l 1 (i*4+11).
Proof. unfold C. rewrite !pow2. solve_it. Qed.

Lemma Xc l i : C (l <* [1;1;0]) (i*2+1) 2 -->+ C (l <* [0;1]^^(i*2+3) <* [1]) 1 0.
Proof. unfold C. rewrite pow2', lpow_add, pow2. solve_it. Qed.

Lemma Xd l i d : C (l <* [1;1;0;0;0]) (i*2+1) (d+3) -->+ C l (i*2+5) d.
Proof. unfold C. rewrite (Nat.add_comm d 3). rewrite pow2', (lpow_add _ (i*2) 5), pow2. solve_it. Qed.

Lemma M1 l a j c : C (l <* [0;0] <* [0;1]^^(a+1) <* [0;0]) j (c+4) -->+ C l (j+a+5) c.
Proof. replace (j+a+5) with (a+5+j) by lia. unfold C. rewrite (Nat.add_comm c 4). rewrite !lpow_add. execute_with_shift_rule. Qed.

Lemma M2 l a j c : C (l <* [0;0] <* [0;1]^^(a+1) <* [1;0;1;1]) j (c+2) -->+ C l (j+a+5) c.
Proof. replace (j+a+5) with (a+5+j) by lia. unfold C. rewrite (Nat.add_comm c 2). rewrite !lpow_add. solve_it. Qed.

Lemma M2p l a j c : C (l <* [1;0;1;0] <* [0;1]^^(a+1) <* [1;0;1;1]) j (c+2) -->+ C l (j+a+6) c.
Proof. replace (j+a+6) with (a+6+j) by lia. unfold C. rewrite (Nat.add_comm c 2). rewrite !lpow_add. solve_it. Qed.

Lemma M3 l a j c : C (l <* [1;0;1;0] <* [0;1]^^(a+1) <* [0;0]) j (c+4) -->+ C l (j+a+6) c.
Proof. replace (j+a+6) with (a+6+j) by lia. unfold C. rewrite (Nat.add_comm c 4). rewrite !lpow_add. solve_it. Qed.

Lemma init : c0 -->* C (const 0) 1 3.
Proof. unfold C. do 8 step. finish. Qed.


(* ===================================================================== *)
(* Anchor map on states (ys, j, c) :  K (ys,j,c) = C (ys *> 0^inf) j c    *)
(* ys = the left part Y, nearest cell first; cells beyond ys are blank.   *)
(* ===================================================================== *)

Definition sd (ys : list sym) : side := ys *> const 0.
Definition st := (list sym * nat * nat)%type.
Definition K (s : st) : Q * tape := let '(ys, j, c) := s in C (sd ys) j c.

Inductive res := Next (s : st) | Halt | Stuck.

Definition sym_eqb (a b : sym) : bool :=
  match a, b with S0, S0 | S1, S1 => true | _, _ => false end.

(* pref p ys = Some r  <->  the tape sd ys starts with p (blank cells beyond ys count as 0) *)
Fixpoint pref (p ys : list sym) : option (list sym) :=
  match p with
  | [] => Some ys
  | x :: p' =>
    match ys with
    | [] => match x with S0 => pref p' [] | S1 => None end
    | y :: ys' => if sym_eqb x y then pref p' ys' else None
    end
  end.

Lemma pref_spec p : forall ys r, pref p ys = Some r -> sd ys = p *> sd r.
Proof.
  induction p as [|x p IH]; intros ys r E; cbn in E.
  - inversion E; subst. reflexivity.
  - destruct ys as [|y ys].
    + destruct x; [|discriminate]. apply IH in E.
      transitivity (S0 >> sd []).
      * unfold sd. cbn. apply const_unfold.
      * change ((S0 :: p) *> sd r) with (S0 >> (p *> sd r)). rewrite <- E. reflexivity.
    + destruct (sym_eqb x y) eqn:Ex; [|discriminate].
      assert (x = y) by (destruct x, y; cbn in Ex; congruence). subst y.
      apply IH in E. change (sd (x :: ys)) with (x >> sd ys). rewrite E. reflexivity.
Qed.

Lemma sd_app xs ys : sd (xs ++ ys) = xs *> sd ys.
Proof. unfold sd. apply Str_app_assoc. Qed.

(* maximal run of [0;1] pairs (nearest first) = "10"-blocks left of the head *)
Fixpoint strip01 (fuel : nat) (ys : list sym) : nat * list sym :=
  match fuel with
  | O => (0%nat, ys)
  | Datatypes.S f =>
    match ys with
    | S0 :: S1 :: r => let (a, r') := strip01 f r in (Datatypes.S a, r')
    | _ => (0%nat, ys)
    end
  end.

Lemma strip01_spec f : forall ys a r, strip01 f ys = (a, r) -> ys = [0;1]^^a ++ r.
Proof.
  induction f as [|f IH]; intros ys a r E; cbn in E.
  - inversion E; reflexivity.
  - destruct ys as [|[] [|[] r0]]; try (inversion E; reflexivity).
    destruct (strip01 f r0) as [a' r'] eqn:E'. inversion E; subst.
    apply IH in E'. subst r0. reflexivity.
Qed.

Definition merge (post pre : list sym) (dj : nat) (ys : list sym) (j : nat) : option (list sym * nat) :=
  match pref post ys with
  | None => None
  | Some r1 =>
    match strip01 (List.length r1) r1 with
    | (O, _) => None
    | (Datatypes.S a, r2) =>
      match pref pre r2 with
      | None => None
      | Some r3 => Some (r3, j + a + dj)
      end
    end
  end.

Lemma merge_spec post pre dj ys j r j' : merge post pre dj ys j = Some (r, j') ->
  exists a, sd ys = post *> [0;1]^^(a+1) *> pre *> sd r /\ j' = j + a + dj.
Proof.
  unfold merge. destruct (pref post ys) as [r1|] eqn:E1; [|discriminate].
  destruct (strip01 (List.length r1) r1) as [[|a] r2] eqn:E2; [discriminate|].
  destruct (pref pre r2) as [r3|] eqn:E3; [|discriminate].
  intro E. inversion E; subst. exists a. split; [|reflexivity].
  apply pref_spec in E1. apply pref_spec in E3. apply strip01_spec in E2.
  rewrite E1, E2, sd_app, E3. rewrite Nat.add_1_r. reflexivity.
Qed.

Definition z8  : list sym := [1;0;0;0;0;0;0;0;0].
Definition z10 : list sym := [1;0;0;0;0;0;0;0;0;0;0].
Definition z13 : list sym := [1;0;0;0;0;0;0;0;0;0;0;0;0;0].

(* c = c2 + 2, no merge applies *)
Definition step2 (ys : list sym) (j c2 : nat) : res :=
  let i := Nat.div2 j in
  if Nat.even j then
    match c2 with
    | O =>
      match pref z8 ys with Some r => Next ([1] ++ [0;1]^^(i*2+5) ++ r, 1%nat, 0%nat) | None =>          (* EXe2 *)
      match pref [1;1;0;0;0;0;0;0] ys with Some r => Next (r, 1%nat, i*4+11) | None =>              (* Xb *)
      match pref [1;0;1;0] ys with Some r => Next (r, j+3, 0%nat) | None =>                         (* G *)
      match pref [0;0] ys with Some r => Next (r, j+2, 0%nat) | None => Stuck end end end end       (* H *)
    | Datatypes.S d =>
      match pref z10 ys with Some r => Next (r, i*2+7, d) | None =>                             (* Z1 *)
      match pref [1;1;0] ys with Some r => Next ([0]^^(d+1) ++ [0;1]^^(i*2+2) ++ r, 1%nat, 0%nat) | None => (* Xa *)
      match pref [1;0;1;0] ys with Some r => Next (r, j+3, c2) | None =>                        (* G *)
      match pref [0;0] ys with Some r => Next (r, j+2, c2) | None => Stuck end end end end      (* H *)
    end
  else
    match c2 with
    | O =>
      match pref z13 ys with Some r => Next (r, 1%nat, i*4+19) | None =>                            (* Z2 *)
      match pref [1;1;0] ys with Some r => Next ([1] ++ [0;1]^^(i*2+3) ++ r, 1%nat, 0%nat) | None =>     (* Xc *)
      match pref [1;0;1;0] ys with Some r => Next (r, j+3, 0%nat) | None =>                         (* G *)
      match pref [0;0] ys with Some r => Next (r, j+2, 0%nat) | None => Stuck end end end end       (* H *)
    | Datatypes.S d =>
      match pref z8 ys with Some r => Next ([0]^^(d+1) ++ [0;1]^^(i*2+6) ++ r, 1%nat, 0%nat) | None =>  (* EXo *)
      match pref [1;1;0;1;0;1;0] ys with Some r => Next (r, i*2+6, d) | None =>                 (* Gp *)
      match pref [1;1;0;0;0] ys with Some r => Next (r, i*2+5, d) | None =>                     (* Xd *)
      match pref [1;0;1;0] ys with Some r => Next (r, j+3, c2) | None =>                        (* G *)
      match pref [0;0] ys with Some r => Next (r, j+2, c2) | None => Stuck end end end end end  (* H *)
    end.

Definition stepf (s : st) : res :=
  let '(ys, j, c) := s in
  match c with
  | O =>
    match pref [0;0;1] ys with Some _ => Halt | None =>                                         (* HALT2 *)
    match pref [0;0;0;0;0] ys with Some r => Next (r, 1%nat, j*2+5) | None =>                       (* Tz5 *)
    match pref [1;0] ys with Some r => Next (r, 1%nat, j*2+2) | None =>                             (* T0 *)
    match pref [1;1] ys with Some r => Next (r, 0%nat, j*2+4) | None => Stuck end end end end       (* T11 *)
  | Datatypes.S O => Next ([1] ++ [0;1]^^j ++ ys, 1%nat, 0%nat)                                                      (* P1 *)
  | Datatypes.S (Datatypes.S c2) =>
    match (if 2 <=? c2 then merge [0;0] [0;0] 5 ys j else None) with
    | Some (r, j') => Next (r, j', c2 - 2) | None =>                                            (* M1 *)
    match merge [1;0;1;1] [0;0] 5 ys j with
    | Some (r, j') => Next (r, j', c2) | None =>                                                (* M2 *)
    match merge [1;0;1;1] [1;0;1;0] 6 ys j with
    | Some (r, j') => Next (r, j', c2) | None =>                                                (* M2p *)
    match (if 2 <=? c2 then merge [0;0] [1;0;1;0] 6 ys j else None) with
    | Some (r, j') => Next (r, j', c2 - 2) | None =>                                            (* M3 *)
    step2 ys j c2 end end end end
  end.

Lemma ev2 j : Nat.even j = true -> j = Nat.div2 j * 2.
Proof. intro E. pose proof (Nat.div2_odd j) as D. unfold Nat.odd in D. rewrite E in D. cbn in D. lia. Qed.
Lemma od2 j : Nat.even j = false -> j = Nat.div2 j * 2 + 1.
Proof. intro E. pose proof (Nat.div2_odd j) as D. unfold Nat.odd in D. rewrite E in D. cbn in D. lia. Qed.

Ltac pr E := apply pref_spec in E; cbn [K]; rewrite E.

Lemma step2_spec ys j c2 : match step2 ys j c2 with
  | Next s' => C (sd ys) j (c2+2) -->+ K s'
  | Halt => halts tm (C (sd ys) j (c2+2))
  | Stuck => True end.
Proof.
  unfold step2. remember (Nat.div2 j) as i eqn:Ei.
  destruct (Nat.even j) eqn:Ej.
  - assert (Hj : j = i*2) by (subst i; apply ev2; exact Ej).
    destruct c2 as [|d].
    + destruct (pref z8 ys) as [r|] eqn:E.
      { apply pref_spec in E. cbn [K]. rewrite E, Hj, !sd_app. exact (EXe2 (sd r) i). }
      destruct (pref [1;1;0;0;0;0;0;0] ys) as [r|] eqn:E2.
      { apply pref_spec in E2. cbn [K]. rewrite E2, Hj. exact (Xb (sd r) i). }
      destruct (pref [1;0;1;0] ys) as [r|] eqn:E3.
      { apply pref_spec in E3. cbn [K]. rewrite E3. exact (G (sd r) j 0). }
      destruct (pref [0;0] ys) as [r|] eqn:E4; [|exact I].
      { apply pref_spec in E4. cbn [K]. rewrite E4. exact (H (sd r) j 0). }
    + replace (S d + 2) with (d+3) by lia.
      destruct (pref z10 ys) as [r|] eqn:E.
      { apply pref_spec in E. cbn [K]. rewrite E, Hj. exact (Z1 (sd r) i d). }
      destruct (pref [1;1;0] ys) as [r|] eqn:E2.
      { apply pref_spec in E2. cbn [K]. rewrite E2, Hj, !sd_app. exact (Xa (sd r) i d). }
      destruct (pref [1;0;1;0] ys) as [r|] eqn:E3.
      { apply pref_spec in E3. cbn [K]. rewrite E3. replace (d+3) with (S d + 2) by lia. exact (G (sd r) j (S d)). }
      destruct (pref [0;0] ys) as [r|] eqn:E4; [|exact I].
      { apply pref_spec in E4. cbn [K]. rewrite E4. replace (d+3) with (S d + 2) by lia. exact (H (sd r) j (S d)). }
  - assert (Hj : j = i*2+1) by (subst i; apply od2; exact Ej).
    destruct c2 as [|d].
    + destruct (pref z13 ys) as [r|] eqn:E.
      { apply pref_spec in E. cbn [K]. rewrite E, Hj. exact (Z2 (sd r) i). }
      destruct (pref [1;1;0] ys) as [r|] eqn:E2.
      { apply pref_spec in E2. cbn [K]. rewrite E2, Hj, !sd_app. exact (Xc (sd r) i). }
      destruct (pref [1;0;1;0] ys) as [r|] eqn:E3.
      { apply pref_spec in E3. cbn [K]. rewrite E3. exact (G (sd r) j 0). }
      destruct (pref [0;0] ys) as [r|] eqn:E4; [|exact I].
      { apply pref_spec in E4. cbn [K]. rewrite E4. exact (H (sd r) j 0). }
    + replace (S d + 2) with (d+3) by lia.
      destruct (pref z8 ys) as [r|] eqn:E.
      { apply pref_spec in E. cbn [K]. rewrite E, Hj, !sd_app. exact (EXo (sd r) i d). }
      destruct (pref [1;1;0;1;0;1;0] ys) as [r|] eqn:E2.
      { apply pref_spec in E2. cbn [K]. rewrite E2, Hj. exact (Gp (sd r) i d). }
      destruct (pref [1;1;0;0;0] ys) as [r|] eqn:E5.
      { apply pref_spec in E5. cbn [K]. rewrite E5, Hj. exact (Xd (sd r) i d). }
      destruct (pref [1;0;1;0] ys) as [r|] eqn:E3.
      { apply pref_spec in E3. cbn [K]. rewrite E3. replace (d+3) with (S d + 2) by lia. exact (G (sd r) j (S d)). }
      destruct (pref [0;0] ys) as [r|] eqn:E4; [|exact I].
      { apply pref_spec in E4. cbn [K]. rewrite E4. replace (d+3) with (S d + 2) by lia. exact (H (sd r) j (S d)). }
Qed.

Lemma step_spec s : match stepf s with
  | Next s' => K s -->+ K s'
  | Halt => halts tm (K s)
  | Stuck => True end.
Proof.
  destruct s as [[ys j] c]. unfold stepf. cbn [K].
  destruct c as [|[|c2]].
  - destruct (pref [0;0;1] ys) as [r|] eqn:E.
    { apply pref_spec in E. rewrite E. exact (HALT2 (sd r) j). }
    destruct (pref [0;0;0;0;0] ys) as [r|] eqn:E2.
    { apply pref_spec in E2. cbn [K]. rewrite E2. exact (Tz5 (sd r) j). }
    destruct (pref [1;0] ys) as [r|] eqn:E3.
    { apply pref_spec in E3. cbn [K]. rewrite E3. exact (T0 (sd r) j). }
    destruct (pref [1;1] ys) as [r|] eqn:E4; [|exact I].
    { apply pref_spec in E4. cbn [K]. rewrite E4. exact (T11 (sd r) j). }
  - cbn [K]. rewrite !sd_app. exact (P1 (sd ys) j).
  - destruct (2 <=? c2) eqn:Ec.
    + apply Nat.leb_le in Ec.
      destruct (merge [0;0] [0;0] 5 ys j) as [[r j']|] eqn:E.
      { apply merge_spec in E. destruct E as [a [E ->]]. cbn [K]. rewrite E.
        replace (S (S c2)) with ((c2-2)+4) by lia. exact (M1 (sd r) a j (c2-2)). }
      destruct (merge [1;0;1;1] [0;0] 5 ys j) as [[r j']|] eqn:E2.
      { apply merge_spec in E2. destruct E2 as [a [E2 ->]]. cbn [K]. rewrite E2.
        replace (S (S c2)) with (c2+2) by lia. exact (M2 (sd r) a j c2). }
      destruct (merge [1;0;1;1] [1;0;1;0] 6 ys j) as [[r j']|] eqn:E3.
      { apply merge_spec in E3. destruct E3 as [a [E3 ->]]. cbn [K]. rewrite E3.
        replace (S (S c2)) with (c2+2) by lia. exact (M2p (sd r) a j c2). }
      destruct (merge [0;0] [1;0;1;0] 6 ys j) as [[r j']|] eqn:E4.
      { apply merge_spec in E4. destruct E4 as [a [E4 ->]]. cbn [K]. rewrite E4.
        replace (S (S c2)) with ((c2-2)+4) by lia. exact (M3 (sd r) a j (c2-2)). }
      replace (S (S c2)) with (c2+2) by lia. apply step2_spec.
    + destruct (merge [1;0;1;1] [0;0] 5 ys j) as [[r j']|] eqn:E2.
      { apply merge_spec in E2. destruct E2 as [a [E2 ->]]. cbn [K]. rewrite E2.
        replace (S (S c2)) with (c2+2) by lia. exact (M2 (sd r) a j c2). }
      destruct (merge [1;0;1;1] [1;0;1;0] 6 ys j) as [[r j']|] eqn:E3.
      { apply merge_spec in E3. destruct E3 as [a [E3 ->]]. cbn [K]. rewrite E3.
        replace (S (S c2)) with (c2+2) by lia. exact (M2p (sd r) a j c2). }
      replace (S (S c2)) with (c2+2) by lia. apply step2_spec.
Qed.

(* ---------- orbit, halting set, reduction ---------- *)
Definition s0 : st := ([], 1%nat, 3%nat).
Lemma init_K : c0 -->* K s0.
Proof. exact init. Qed.

Fixpoint orbit (n : nat) (s : st) : option st :=
  match n with
  | O => Some s
  | Datatypes.S n0 => match stepf s with Next s' => orbit n0 s' | _ => None end
  end.

(* halting set: states whose next macro step is the halting rule HALT2 (c = 0, Y ends in 100) *)
Definition HaltSet (s : st) : Prop := stepf s = Halt.
(* the model is incomplete exactly on the states where no rule applies *)
Definition NoStuck (s : st) : Prop := forall n s', orbit n s = Some s' -> stepf s' <> Stuck.

Definition f (s : st) : option st := match stepf s with Next s' => Some s' | _ => None end.

Lemma NoStuck_next s s' : NoStuck s -> stepf s = Next s' -> NoStuck s'.
Proof. intros NS E n s'' O. apply (NS (Datatypes.S n)). cbn. rewrite E. exact O. Qed.

Lemma halts_iff_iter_f : NoStuck s0 -> (halts tm c0 <-> iter_halts f s0).
Proof.
  intro NS. rewrite (halts_evstep_iff _ _ _ init_K).
  apply halts_iff with (C := K) (P := NoStuck); [|exact NS].
  intros i Hi. pose proof (step_spec i) as Sp. unfold f.
  destruct (stepf i) as [s'| |] eqn:E.
  - split; [exact Sp | eapply NoStuck_next; eauto].
  - exact Sp.
  - exfalso. exact (Hi 0%nat i eq_refl E).
Qed.

Lemma iter_f_orbit s : NoStuck s -> (iter_halts f s <-> exists n s', orbit n s = Some s' /\ HaltSet s').
Proof.
  intro NS. split.
  - intro I. induction I as [x E | x y E I IH].
    + exists 0%nat, x. split; [reflexivity|]. unfold HaltSet. unfold f in E.
      destruct (stepf x) eqn:E'; try discriminate; [reflexivity|]. exfalso. exact (NS 0%nat x eq_refl E').
    + unfold f in E. destruct (stepf x) as [x'| |] eqn:E'; try discriminate. inversion E; subst x'.
      destruct (IH (NoStuck_next _ _ NS E')) as [n [s' [O HS]]].
      exists (Datatypes.S n), s'. cbn. rewrite E'. auto.
  - intros [n [s' [O HS]]]. clear NS. revert s O.
    induction n as [|n IHn]; intros s O.
    + cbn in O. inversion O; subst. constructor. unfold f. rewrite HS. reflexivity.
    + cbn in O. destruct (stepf s) as [s1| |] eqn:E; try discriminate.
      eapply iter_halts_S; [unfold f; rewrite E; reflexivity|]. apply IHn. exact O.
Qed.

Theorem M10442_reduction :
  NoStuck s0 -> (halts tm c0 <-> exists n s, orbit n s0 = Some s /\ HaltSet s).
Proof. intro NS. rewrite (halts_iff_iter_f NS). apply iter_f_orbit. exact NS. Qed.

(* the halting direction needs no completeness hypothesis *)
Lemma orbit_halts n : forall s s', orbit n s = Some s' -> HaltSet s' -> halts tm (K s).
Proof.
  induction n as [|n IHn]; intros s s' O HS.
  - cbn in O. inversion O; subst. pose proof (step_spec s') as Sp. unfold HaltSet in HS. rewrite HS in Sp. exact Sp.
  - cbn in O. pose proof (step_spec s) as Sp. destruct (stepf s) as [s1| |]; try discriminate.
    eapply halts_evstep; [eapply IHn; eauto | apply progress_evstep; exact Sp].
Qed.

Corollary M10442_halt_if n s : orbit n s0 = Some s -> HaltSet s -> halts tm c0.
Proof. intros O HS. eapply halts_evstep; [eapply orbit_halts; eauto | exact init_K]. Qed.

Corollary M10442_nonhalt_if :
  (forall n s, orbit n s0 = Some s -> exists s', stepf s = Next s') -> ~ halts tm c0.
Proof.
  intros A Hh. assert (NS : NoStuck s0).
  { intros n s O E. destruct (A n s O) as [s' E']. congruence. }
  apply (M10442_reduction NS) in Hh. destruct Hh as [n [s [O HS]]].
  destruct (A n s O) as [s' E']. unfold HaltSet in HS. congruence.
Qed.

(* sanity checks against the python anchor map (anchor.py) *)
Definition jc (o : option st) : option (nat * nat * nat) :=
  match o with Some (ys, j, c) => Some (List.length ys, j, c) | None => None end.
Example orbit_1 : jc (orbit 1 s0) = Some (0%nat, 3%nat, 1%nat). Proof. vm_compute. reflexivity. Qed.
Example orbit_5 : jc (orbit 5 s0) = Some (19%nat, 1%nat, 0%nat). Proof. vm_compute. reflexivity. Qed.
Example orbit_100 : jc (orbit 100 s0) = Some (0%nat, 55%nat, 5%nat). Proof. vm_compute. reflexivity. Qed.
Example orbit_400 : jc (orbit 400 s0) = Some (0%nat, 93%nat, 321%nat). Proof. vm_compute. reflexivity. Qed.
Example orbit_1000 : jc (orbit 1000 s0) = Some (576%nat, 146%nat, 16%nat). Proof. vm_compute. reflexivity. Qed.
Example orbit_3000 : jc (orbit 3000 s0) = Some (0%nat, 1234%nat, 464%nat). Proof. vm_compute. reflexivity. Qed.

Check M10442_reduction.
Print Assumptions M10442_reduction.
