(* Part 11 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: reduction to the abstract machine, driver, hw1 halting.
   Lines 8169-9385 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P10_Lockstep.
Require Import QArith Qfield Lqa.
Close Scope Q_scope.

Open Scope list.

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
