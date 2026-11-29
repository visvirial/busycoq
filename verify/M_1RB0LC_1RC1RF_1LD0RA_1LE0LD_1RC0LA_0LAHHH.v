From BusyCoq Require Import Individual62.

(* Machine 16113 = 1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LA---.
   Complete record-level reduction.

   A record is  cf l q r := (l *> 0^inf) <{{q}} (r *> 0^inf)  with q in {A,C,D,E}:
   the head has just moved left and reads hd l.  l and r are finite lists (index 0 next to
   the head) followed by blanks.  Every left move of the machine produces a record, and the
   map  rmap  sends a record to the next one (None = the machine halts before the next left
   move).  rmap is total on records and has 22 cases (see notes.md); it is proved here
   case by case, and the exact reduction is
       halts tm c0 <-> exists n x, orbit n init = Some x /\ H x,   H x := rmap x = None.
   Non-halting is NOT proven here. *)
Require Import Lia.
Require Import List.
Require Import String.

Definition tm := Eval compute in (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LA---").

Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

Open Scope list.

Definition rec := (list Sym * Q * list Sym)%type.

Definition cf (x : rec) : Q * tape :=
  match x with (l, q, r) => (l *> const 0) <{{q}} (r *> const 0) end.

(* ---- the right sweep of state C over 100-blocks, and its end cases ---- *)
Fixpoint cs (lam r : list Sym) {struct r} : option rec :=
  match r with
  | [] => Some (lam, D, [1])
  | 0 :: r' => Some (lam, D, 1 :: r')
  | 1 :: [] => Some (1 :: 1 :: 0 :: lam, D, [1])
  | 1 :: 0 :: [] => Some (1 :: 1 :: 0 :: lam, D, [1])
  | 1 :: 0 :: 0 :: r' => cs (1 :: 1 :: 0 :: lam) r'
  | 1 :: 1 :: r' => Some (0 :: lam, C, 0 :: r')
  | 1 :: 0 :: 1 :: [] => Some (1 :: 1 :: 0 :: lam, A, [])
  | 1 :: 0 :: 1 :: 0 :: r' => Some (1 :: 1 :: 0 :: lam, A, 0 :: r')
  | 1 :: 0 :: 1 :: 1 :: _ => None
  end.

(* state B moving right (entered from A reading 0) *)
Definition bs (lam r : list Sym) : option rec :=
  match r with
  | [] => cs (1 :: lam) []
  | 0 :: r' => cs (1 :: lam) r'
  | 1 :: [] => Some (1 :: lam, A, [])
  | 1 :: 0 :: r' => Some (1 :: lam, A, 0 :: r')
  | 1 :: 1 :: _ => None
  end.

Definition hd0 (l : list Sym) : Sym := match l with [] => 0 | s :: _ => s end.
Definition tl0 (l : list Sym) : list Sym := match l with [] => [] | _ :: l' => l' end.

(* the record map *)
Definition rmap (x : rec) : option rec :=
  match x with (l, q, r) =>
    match hd0 l, q with
    | 1, D => Some (tl0 l, D, 0 :: r)
    | 1, E => Some (tl0 l, A, 0 :: r)
    | 1, A => Some (tl0 l, C, 0 :: r)
    | 1, C => match r with
              | 1 :: r' => Some (0 :: tl0 l, C, 0 :: r')
              | _ => bs (1 :: 0 :: tl0 l) (tl0 r)
              end
    | 0, D => Some (tl0 l, E, 1 :: r)
    | 0, C => Some (tl0 l, D, 1 :: r)
    | 0, E => cs (1 :: tl0 l) r
    | 0, A => bs (1 :: tl0 l) r
    | _, _ => None
    end
  end.

Definition recq (x : rec) : Prop :=
  match x with (_, q, _) => q = A \/ q = C \/ q = D \/ q = E end.

(* ---- correctness of the pieces ---- *)

Lemma cf_nil_l q r : cf ([], q, r) = (const 0 <{{q}} (r *> const 0)).
Proof. reflexivity. Qed.

Lemma lcons (s : Sym) l : (s :: l) *> const 0 = s >> (l *> const 0).
Proof. reflexivity. Qed.

Lemma nil_const : ([] : list Sym) *> const 0 = const 0.
Proof. reflexivity. Qed.

Lemma const0 : const 0 = 0 >> const 0.
Proof. apply const_unfold. Qed.

Ltac rq := cbn; solve [ left; reflexivity | right; left; reflexivity
  | right; right; left; reflexivity | right; right; right; reflexivity ].

Definition okC (lam r : list Sym) (o : option rec) : Prop :=
  match o with
  | Some y => (lam *> const 0) {{C}}> (r *> const 0) -->+ cf y /\ recq y
  | None => halts tm ((lam *> const 0) {{C}}> (r *> const 0))
  end.

Lemma cs_ok : forall r lam, okC lam r (cs lam r).
Proof.
  fix IH 1. intros r lam.
  destruct r as [|[] r1].
  - (* [] *) cbn. split; [ | rq ].
    execute.
  - (* 0 :: r1 *) cbn. split; [ | rq ]. start_progress.
  - destruct r1 as [|[] r2].
    + (* [1] *) cbn. split; [ | rq ]. start_progress.
    + destruct r2 as [|[] r3].
      * (* [1;0] *) cbn. split; [ | rq ]. start_progress.
      * (* 1::0::0::r3 *)
        specialize (IH r3 (1 :: 1 :: 0 :: lam)).
        cbn [cs]. destruct (cs (1 :: 1 :: 0 :: lam) r3) as [y|] eqn:Ey; cbn [okC] in *.
        -- destruct IH as [IH1 IH2]. split; [ | exact IH2 ].
           cbn. eapply progress_trans; [ | exact IH1 ]. start_progress.
        -- cbn. eapply halts_evstep; [ exact IH | ]. execute.
      * destruct r3 as [|[] r4].
        -- (* [1;0;1] *) cbn. split; [ | rq ]. start_progress.
        -- (* 1::0::1::0::r4 *) cbn. split; [ | rq ]. start_progress.
        -- (* 1::0::1::1::r4 : halts *) cbn.
           eapply halts_evstep.
           2:{ step. step. step. finish. }
           apply halted_halts. constructor.
    + (* 1::1::r2 *) cbn. split; [ | rq ]. start_progress.
Qed.

Definition okB (lam r : list Sym) (o : option rec) : Prop :=
  match o with
  | Some y => (lam *> const 0) {{B}}> (r *> const 0) -->+ cf y /\ recq y
  | None => halts tm ((lam *> const 0) {{B}}> (r *> const 0))
  end.

(* B reads 0 and moves right into a C-sweep *)
Lemma B0C lam r o : okC (1 :: lam) r o -> okB lam (0 :: r) o.
Proof.
  destruct o as [y|]; cbn [okC okB].
  - intros [H1 H2]. split; [ | exact H2 ].
    eapply progress_trans; [ | exact H1 ]. start_progress.
  - intro H. eapply halts_evstep; [ exact H | ]. execute.
Qed.

Lemma bs_ok r lam : okB lam r (bs lam r).
Proof.
  destruct r as [|[] r1].
  - cbn [bs]. pose proof (cs_ok [] (1 :: lam)) as H.
    destruct (cs (1 :: lam) []) as [y|] eqn:E; cbn [okC okB] in *.
    + destruct H as [H1 H2]. split; [ | exact H2 ].
      eapply progress_trans; [ | exact H1 ]. start_progress.
    + eapply halts_evstep; [ exact H | ]. execute.
  - cbn [bs]. apply B0C. apply cs_ok.
  - destruct r1 as [|[] r2].
    + cbn. split; [ | rq ]. start_progress.
    + cbn. split; [ | rq ]. start_progress.
    + cbn. eapply halts_evstep.
      2:{ step. finish. }
      apply halted_halts. constructor.
Qed.

Lemma stepB c lam r : c -->+ (lam *> const 0) {{B}}> (r *> const 0) ->
  match bs lam r with Some y => c -->+ cf y /\ recq y | None => halts tm c end.
Proof.
  intro H0. pose proof (bs_ok r lam) as H. destruct (bs lam r) as [y|]; unfold okB in H.
  - destruct H as [H1 H2]. split; [ | exact H2 ]. eapply progress_trans; [ exact H0 | exact H1 ].
  - eapply halts_evstep; [ exact H | ]. apply progress_evstep. exact H0.
Qed.

Lemma stepC c lam r : c -->+ (lam *> const 0) {{C}}> (r *> const 0) ->
  match cs lam r with Some y => c -->+ cf y /\ recq y | None => halts tm c end.
Proof.
  intro H0. pose proof (cs_ok r lam) as H. destruct (cs lam r) as [y|]; unfold okC in H.
  - destruct H as [H1 H2]. split; [ | exact H2 ]. eapply progress_trans; [ exact H0 | exact H1 ].
  - eapply halts_evstep; [ exact H | ]. apply progress_evstep. exact H0.
Qed.

(* every record has exactly one successor (or halts) *)
Lemma rmap_ok x : recq x ->
  match rmap x with
  | Some y => cf x -->+ cf y /\ recq y
  | None => halts tm (cf x)
  end.
Proof.
  destruct x as [[l q] r]. intro Hq. cbn [recq] in Hq.
  destruct l as [|[] l1]; destruct Hq as [-> | [-> | [-> | ->]]]; cbn [rmap hd0 tl0].
  (* l = [] *)
  - apply stepB. cbn. start_progress.
  - split; [ | rq ]. cbn. start_progress.
  - split; [ | rq ]. cbn. start_progress.
  - apply stepC. cbn. start_progress.
  (* hd l = 0 *)
  - apply stepB. cbn. start_progress.
  - split; [ | rq ]. cbn. start_progress.
  - split; [ | rq ]. cbn. start_progress.
  - apply stepC. cbn. start_progress.
  (* hd l = 1 *)
  - split; [ | rq ]. cbn. start_progress.
  - destruct r as [|[] r1]; cbn [tl0].
    + apply stepB. cbn. start_progress.
    + apply stepB. cbn. start_progress.
    + split; [ | rq ]. cbn. start_progress.
  - split; [ | rq ]. cbn. start_progress.
  - split; [ | rq ]. cbn. start_progress.
Qed.

(* ---- init and the reduction ---- *)

Definition init : rec := ([1; 1], D, [1]).

Lemma init_ok : c0 -->* cf init.
Proof. unfold c0. cbn. execute. Qed.

Lemma halts_iff_iter : halts tm c0 <-> iter_halts rmap init.
Proof.
  rewrite (halts_evstep_iff _ _ _ init_ok).
  apply halts_iff with (C := cf) (P := recq).
  - intros i Hi. apply rmap_ok. exact Hi.
  - rq.
Qed.

Fixpoint orbit (n : nat) (x : rec) : option rec :=
  match n with
  | O => Some x
  | S n0 => match rmap x with Some y => orbit n0 y | None => None end
  end.

(* halting set *)
Definition H (x : rec) : Prop := rmap x = None.

Lemma iter_halts_orbit x : iter_halts rmap x <-> exists n y, orbit n x = Some y /\ H y.
Proof.
  split.
  - intro I. induction I as [x E | x y E I [n [M [O HM]]]].
    + exists 0%nat, x. split; [ reflexivity | exact E ].
    + exists (S n), M. split; [ | exact HM ]. cbn. rewrite E. exact O.
  - intros [n [M [O HM]]]. revert x O.
    induction n as [|n IHn]; intros x O.
    + cbn in O. inversion O; subst. constructor. exact HM.
    + cbn in O. destruct (rmap x) as [x'|] eqn:E; [ | discriminate ].
      eapply iter_halts_S; [ exact E | ]. apply IHn. exact O.
Qed.

Theorem M16113_reduction :
  halts tm c0 <-> exists n x, orbit n init = Some x /\ H x.
Proof.
  rewrite halts_iff_iter. apply iter_halts_orbit.
Qed.

(* the halting set only contains E/A records reading 0 and C records reading 1 *)
Lemma H_states l q r : recq (l, q, r) -> H (l, q, r) ->
  (hd0 l = 0 /\ (q = E \/ q = A)) \/ (hd0 l = 1 /\ q = C).
Proof.
  intros Hq Hh. cbn [recq] in Hq. unfold H in Hh.
  destruct l as [|[] l1]; destruct Hq as [-> | [-> | [-> | ->]]]; cbn in Hh;
    try discriminate; cbn; tauto.
Qed.

(* sanity checks against the Python model (verify_recmap.py): the record after 3 TM steps
   and later iterates *)
Example orbit_2 : orbit 2 init = Some ([], D, [0;0;1]).
Proof. reflexivity. Qed.

(* the 20000th record (TM time 39783), computed independently by rec/recmap.py *)
Example orbit_20000 : orbit 20000 init = Some ([0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1;0;1;1], C, [0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1;0;0;1]).
Proof. vm_compute. reflexivity. Qed.

Check M16113_reduction.
Print Assumptions cs_ok.
Print Assumptions rmap_ok.
Print Assumptions M16113_reduction.
