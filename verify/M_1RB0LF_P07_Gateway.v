(* Part 7 of the 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF development: right-end arrival excursions (gateway).
   Lines 4999-5848 of the original single file; see M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF.v. *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require Export M_1RB0LF_P03_Deep.

Open Scope list.

(* ===== Right-end part merged from scratch_re_gateway.v ===== *)
(* Right-end ARRIVAL EXCURSIONS of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF.
   Each lemma ar_X_w covers one excursion shape that reaches the gateway
   (the 0 just left of the trailing run 1^t): the head enters the cell p in state X
   coming from the left, the tape from p on is  w 0 1^t 0^inf,  and the head comes
   back to the cell p-1 (the top of the arbitrary side l) in state F (A for the
   tiny-tape shapes of the first visits), never reading l.
   ar_X_w_pre runs from the entry to the first gateway arrival; ar_X_w then applies
   the corresponding gw_Y_xyz lemma of the main file and finishes by es.
   ar_X_w holds for all t >= K (written K+t); ar_X_w_tN are the concrete small runs.
   Shapes were collected (tools_1RB0LF/rightend/arrival, macro_arr + exc.py + gen.py)
   from all 306 gateway arrivals of: the full machine to 1.05e15 steps, the fresh
   0101 subtree (A-first and B-first, 1e7 visits each) and the real L5 subtree of
   group 60000 (A 2e7, B 3e7 visits); every real excursion is an instance (t = its
   trailing run) checked bit for bit. *)

(* entry B, arrival A 010 (K_A), exit A; seen with t in [1]; all arrivals (state w3 / last step) A010/E1 *)
Lemma ar_B_101_pre (l:side) t:
  l {{B}}> [1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_101 (l:side) t:
  l {{B}}> [1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_101_t1 (l:side):
  l {{B}}> [1;0;1;0;1] *> const 0 -->+
  l <{{A}} [1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_101_t2 (l:side):
  l {{B}}> [1;0;1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit A; seen with t in [2]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_101001_pre (l:side) t:
  l {{B}}> [1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_101001 (l:side) t:
  l {{B}}> [1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_101001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_101001_t1 (l:side):
  l {{B}}> [1;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{A}} [1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_101001_t2 (l:side):
  l {{B}}> [1;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 21, 22]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_A_00101101_pre (l:side) t:
  l {{A}}> [0;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_00101101 (l:side) t:
  l {{A}}> [0;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_00101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_00101101_t1 (l:side):
  l {{A}}> [0;0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_00101101_t2 (l:side):
  l {{A}}> [0;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 010 (K_A), exit F; seen with t in [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 22]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_B_0101101_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_0101101 (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_0101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_0101101_t1 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_0101101_t2 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 22]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_A_01101_pre (l:side) t:
  l {{A}}> [0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01101 (l:side) t:
  l {{A}}> [0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01101_t1 (l:side):
  l {{A}}> [0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01101_t2 (l:side):
  l {{A}}> [0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit F; seen with t in [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 18, 19, 20, 23]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_010101001_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010101001 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010101001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010101001_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010101001_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 100 (K_B1), exit F; seen with t in [5, 6, 7, 20, 24]; all arrivals (state w3 / last step) B100/B1 *)
Lemma ar_B_01001011_pre (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01001011 (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01001011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;1;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01001011_t1 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01001011_t2 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit F; seen with t in [4, 5, 19, 20, 23]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_01001001_pre (l:side) t:
  l {{B}}> [0;1;0;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01001001 (l:side) t:
  l {{B}}> [0;1;0;0;1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01001001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[1;0;1;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01001001_t1 (l:side):
  l {{B}}> [0;1;0;0;1;0;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01001001_t2 (l:side):
  l {{B}}> [0;1;0;0;1;0;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 010 (K_A), exit F; seen with t in [5, 6, 20, 24]; all arrivals (state w3 / last step) A010/E1 *)
Lemma ar_B_010111101_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;0;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010111101 (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;1;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010111101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0;0;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010111101_t1 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;1;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010111101_t2 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;1;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 010 (K_B1), exit F; seen with t in [1, 4, 5, 6, 7]; all arrivals (state w3 / last step) B010/B1 *)
Lemma ar_B_01010101_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01010101 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01010101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_010 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01010101_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01010101_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [1, 2, 3, 5, 7, 17]; all arrivals (state w3 / last step) A010/E1 *)
Lemma ar_A_01010101_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01010101 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01010101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01010101_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01010101_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 101 (K_B0), exit F; seen with t in [1, 2, 3, 4, 5, 7, 8, 9, 10, 19]; all arrivals (state w3 / last step) B101/A0 *)
Lemma ar_B_010111011_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010111011 (l:side) t:
  l {{B}}> [0;1;0;1;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010111011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010111011_t1 (l:side):
  l {{B}}> [0;1;0;1;1;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010111011_t2 (l:side):
  l {{B}}> [0;1;0;1;1;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 000 (K_B1), exit F; seen with t in [1, 2, 3, 4, 6, 7, 8, 17, 18]; all arrivals (state w3 / last step) B000/B1 *)
Lemma ar_B_010010111_pre (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010010111 (l:side) t:
  l {{B}}> [0;1;0;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010010111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;1;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010010111_t1 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010010111_t2 (l:side):
  l {{B}}> [0;1;0;0;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 000 (K_B1), exit F; seen with t in [2, 7, 21, 25]; all arrivals (state w3 / last step) B000/B1 *)
Lemma ar_A_01010111_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01010111 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01010111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01010111_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01010111_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 110 (K_A), exit F; seen with t in [2, 3, 10, 13]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_A_011101101_pre (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_011101101 (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_011101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_011101101_t1 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_011101101_t2 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 100 (K_B1), exit F; seen with t in [6]; all arrivals (state w3 / last step) B100/B1 A110/E1 *)
Lemma ar_A_011101011_pre (l:side) t:
  l {{A}}> [0;1;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;0;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_011101011 (l:side) t:
  l {{A}}> [0;1;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_011101011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;0;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_011101011_t1 (l:side):
  l {{A}}> [0;1;1;1;0;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1;0;0;1;0;1;1;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_011101011_t2 (l:side):
  l {{A}}> [0;1;1;1;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 101 (K_B0), exit F; seen with t in [10]; all arrivals (state w3 / last step) B101/A0 *)
Lemma ar_A_010101010_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_010101010 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_010101010_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_010101010_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_010101010_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;0;1;0;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 100 (K_B1), exit F; seen with t in [6]; all arrivals (state w3 / last step) B100/B1 A110/E1 *)
Lemma ar_A_01101011_pre (l:side) t:
  l {{A}}> [0;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01101011 (l:side) t:
  l {{A}}> [0;1;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01101011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01101011_t2 (l:side):
  l {{A}}> [0;1;1;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 101 (K_B0), exit F; seen with t in [6]; all arrivals (state w3 / last step) B101/A0 *)
Lemma ar_B_01011011_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01011011 (l:side) t:
  l {{B}}> [0;1;0;1;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01011011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[1;0;1;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01011011_t1 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01011011_t2 (l:side):
  l {{B}}> [0;1;0;1;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 010 (K_B1), exit F; seen with t in [3, 7]; all arrivals (state w3 / last step) B010/B1 *)
Lemma ar_A_01110111_pre (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_01110111 (l:side) t:
  l {{A}}> [0;1;1;1;0;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_01110111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_010 (l <* <[1;0;1;0;1]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_01110111_t1 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_01110111_t2 (l:side):
  l {{A}}> [0;1;1;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 0 (K_B1), exit A; seen with t in [1]; all arrivals (state w3 / last step) B0/B1 *)
Lemma ar_B_1 (l:side) t:
  l {{B}}> [1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof. es. Qed.

Lemma ar_B_1_t1 (l:side):
  l {{B}}> [1;0;1] *> const 0 -->+
  l <{{A}} [1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_1_t2 (l:side):
  l {{B}}> [1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;1] *> const 0.
Proof. execute. Qed.

(* entry E, arrival A 110 (K_A), exit A; seen with t in [1]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_E_1001_pre (l:side) t:
  l {{E}}> [1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_E_1001 (l:side) t:
  l {{E}}> [1;0;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_E_1001_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_E_1001_t1 (l:side):
  l {{E}}> [1;0;0;1;0;1] *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_E_1001_t2 (l:side):
  l {{E}}> [1;0;0;1;0;1;1] *> const 0 -->+
  l <{{A}} [1;0;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 010 (K_B1), exit F; seen with t in [1]; all arrivals (state w3 / last step) B010/B1 B010/B1 *)
Lemma ar_B_11110111_pre (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;1;0] *> [1]^^(5+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;1;0] {{B}}> [0] *> [1]^^(t+5) *> const 0.
Proof. es. Qed.

Lemma ar_B_11110111 (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;1;0] *> [1]^^(5+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;1;0] *> [1]^^(t+1) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_11110111_pre l t) | ].
  replace (t+5) with (3+(t+2)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_010 (l <* <[0;0;1;0;1]) (t+2)) | ].
  first [ (replace (t+2+1) with (t+1) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_11110111_t1 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_11110111_t2 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_11110111_t3 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_11110111_t4 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;1;0;1;1;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 101 (K_B0), exit F; seen with t in [1]; all arrivals (state w3 / last step) B101/A0 A110/E1 *)
Lemma ar_B_110101010_pre (l:side) t:
  l {{B}}> [1;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;1;0;1] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_110101010 (l:side) t:
  l {{B}}> [1;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_110101010_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_101 (l <* <[0;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+1) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_110101010_t1 (l:side):
  l {{B}}> [1;1;0;1;0;1;0;1;0;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_110101010_t2 (l:side):
  l {{B}}> [1;1;0;1;0;1;0;1;0;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 110 (K_A), exit F; seen with t in [1]; all arrivals (state w3 / last step) A110/E1 *)
Lemma ar_B_111101101_pre (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;1;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_111101101 (l:side) t:
  l {{B}}> [1;1;1;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_111101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_110 (l <* <[0;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_111101101_t1 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_111101101_t2 (l:side):
  l {{B}}> [1;1;1;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival A 010 (K_A), exit F; seen with t in [2, 15]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_A_010101101_pre (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_010101101 (l:side) t:
  l {{A}}> [0;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_010101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_010101101_t1 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_010101101_t2 (l:side):
  l {{A}}> [0;1;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival C 100 (K_C), exit F; seen with t in [4]; all arrivals (state w3 / last step) C100/B0 *)
Lemma ar_B_010101010_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;0] {{C}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010101010 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;0;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0] *> [1]^^(t+5) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010101010_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_C_100 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+7) with (t+5) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010101010_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010101010_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;0;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;1;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 010 (K_A), exit F; seen with t in [9]; all arrivals (state w3 / last step) A010/E1 D000/D1 A110/E1 *)
Lemma ar_B_110101101_pre (l:side) t:
  l {{B}}> [1;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[0;0;1;0;1;0;0;1;0] {{A}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_110101101 (l:side) t:
  l {{B}}> [1;1;0;1;0;1;1;0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0] *> [1]^^(t+4) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_110101101_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_A_010 (l <* <[0;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+4) with (t+4) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_110101101_t1 (l:side):
  l {{B}}> [1;1;0;1;0;1;1;0;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_110101101_t2 (l:side):
  l {{B}}> [1;1;0;1;0;1;1;0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;1;1;0;1;1;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry E, arrival A 0 (K_A), exit F; seen with t in [1]; all arrivals (state w3 / last step) A0/E1 *)
Lemma ar_E_1 (l:side) t:
  l {{E}}> [1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0] *> [1]^^(t+4) *> const 0.
Proof. es. Qed.

Lemma ar_E_1_t1 (l:side):
  l {{E}}> [1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_E_1_t2 (l:side):
  l {{E}}> [1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival A 10 (K_A), exit F; seen with t in [2]; all arrivals (state w3 / last step) A10/E1 *)
Lemma ar_B_01 (l:side) t:
  l {{B}}> [0;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;0;1;0] *> [1]^^(t+4) *> const 0.
Proof. es. Qed.

Lemma ar_B_01_t1 (l:side):
  l {{B}}> [0;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01_t2 (l:side):
  l {{B}}> [0;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;1;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 100 (K_B1), exit F; seen with t in [10, 21]; all arrivals (state w3 / last step) B100/B1 *)
Lemma ar_B_010101011_pre (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;1;0;1;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_010101011 (l:side) t:
  l {{B}}> [0;1;0;1;0;1;0;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0] *> [1]^^(t+2) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_010101011_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_100 (l <* <[1;0;1;0;1;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+2) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_010101011_t1 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;0;1;0;0;1;0;1;1;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_010101011_t2 (l:side):
  l {{B}}> [0;1;0;1;0;1;0;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;1;0;0;1;0;1] *> const 0.
Proof. execute. Qed.

(* entry B, arrival B 000 (K_B1), exit F; seen with t in [9]; all arrivals (state w3 / last step) B000/B1 A110/E1 *)
Lemma ar_B_01011111_pre (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;1;0;0;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_B_01011111 (l:side) t:
  l {{B}}> [0;1;0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_B_01011111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;1;0;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_B_01011111_t1 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;1;0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_B_01011111_t2 (l:side):
  l {{B}}> [0;1;0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.

(* entry A, arrival B 000 (K_B1), exit F; seen with t in [9]; all arrivals (state w3 / last step) B000/B1 A110/E1 *)
Lemma ar_A_011111_pre (l:side) t:
  l {{A}}> [0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <* <[1;0;0;0;0;0] {{B}}> [0] *> [1]^^(t+3) *> const 0.
Proof. es. Qed.

Lemma ar_A_011111 (l:side) t:
  l {{A}}> [0;1;1;1;1;1;0] *> [1]^^(3+t) *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0] *> [1]^^(t+3) *> const 0.
Proof.
  eapply progress_trans; [ exact (ar_A_011111_pre l t) | ].
  replace (t+3) with (3+(t+0)) by lia.
  eapply progress_evstep_trans; [ exact (gw_B_000 (l <* <[1;0;0]) (t+0)) | ].
  first [ (replace (t+0+2) with (t+3) by lia; apply evstep_refl) | es ].
Qed.

Lemma ar_A_011111_t1 (l:side):
  l {{A}}> [0;1;1;1;1;1;0;1] *> const 0 -->+
  l <{{F}} [0;0;1;0;1;0;0;1;0;1;1;1;0;1] *> const 0.
Proof. execute. Qed.

Lemma ar_A_011111_t2 (l:side):
  l {{A}}> [0;1;1;1;1;1;0;1;1] *> const 0 -->+
  l <{{F}} [0;1;0;1;0;1;0;0;0;1;0;1;1] *> const 0.
Proof. execute. Qed.
