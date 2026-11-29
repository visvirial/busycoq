(* 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF (BB(6) holdout): rules, invariants and the
   reduction to an abstract machine.  This file proves rules only; it does not prove nonhalting.

   The development is split into the parts below (in dependency order).  This file collects
   all of them in Module TM_1RB0LF (by Include), so `Import TM_1RB0LF` exposes every name as
   before, and TM_1RB0LF.x is the same constant as M_1RB0LF_Pnn_<part>.x.
   Print Assumptions for all results: M_1RB0LF_Assumptions.v.

     P01_Level1
       level-1 phases, level interface, excursions, I->II transition, level lists and visits, level-1 groups
     P02_Rules
       Rules 0-14 (level-0 toggles, level-1 and level-k updates, level-1 runs, Rule 14)
     P03_Deep
       bottom / right end, child rebuild excursions, II->I of a type-A parent, B E,P1 digestion
     P04_Digest
       digestion visit rules (DIG-H/Q/C/E/P3O/P4O/P2rO, C-stage boundary rules)
     P05_Births
       right-end births, frontier orbit W0..W13, lifting, whole birth cycle
     P06_Automaton
       base shapes of the right-end automaton search
     P07_Gateway
       right-end arrival excursions (gateway)
     P08_Good
       Good invariant for the fresh-B orbit, Parts 1-11
     P09_Good5
       Good5 invariant, Parts A, A2, A3, B, Main5
     P10_Lockstep
       lockstep lemmas (MG6 frontier family, slopes) and dual analysis track A (P0 absorption, POP, P2 cone)
     P11_Reduction
       reduction to the abstract machine, driver, hw1 halting *)

From BusyCoq Require Import Individual62.
Require Import Lia PeanoNat.
Require Import String.
From BusyCoq Require M_1RB0LF_P01_Level1.
From BusyCoq Require M_1RB0LF_P02_Rules.
From BusyCoq Require M_1RB0LF_P03_Deep.
From BusyCoq Require M_1RB0LF_P04_Digest.
From BusyCoq Require M_1RB0LF_P05_Births.
From BusyCoq Require M_1RB0LF_P06_Automaton.
From BusyCoq Require M_1RB0LF_P07_Gateway.
From BusyCoq Require M_1RB0LF_P08_Good.
From BusyCoq Require M_1RB0LF_P09_Good5.
From BusyCoq Require M_1RB0LF_P10_Lockstep.
From BusyCoq Require M_1RB0LF_P11_Reduction.

Open Scope list.

Module TM_1RB0LF.
Include M_1RB0LF_P01_Level1.
Include M_1RB0LF_P02_Rules.
Include M_1RB0LF_P03_Deep.
Include M_1RB0LF_P04_Digest.
Include M_1RB0LF_P05_Births.
Include M_1RB0LF_P06_Automaton.
Include M_1RB0LF_P07_Gateway.
Include M_1RB0LF_P08_Good.
Include M_1RB0LF_P09_Good5.
Include M_1RB0LF_P10_Lockstep.
Include M_1RB0LF_P11_Reduction.
End TM_1RB0LF.
