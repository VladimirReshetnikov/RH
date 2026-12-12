import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrimitiveChannels

/-! Simultaneous shell density from the primitive-frequency
family. The only rank input is coprimality of one determinant
at conductors 3 through K+1. The comparison still concerns
the actual weighted count and the full selected Fourier debit. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open Rank (width subst_width)
open Rank.Doubled (selfAdjoint subst_selfAdjoint)
open Rank.Cofactor.Stack (inputs integral_stack)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}


def determinants (B : Data) (C : PTm 3) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ lt two (var 0+two) ⟶
    invertible B C (var 0+two) (Syn.shift y))

ipra_subst determinants [subst_invertible,Syn.subst_shift,Syn.shift_subst]

theorem from_primitive (B : Data) (C : PTm 3) (y : PTm n)
    (dim : Γ ⊢[PRAAx] le (probeWidth B y) (inst1 B.D y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (g : Γ ⊢[PRAAx] determinants B C y) :
    Γ ⊢[PRAAx] certified (primitiveData B) (rightProbes B C) y := by
  have h := integral_columns B C y dim src
  unfold certified
  ipra_enter [hi,hq] with [h,room] using [subst_inst1,subst_probeWidth,subst_eligible,
    subst_integral,subst_commonMatrix]
  exact row_of_primitive B C _ _ hq room h ((g.allOpen.wk2.impE hi).impE hq)

theorem density_of_primitive (B : Data) (C : PTm 3) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one (inst1 B.F y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y) (g : Γ ⊢[PRAAx] determinants B C y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      let T := total (model (primitiveData B)).debit f (inst1 B.K y) y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*T)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  have dim := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (probeWidth B y) hf)) room
  exact density_of_certified (primitiveData B) _ A Q _ _ _ _ _ _ _ _ hd dim s h
    (from_primitive B C y dim room src g) comparison

#print axioms density_of_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
