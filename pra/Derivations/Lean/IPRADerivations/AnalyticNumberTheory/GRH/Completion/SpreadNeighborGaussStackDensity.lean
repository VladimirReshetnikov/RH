import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackChannels

/-! Use the integral trace system of the original box to
certify one simultaneous determinant. The condition on the
selected channels here is a unit digit. It is stronger than
primitivity for composite q. For instance the primitive vector
(2,3) modulo 6 requires combining probes from both components. -/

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

theorem integral_columns (B : Data) (C : PTm 3) (y : PTm n)
    (dim : Γ ⊢[PRAAx] le (probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y) :
    Γ ⊢[PRAAx] integral (commonMatrix B C y) (inst1 B.D y) := by
  refine integral_stack _ _ _ _ _ _ (by unfold probeWidth width; ipra_le!) dim ?_
  unfold inputs
  ipra_enter [hl] with [src] using [subst_trace,subst_integral,subst_inst1,SpreadNeighborBox.subst_system]
  exact (SpreadNeighborBox.system_at src hl).andE₁

theorem from_stack (B : Data) (C : PTm 3) (U : PTm 1) (y : PTm n)
    (dim : Γ ⊢[PRAAx] le (probeWidth B y) (inst1 B.D y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (g : Γ ⊢[PRAAx] stacked B C U y) :
    Γ ⊢[PRAAx] certified B (stackProbes B C U) y := by
  have h := integral_columns B C y dim src
  unfold certified
  ipra_enter [hi,hq] with [h,room] using [subst_inst1,subst_probeWidth,subst_eligible,
    subst_integral,subst_commonMatrix]
  exact row_of_stack B C U _ _ hq room h ((g.allOpen.wk2.impE hi).impE hq)

theorem density_of_stack (B : Data) (C : PTm 3) (U : PTm 1) (A : Program)
    (Q : PTm 2) (p i x D a R w y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le one (inst1 B.F y))
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (src : Γ ⊢[PRAAx] SpreadNeighborBox.system B.T B.V (inst1 B.F y) (inst1 B.D y) y)
    (s : Γ ⊢[PRAAx] selfAdjoint B.T (inst1 B.D y) (inst1 B.F y) y)
    (h : Γ ⊢[PRAAx] hitAt B two R w y) (g : Γ ⊢[PRAAx] stacked B C U y)
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let W := denominator B y
      le (two*(J*W)) (two*(weighted A Q i x*W)+two*(J*total (model B).debit f (inst1 B.K y) y)+J*W)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a := by
  have dim := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (probeWidth B y) hf)) room
  exact density_of_certified B _ A Q _ _ _ _ _ _ _ _ hd dim s h
    (from_stack B C U y dim room src g) comparison

#print axioms density_of_stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
