import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealShares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete

/-! Let the real grid use the original external input. Each weight
can still read the same tuple of parameters as the complex grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealIndex

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourMellinSlacks (slacks)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {Γ : List (Fm PTm 1)} (μ : PTm 2) (y : PTm 1)

def indexed : PTm 2 := inst2 μ (var 0) (scalarAt y (var 1))

theorem read {n : ℕ} (i x : PTm n) :
    inst2 (indexed μ y) i x = inst2 μ i (scalarAt y x) := by
  change Syn.subst ![i,x] (indexed μ y) = _
  simp only [indexed,subst_inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem under_binder :
    inst2 (indexed μ y) (var 0) (Syn.shift (var 0 : PTm 1)) =
      inst2 μ (var 0) (Syn.shift y) := by
  rw [read]
  unfold Syn.shift
  rw [← subst_scalarAt, scalarAt_var]

theorem positive (N : PTm 1) :
    positiveTerms (indexed μ y) N (var 0) = positiveTerms μ N y := by
  simp only [positiveTerms,under_binder]

theorem compare (g : Grid) (N x p C E K κ f R : PTm 1) :
    slacks g (indexed μ y) N x p C E K κ f R (var 0) = slacks g μ N x p C E K κ f R y := by
  simp only [slacks,under_binder]

#print axioms positive
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealIndex
