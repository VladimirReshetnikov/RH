import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularTable

/-! The compiled forms are automatically symmetric and integral.
The target test accepts the compiled signed scalar in every
component. Positivity is not used when reading these equations. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

theorem integral_form (A : Structure) (D F : PTm 1) (ℓ z : PTm n) :
    Γ ⊢[PRAAx] integral (trace (forms A D F) ℓ z) (inst1 D z) := by
  ipra_enter [hi,hj] using [subst_trace,subst_cell,subst_integer,subst_inst1]
  ipra_rw [cell_at A D F _ _ _ _ hi hj] using [subst_integer]
  exact integer_entry _ _ _ _ _ _ _

theorem target (P : PTm 1) (ℓ z : PTm n) :
    Γ ⊢[PRAAx] SpreadNeighborBox.target (inst2 (targets P) ℓ z) := by
  rw [target_at]
  exact (GaussianTranslatedNonconstant.recode_eq _
    (SourceCoefficientReductionSignedScalar.signed_canonical _ _)).eqSymm.eqTrans
      (SpreadNeighborDiscriminantScalar.integer_signed _ _)

theorem system (A : Structure) (D F P : PTm 1) (z : PTm n) (h : Γ ⊢[PRAAx] le one (inst1 D z)) :
    Γ ⊢[PRAAx] SpreadNeighborBox.system (forms A D F) (targets P) (inst1 F z) (inst1 D z) z := by
  refine .andI h ?_
  ipra_enter [_hl] using [subst_trace,subst_integral,subst_inst1,SpreadNeighborBox.subst_target]
  exact .andI (integral_form _ _ _ _ _) (target _ _ _)

theorem symmetric (A : Structure) (D F : PTm 1) (z : PTm n) :
    Γ ⊢[PRAAx] Rank.Doubled.selfAdjoint (forms A D F) (inst1 D z) (inst1 F z) z := by
  unfold Rank.Doubled.selfAdjoint
  ipra_enter [hi] using [Rank.Doubled.subst_traceAxis,subst_inst1]
  unfold Rank.Doubled.traceAxis
  ipra_enter [_hl] with [hi] using [Rank.Doubled.subst_axis,subst_inst1,subst_trace]
  unfold Rank.Doubled.axis
  ipra_enter [hj] with [hi] using [subst_inst1,subst_trace,subst_cell]
  exact (cell_at A D F _ _ _ _ hi hj).eqTrans ((swap _ _ _ _ _ _ _).eqTrans
    (cell_at A D F _ _ _ _ hj hi).eqSymm)

#print axioms system

end Regular

#print axioms Regular.symmetric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family
