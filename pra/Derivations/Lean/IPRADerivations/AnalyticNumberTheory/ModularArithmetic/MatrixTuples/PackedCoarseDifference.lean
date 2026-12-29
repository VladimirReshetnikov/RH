import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDifferenceTable

/-! # Coarse residue integrals of signed tables

The same residue test multiplies both weights. Distributing it over
subtraction gives exact equality of sums for arbitrary input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr multiply_congr multiply_add multiply_negative)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAverages (traceDifferenceWeights differenceTable differenceTable_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (c a b : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply c (RationalDivision.subtract a b) ≐
      RationalDivision.subtract (RationalArithmetic.multiply c a) (RationalArithmetic.multiply c b) :=
  (multiply_add c a (RationalArithmetic.negative b)).eqTrans
    (add_congr (.eqRefl _) (multiply_negative c b))

theorem coarseIntegral.difference (K P Q : PTm 2) (p m N u w z X : PTm n) :
    Γ ⊢[PRAAx] coarseIntegral K (differenceTable P Q) p m N u (pairT w z) X ≐
      RationalDivision.subtract (coarseIntegral K P p m N u w X) (coarseIntegral K Q p m N u z X) := by
  unfold coarseIntegral
  apply RationalMatrixAverages.traceDifferenceWeights.sum_eq
  unfold traceDifferenceWeights
  ipra_enter [_hi] using [subst_rationalEq,RationalDivision.subst_subtract,subst_inst2,subst_coarseArgs,subst_pairT]
  ipra_scope i _ Δ shifting [p,m,u,w,z,X]
  have e := coarseTerms_at (Γ := Δ) K (differenceTable P Q) p' m' u' (pairT w' z') X' i
  have l := coarseTerms_at (Γ := Δ) K P p' m' u' w' X' i
  have r := coarseTerms_at (Γ := Δ) K Q p' m' u' z' X' i
  exact rationalEq_of_eq (ipra_chain [e, multiply_congr (.eqRefl _) (differenceTable_at P Q w' z' i),
    distribute _ _ _, ← RationalDivision.subtract_congr l r])

#print axioms coarseIntegral.difference

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
