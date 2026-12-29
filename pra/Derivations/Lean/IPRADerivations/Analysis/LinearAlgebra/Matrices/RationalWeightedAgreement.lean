import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Replacing a matrix family in averages and weighted sums

Entrywise equality is sufficient throughout. In the weighted case
the two sums use the same scalar reader and its parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matAvg)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixFamilies (agrees subst_agrees agrees_at sum_agrees)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V : PTm 2} {N x y m : PTm n}

theorem avg_agrees (h : Γ ⊢[PRAAx] agrees U V N x y m) :
    Γ ⊢[PRAAx] matEq (matAvg U N x m) (matAvg V N y m) m m :=
  scaleMat_congr_matEq (rationalEq_refl _) (sum_agrees h)

theorem weighted_agrees (c : PTm 2) (w : PTm n) (h : Γ ⊢[PRAAx] agrees U V N x y m) :
    Γ ⊢[PRAAx] matEq (weighted c U N w x m) (weighted c V N w y m) m m := by
  unfold weighted
  apply sum_agrees
  unfold agrees
  ipra_enter [hi] with [h] using [subst_agrees,subst_matEq,subst_inst2,subst_data]
  ipra_rw [weighted_at c U _ _ _ _,weighted_at c V _ _ _ _] using [subst_matEq]
  exact scaleMat_congr_matEq (rationalEq_refl _) (agrees_at h hi)

#print axioms avg_agrees
#print axioms weighted_agrees

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
