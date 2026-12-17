import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelColumns

/-! # Restrict orthogonality to shorter column lists -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_right matMul_zero_left)
open RationalBorderedColumns (initial first_columns)
open RationalBorderMetric (cross_on_span)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A X d r w k : PTm n}

theorem initial_image (A d : PTm n) (small : Γ ⊢[PRAAx] le w r) :
    Γ ⊢[PRAAx] matEq (matMul A (initial w (monus r w)) d r w) A d w := by
  have dim := eq_add_of_le small
  have cut := first_columns (Γ := Γ) A d w (monus r w)
  ipra_rw [← dim] at cut using [subst_matEq,subst_matMul,RationalBlockMatrices.subst_subMat]
  exact matEq_trans cut (matEq_subMat_zero_id A d w)

theorem perpendicular_left (small : Γ ⊢[PRAAx] le w r)
    (perp : Γ ⊢[PRAAx] perpendicular G A X d r k) :
    Γ ⊢[PRAAx] perpendicular G A X d w k :=
  matEq_trans (cross_on_span G X k (initial_image A d small))
    (matEq_trans (matMul_congr_right _ _ _ _ perp) (matMul_zero_right _ _ _ _))

theorem perpendicular_right (small : Γ ⊢[PRAAx] le w r)
    (perp : Γ ⊢[PRAAx] perpendicular G A X d k r) :
    Γ ⊢[PRAAx] perpendicular G A X d k w := by
  have cut := initial_image X d small
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm cut))
    (matEq_trans (matEq_symm (matMul_assoc _ X _ k d r w))
      (matEq_trans (matMul_congr_left _ _ _ _ perp) (matMul_zero_left _ _ _ _)))

theorem isotropic_prefix (small : Γ ⊢[PRAAx] le w r)
    (perp : Γ ⊢[PRAAx] perpendicular G A A d w r) :
    Γ ⊢[PRAAx] matEq (metricGram G A d w) (zeroMat w w) w w :=
  perpendicular_right small perp

#print axioms initial_image
#print axioms perpendicular_left
#print axioms perpendicular_right
#print axioms isotropic_prefix

end LeanProofs.IPRA.Analysis.RationalCayley
