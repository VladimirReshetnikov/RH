import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralShear

/-! # Central shears preserve the split form

The scaled skew correction has vanishing symmetric part. Both
off-diagonal parameters involving the middle block are zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_left matMul_zero_right transpose_zeroMat)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_scaleMat)
open RationalSkew (skew)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C p : PTm n}

theorem skew_scale (s : PTm n) (h : Γ ⊢[PRAAx] skew C p) :
    Γ ⊢[PRAAx] skew (scaleMat s C p p) p :=
  matEq_trans (matAdd_congr_matEq (transpose_scaleMat s C p p) (matEq_refl _ p p))
    (matEq_trans (matEq_symm (scaleMat_add s _ C p p))
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) h) (scale_empty s p p)))

theorem centre_unitary (G M b : PTm n) (h : Γ ⊢[PRAAx] skew C p) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (metricGram (metric G p b) (centre C M p b) q q) (metric G p b) q q := by
  have d := scale_empty (Γ := Γ) (natCode M) p b
  have z := scale_empty (Γ := Γ) (natCode M) b p
  refine unitary ?_ ?_ ?_
  · have tr := matEq_trans (transpose_congr_matEq z) (transpose_zeroMat b p)
    exact matEq_trans d (matEq_symm (matEq_trans (matMul_congr_left G p b b tr)
      (matMul_zero_left p b b G)))
  · exact matEq_trans (matEq_trans (transpose_congr_matEq d) (transpose_zeroMat p b))
      (matEq_symm (matEq_trans (matMul_congr_right G b b p z) (matMul_zero_right b b p G)))
  exact matEq_trans (skew_scale (natCode M) h)
    (matEq_symm (matEq_trans (matMul_congr_right _ p b p z) (matMul_zero_right p b p _)))

#print axioms centre_unitary

end LeanProofs.IPRA.Analysis.RationalSplitColumn
