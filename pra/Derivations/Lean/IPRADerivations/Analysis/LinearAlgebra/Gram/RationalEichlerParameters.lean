import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerSymmetry

/-! # Scaled parameters for a shear preserving the split form

Scaling the middle block by a scales its dual by a and its quadratic
correction by a twice. This requires neither invertibility nor positivity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_dual (G E a b p : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat a (dual G E b p) p b) (dual G (scaleMat a E b p) b p) p b :=
  matEq_symm (matEq_trans (matMul_congr_left G p b b (transpose_scaleMat a E b p))
    (scaleMat_mul_right a _ G p b b))

theorem scale_gram (H E a b p : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat a (scaleMat a (metricGram H E b p) p p) p p)
      (metricGram H (scaleMat a E b p) b p) p p := by
  refine matEq_symm (matEq_trans (matMul_congr_left _ p b p (matEq_symm (scale_dual H E a b p))) ?_)
  exact matEq_trans (scaleMat_mul_left a _ E p b p)
    (scaleMat_congr_matEq (rationalEq_refl a) (scaleMat_mul_right a _ E p b p))

theorem parameters {H G E a b p : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matAdd (transpose H b b) H b b) G b b) :
    let D := scaleMat a (dual G E b p) p b
    let B := scaleMat a E b p
    let C := scaleMat a (scaleMat a (metricGram H E b p) p p) p p
    Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b ⋏
      matEq (transpose D p b) (matMul G B b b p) b p ⋏
      matEq (matAdd (transpose C p p) C p p) (metricGram G B b p) p p := by
  intro D B C
  have d := scale_dual (Γ := Γ) G E a b p
  have c := scale_gram (Γ := Γ) H E a b p
  refine .andI d (.andI ?_ ?_)
  · exact matEq_trans (transpose_congr_matEq d) (matEq_trans (transpose_dual G B b p)
      (matMul_congr_left B b b p (transpose_sum h)))
  exact matEq_trans (matAdd_congr_matEq (transpose_congr_matEq c) c) (gram_sum B p h)

#print axioms parameters

end LeanProofs.IPRA.Analysis.RationalSplitColumn
