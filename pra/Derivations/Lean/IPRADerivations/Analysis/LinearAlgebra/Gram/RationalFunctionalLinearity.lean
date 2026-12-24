import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Linearity of the pairing in its defining functional -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (subtract_congr rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at scaleMat_mul_right)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq matMul_sub_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j : PTm n}

private theorem form_sub_scale_at (E d τ σ s : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (form E d (matSub (scaleMat s τ one d) σ one d)) i j)
      (cell (matSub (scaleMat s (form E d τ) d d) (form E d σ) d d) i j) := by
  let A := entry E i
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have dist := matEq_trans (matMul_sub_left (Γ := Γ) (scaleMat s τ one d) σ A one d d)
    (matSub_congr_matEq (scaleMat_mul_right s τ A one d d) (matEq_refl _ _ _))
  have scale := (scaleMat_at s (form E d τ) d d i j hi hj).eqTrans
    ((multiply_congr (.eqRefl _) (form_cell E τ hi hj)).eqTrans
      (scaleMat_at s (matMul τ A one d d) one d zero j hz hj).eqSymm)
  have rhs := (matSub_at (scaleMat s (form E d τ) d d) (form E d σ) d d i j hi hj).eqTrans
    ((subtract_congr scale (form_cell E σ hi hj)).eqTrans
      (matSub_at (scaleMat s (matMul τ A one d d) one d) (matMul σ A one d d)
        one d zero j hz hj).eqSymm)
  exact rationalEq_congr (form_cell E _ hi hj).eqSymm rhs.eqSymm (matEq_at dist hz hj)

theorem form_sub_scale (E d τ σ s : PTm n) :
    Γ ⊢[PRAAx] matEq (form E d (matSub (scaleMat s τ one d) σ one d))
      (matSub (scaleMat s (form E d τ) d d) (form E d σ) d d) d d := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_form,subst_matSub,subst_scaleMat]
  exact form_sub_scale_at _ _ _ _ _ hi hj

theorem form_product (E d b G : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rationalEq (cell (form E d (matMul b G one d d)) i j)
      (cell (matMul b (matMul G (entry E i) d d d) one d d) zero j) :=
  rationalEq_trans (form_at E _ hi hj)
    (matEq_at (matMul_assoc b G (entry E i) one d d d) (le_refl one) hj)

#print axioms form_sub_scale_at
#print axioms form_sub_scale
#print axioms form_product

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
