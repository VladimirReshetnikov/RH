import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Subtracting a scalar multiple of a rational matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixScaling

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalAlgebra (multiply_commutative multiply_add multiply_negative add_congr negative_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (subtract subtract_congr subst_subtract rationalEq_symm rationalEq_trans
  rationalEq_of_eq rationalEq_subtract_congr rationalEq_refl rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMatrixAlgebra (matEq matEqRow rationalEq_of_lookups)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scalar (t z : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract t (multiply z t)) (multiply (subtract scalarOne z) t) := by
  have step : Γ ⊢[PRAAx] multiply (subtract scalarOne z) t ≐
      subtract (multiply t scalarOne) (multiply z t) :=
    (multiply_commutative _ _).eqTrans ((multiply_add _ _ _).eqTrans
      (add_congr (.eqRefl _) ((multiply_negative _ _).eqTrans (negative_congr (multiply_commutative _ _)))))
  exact rationalEq_symm (rationalEq_trans (rationalEq_of_eq step)
    (rationalEq_subtract_congr (rationalEq_multiply_one_right _) (rationalEq_refl _)))

theorem sub_scaled (A z M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (scaleMat z A M N) M N) (scaleMat (subtract scalarOne z) A M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_matSub,subst_scaleMat,
    subst_subtract,subst_scalarOne]
  exact rationalEq_of_lookups ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
    (subtract_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj)))
    (scaleMat_at _ _ _ _ _ _ hi hj) (scalar _ _)

#print axioms sub_scaled

end LeanProofs.IPRA.Analysis.RationalMatrixScaling
