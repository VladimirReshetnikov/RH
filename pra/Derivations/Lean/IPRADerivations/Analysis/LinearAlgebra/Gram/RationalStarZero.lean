import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # The zero case of a star norm

The product vanishes for every choice of denominator element δ once
the first factor vanishes. Positive dimension then forces zero norm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_self matSub_congr_matEq)
open RationalStarAlgebraTraceForm (algMul algStar algNorm regRep_congr_matEq regRep_zero algNorm_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C h u D : PTm n}

theorem star_zero (δ : PTm n)
    (hz : Γ ⊢[PRAAx] matEq (algMul E h (algStar C h u) u) a h one)
    (hd : Γ ⊢[PRAAx] matEq D (zeroMat h one) h one) :
    Γ ⊢[PRAAx] matEq (algMul E h (matSub a (algMul E h (algStar C h u) u) h one)
      (algMul E h δ (algStar C h δ))) D h one := by
  have sub := matEq_trans (matSub_congr_matEq (matEq_refl a h one) hz) (matSub_self a h one)
  have reg := matEq_trans (regRep_congr_matEq sub) (regRep_zero E h)
  exact matEq_trans (matMul_congr_left _ h h one reg)
    (matEq_trans (matMul_zero_left h h one _) (matEq_symm hd))

theorem star_zero_norm (E : PTm n)
    (hd : Γ ⊢[PRAAx] matEq D (zeroMat h one) h one) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm E h D)) (natCode (pw zero two)) := by
  have norm := rationalEq_trans (determinant_congr_matEq _ _ h (regRep_congr_matEq hd))
    (algNorm_zero E h hh)
  refine rationalEq_trans (abs_congr norm) (rationalEq_trans (abs_natCode zero)
    (rationalEq_of_eq (natCode_congr ?_)))
  ipra_rw [Common.pw_two zero]
  ipra_ring

#print axioms star_zero
#print axioms star_zero_norm

end LeanProofs.IPRA.Analysis.RationalSelectedTests
