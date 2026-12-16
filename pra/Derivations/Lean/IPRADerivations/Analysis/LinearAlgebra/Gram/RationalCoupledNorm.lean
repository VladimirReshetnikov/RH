import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledStar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingValue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledCorner

/-! # The solved difference as a rational block determinant

Couple the frame matrix to its adjoint along the final summand.
The determinant of the resulting matrix already incorporates
both conjugate factors. This calculation does not compare two
field elements by comparing their norms. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_at
  isBlockAlgMat_ratInv determinant_eq_algNorm_blockAlgDet determinant_starAdjoint)
open RationalBlockSchur (blk blk_congr_matEq)
open RationalBlockTriangular (matNeg)
open RationalBorderScale (border)
open RationalCoupled
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (star_norm_product)
open RationalStarAlgebraTraceForm (isStarAlg algNorm starAdjoint blk_starAdjoint_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h M t : PTm n}

def coupledFrame (s : TracePair n) (h N M t : PTm n) :=
  let v := t+one
  let X := corner (matNeg (border N h) h h) (t*h) h
  coupled M X X (starAdjoint (s.trace h) M v v h) (v*h)

theorem coupled_norm (s : TracePair n) (N : PTm n)
    (field : Γ ⊢[PRAAx] isRatField s.E s.a h)
    (star : Γ ⊢[PRAAx] isStarAlg s.E s.a s.C h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (s.trace h) h))
    (hh : Γ ⊢[PRAAx] le one h)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a (t+one) (t+one) h M)
    (inv : Γ ⊢[PRAAx] nonzero (determinant M ((t+one)*h))) :
    let b := (t+one)*h
    Γ ⊢[PRAAx] rationalEq (determinant (s.coupledFrame h N M t) (b+b))
      (algNorm s.E h (s.solvedDifference h N M t)) := by
  intro b
  let T := s.trace h
  let v := t+one
  let D := matNeg (border N h) h h
  have dim : Γ ⊢[PRAAx] b ≐ t*h+h := by unfold b; ipra_ring
  have last : Γ ⊢[PRAAx] lt t v := by unfold v; ipra_le!
  have coord := isBlockAlgMat_at (isBlockAlgMat_ratInv field.andE₁ hm inv) last last
  have adj := adjoint_inverse nz inv
  have conj := matEq_trans (blk_congr_matEq adj.andE₂ last last)
    (blk_starAdjoint_regRep s.E s.a s.C T (ratInv M b) v v h t t _
      star (matEq_refl T h h) nz last last coord)
  have scaled := coupled_scale N s.C coord
  have right := matEq_trans (matMul_congr_left D h h h conj) scaled.andE₂
  have eq := corner_det dim inv adj.andE₁ scaled.andE₁ right
  have det := determinant_eq_algNorm_blockAlgDet _ _ _ _ _ field hh hm
  have other := rationalEq_trans (determinant_starAdjoint T M v h nz) det
  have value := coupled_star N star (previous_value field coord)
  exact rationalEq_trans eq (rationalEq_trans
    (rationalEq_multiply_congr (rationalEq_multiply_congr det other) (rationalEq_refl _))
    (star_norm_product star value))

#print axioms coupled_norm

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
