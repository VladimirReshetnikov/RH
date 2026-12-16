import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorResidue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarFactor

/-! # Scalar-compatible changes of residue in both directions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open RationalLocalQuotient (difference_of_sum)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalResidualBlock (integer_of_matEq)
variable {L D B Y H : PTm n}

variable {U V A J T K h : PTm n}

/-- Both witnesses are explicit, so preserving a finite set under a
single directed change of source will suffice to prove invariance. -/
def residueEquiv (G H J T X Y B A Z M q t h : PTm n) :=
  residueArrow G H X Y B Z M q t ⋏ respects J T B q h ⋏
  residueArrow H G Y X A Z M q t ⋏ respects T J A q h ⋏
  matEq (matMul B A q q q) (identityMat q) q q ⋏
  matEq (matMul A B q q q) (identityMat q) q q

theorem residue_equiv_of_fixed (hm : Γ ⊢[PRAAx] le one M)
    (u : Γ ⊢[PRAAx] special W U A M q) (v : Γ ⊢[PRAAx] special W V D M q)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (lu : Γ ⊢[PRAAx] respects K K U q h) (lv : Γ ⊢[PRAAx] respects K K V q h)
    (lx : Γ ⊢[PRAAx] respects K J X q h) (ly : Γ ⊢[PRAAx] respects K T Y q h)
    (fix : Γ ⊢[PRAAx] matEq (matMul (rightFactor U V X Y q) Z q q t) Z q t) :
    Γ ⊢[PRAAx] residueEquiv G H J T X Y (rightFactor U V X Y q) (rightFactor V U Y X q)
      Z M q t h := by
  have nu := special_nonzero u
  have nv := special_nonzero v
  have nx := x.andE₁
  have ny := y.andE₁
  have back := right_reverse_fixed nu nv nx ny fix
  exact .andI (factor_residue hm u v x y fix) (.andI (right_respects nu nx lu lv lx ly)
    (.andI (factor_residue hm v u y x back) (.andI (right_respects nv ny lv lu ly lx)
      (.andI (right_inverse nu nv nx ny) (right_inverse nv nu ny nx)))))

#print axioms residue_equiv_of_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
