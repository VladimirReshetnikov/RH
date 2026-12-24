import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortCongruence

/-! # A short column for a coprime part of an integral lattice index

Let |det L| = t u with t and u coprime. The adjugate congruence
modulo t produces a nonzero integral column X such that u X = L Y
with Y integral. The bound on X uses only t and the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalShortMultiple

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (adj weight subst_adj integral right)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (vecZero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalShortCongruence (short subst_short companion subst_companion)
open RationalSignedInteger (natCode natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L m t u X Y k : PTm n}

def vector (L m t : PTm n) := short (adj L m) m m t t
def coefficient (L m t : PTm n) := companion (adj L m) m m t t

ipra_subst vector [subst_short,subst_adj]
ipra_subst coefficient [subst_companion,subst_adj]

/-- The same cancellation works with any number of right-hand sides. -/
theorem cancel (int : Γ ⊢[PRAAx] integerMatrix L m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant L m)) (ht : Γ ⊢[PRAAx] le one t)
    (eq : Γ ⊢[PRAAx] weight L m ≐ t*u)
    (h : Γ ⊢[PRAAx] matEq (matMul (adj L m) X m m k) (scaleMat (natCode t) Y m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul L Y m m k) (scaleMat (natCode u) X m k) m k := by
  have e := (natCode_congr eq).eqTrans (natCode_multiply t u).eqSymm
  apply cancel_scale ht
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left (natCode t) L Y m m k),
    matMul_congr_right L m m k (matEq_symm h),
    matEq_symm (matMul_assoc L (adj L m) X m m m k),
    matMul_congr_left X m m k (right int nz),
    scaleMat_mul_right _ (identityMat m) X m m k,
    scaleMat_congr_matEq (rationalEq_of_eq e) (matMul_id_left X m k),
    matEq_symm (scaleMat_scaleMat (natCode t) (natCode u) X m k)]

theorem solution (int : Γ ⊢[PRAAx] integerMatrix L m) (hm : Γ ⊢[PRAAx] le one m)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (eq : Γ ⊢[PRAAx] weight L m ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one) :
    let X := vector L m t
    let Y := coefficient L m t
    Γ ⊢[PRAAx] integerRect X m one ⋏ neg (vecZero X m) ⋏ entries X m one (root t m) ⋏
      le (pw (root t m) m) t ⋏ integerRect Y m one ⋏
      matEq (matMul L Y m m one) (scaleMat (natCode u) X m one) m one := by
  intro X Y
  have nz : Γ ⊢[PRAAx] nonzero (determinant L m) :=
    le_congr (.eqRefl _) eq.eqSymm (Common.one_le_mul _ _ ht hu)
  have index := RationalCoprimeKernel.weight_le int ht hu eq cop
  have h := RationalShortCongruence.solution (integral int nz) ht hm index
  ipra_rcases h as ⟨ix,live,cap,bound,iy,rel⟩
  exact .andI ix (.andI live (.andI cap (.andI bound (.andI iy (cancel int nz ht eq rel)))))

#print axioms cancel
#print axioms solution

end LeanProofs.IPRA.Analysis.RationalShortMultiple
