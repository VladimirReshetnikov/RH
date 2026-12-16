import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRelativeResidue

/-! # Distinct candidate keys have distinct relative matrix residues -/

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

open RationalLatticeBox (rectKey_congr rectKey_mul_left rectKey_lt subst_rectKey)
open RationalIntegralBlocks (integer_identity)
variable {A : PTm n}

open RationalLatticeBox (readRect readRect_integer readRect_key)
variable {i j : PTm n}

def relativeKey (X M q k : PTm n) :=
  rectKey (transition X (readRect M q q k) q) q q M

ipra_subst relativeKey [subst_rectKey,subst_transition,RationalLatticeBox.subst_readRect]

theorem recover_relativeKey (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q)
    (hi : Γ ⊢[PRAAx] lt i (pw (pw M q) q)) :
    Γ ⊢[PRAAx] rectKey (matMul X (transition X (readRect M q q i) q) q q q) q q M ≐ i := by
  have r := readRect_integer (Γ := Γ) M q q i
  exact (rectKey_congr hm (integer_mul x.andE₂.andE₁ (integer_mul x.andE₂.andE₂.andE₁ r))
    r (transition_right _ x.andE₁)).eqTrans (readRect_key hm hi)

theorem relativeKey_injective (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q)
    (hi : Γ ⊢[PRAAx] lt i (pw (pw M q) q)) (hj : Γ ⊢[PRAAx] lt j (pw (pw M q) q))
    (e : Γ ⊢[PRAAx] relativeKey X M q i ≐ relativeKey X M q j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have inv := x.andE₂.andE₂.andE₁
  have same := rectKey_mul_left hm x.andE₂.andE₁ (integer_mul inv (readRect_integer M q q i))
    (integer_mul inv (readRect_integer M q q j)) e
  exact (recover_relativeKey hm x hi).eqSymm.eqTrans (same.eqTrans (recover_relativeKey hm x hj))

#print axioms relativeKey_injective

end LeanProofs.IPRA.Analysis.RationalSplitColumn
