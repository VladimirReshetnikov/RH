import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftMultiplier

/-! # Prime bounds for the comparison of two lifts

The compression may be cleared on a chosen lattice or by clearing
the projection on an entire subspace. The second test charges for
the projection alone, even though the compressed operator need not
be integral in its given coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalLocalClearing (det_floor_of_conjugate det_floor_of_image restrictionCost)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m H' V' U' m' k ρ p M : PTm n}

theorem full_of_gram (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] fullColumns V m k :=
  full_of_left_inverse (matEq_trans (matMul_assoc (ratInv (metricGram H V m k) k)
    (matMul (transpose V m k) H k m m) V k k m k) (ratInv_mul_left _ k h))

variable (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (h' : Γ ⊢[PRAAx] nonzero (determinant (metricGram H' V' m' k) k))
  (hr : Γ ⊢[PRAAx] nonzero ρ)
  (e : Γ ⊢[PRAAx] matEq (pairing H' V' U' m' k) (scaleMat ρ (pairing H V U m k) k k) k k)
  (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
  (hm : Γ ⊢[PRAAx] nonzero M)

include hp h h' hr e a hm

theorem ratio_floor {β : ZT n}
    (fee : Γ ⊢[PRAAx] zle (-β) (value p (determinant (compressed H' V' U' m' k) k))) :
    let x := multiply (gramRatio H V m H' V' m' k) (multiplier H V U m k M)
    Γ ⊢[PRAAx] nonzero x ⋏ zle (ZT.ofNat k * value p (divide M ρ) - β) (value p x) := by
  have cost := value_gramRatio hp h h' hr e a hm
  refine .andI cost.andE₁ ?_
  ipra_zle zsl fee with ZT.toZ_eq cost.andE₂

theorem ratio_of_clearing {A T Z : PTm n}
    (ha : Γ ⊢[PRAAx] nonzero (determinant A k))
    (inv : Γ ⊢[PRAAx] matEq (matMul T Z k k k) (identityMat k) k k)
    (int : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul T (matMul A (compressed H' V' U' m' k) k k k) k k k) Z k k k) k k) :
    let x := multiply (gramRatio H V m H' V' m' k) (multiplier H V U m k M)
    Γ ⊢[PRAAx] nonzero x ⋏
      zle (ZT.ofNat k * value p (divide M ρ) - value p (determinant A k)) (value p x) := by
  have f := det_floor_of_conjugate hp ha (second_nonzero h' hr e a) inv int
  apply ratio_floor hp h h' hr e a hm
  ipra_zle zsl f

theorem ratio_of_image {F X d : PTm n}
    (hf : Γ ⊢[PRAAx] fullColumns F m' d)
    (hu : Γ ⊢[PRAAx] integralRect p U' m' m')
    (image : Γ ⊢[PRAAx] matEq (matMul F X m' d k) (matMul U' V' m' m' k) m' k) :
    let β := restrictionCost p (metricProjector H' V' m' k) F m' m' d
    let x := multiply (gramRatio H V m H' V' m' k) (multiplier H V U m k M)
    Γ ⊢[PRAAx] nonzero x ⋏
      zle (ZT.ofNat k * value p (divide M ρ) - ZT.ofNat β) (value p x) :=
  ratio_floor hp h h' hr e a hm (det_floor_of_image hp (full_of_gram h') hf hu image
    (project H' V' U' m' k) (second_nonzero h' hr e a))

#print axioms full_of_gram
#print axioms ratio_floor
#print axioms ratio_of_clearing
#print axioms ratio_of_image

end LeanProofs.IPRA.Analysis.RationalLiftCompression
