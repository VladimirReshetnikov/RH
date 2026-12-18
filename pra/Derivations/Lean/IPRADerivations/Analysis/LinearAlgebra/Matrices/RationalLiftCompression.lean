import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # The determinant of an operator compressed to the image of a lift

In basis coordinates the compression of U to the image of V has
matrix (Vᵀ H V)⁻¹ Vᵀ H U V. Multiplication by the Gram determinant
recovers the determinant of the pairing, without an orthonormal basis. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k B ρ : PTm n}

def pairing (H V U m k : PTm n) := RationalMetricPairing.pairing H V (matMul U V m m k) m k
def compressed (H V U m k : PTm n) :=
  matMul (ratInv (metricGram H V m k) k) (pairing H V U m k) k k k

ipra_subst pairing [RationalMetricPairing.subst_pairing,subst_matMul]
ipra_subst compressed [subst_matMul,subst_ratInv,subst_metricGram,subst_pairing]

/-- Applying the compressed matrix and then the embedding gives the
projection of the ambient image. -/
theorem project (H V U m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul V (compressed H V U m k) m k k)
      (matMul (metricProjector H V m k) (matMul U V m m k) m m k) m k := by
  let J := ratInv (metricGram H V m k) k
  let X := matMul V J m k k
  let Y := matMul U V m m k
  let T := transpose V m k
  apply matEq_symm
  exact matEq_trans (matMul_congr_left Y m m k (matMul_assoc X T H m k m m))
    (matEq_trans (matMul_assoc X (matMul T H k m m) Y m k m k)
      (matMul_assoc V J (pairing H V U m k) m k k k))

theorem gram_mul_compressed (U : PTm n) (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] matEq (matMul (metricGram H V m k) (compressed H V U m k) k k k)
      (pairing H V U m k) k k := by
  let G := metricGram H V m k
  let A := pairing H V U m k
  exact matEq_trans (matEq_symm (matMul_assoc G (ratInv G k) A k k k k))
    (matEq_trans (matMul_congr_left A k k k (ratInv_mul_right G k h)) (matMul_id_left A k k))

theorem determinant_compressed (U : PTm n)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (metricGram H V m k) k)
      (determinant (compressed H V U m k) k)) (determinant (pairing H V U m k) k) :=
  rationalEq_trans (rationalEq_symm (determinant_matMul _ _ k))
    (determinant_congr_matEq _ _ k (gram_mul_compressed U h))

theorem determinant_scaled (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (e : Γ ⊢[PRAAx] matEq (pairing H V U m k) (scaleMat ρ B k k) k k) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (metricGram H V m k) k)
      (determinant (compressed H V U m k) k)) (multiply (power ρ k) (determinant B k)) :=
  rationalEq_trans (determinant_compressed U h) (rationalEq_trans (determinant_congr_matEq _ _ k e)
    (determinant_scaleMat ρ B k))

#print axioms project
#print axioms gram_mul_compressed
#print axioms determinant_compressed
#print axioms determinant_scaled

end LeanProofs.IPRA.Analysis.RationalLiftCompression
