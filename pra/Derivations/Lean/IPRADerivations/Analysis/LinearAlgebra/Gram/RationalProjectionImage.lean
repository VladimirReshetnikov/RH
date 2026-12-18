import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation

/-! # Projected determinant tests on an operator image

For Y = U V one can use integral U instead of integral Y. The action
on the saturated span of V bounds the determinant of the compressed
operator. In the left factor only the determinant of Xᵀ H V must be
integral. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (metricLeft metric_right)
open RationalLocalClearing (restrictionCost det_floor_of_image)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V X Y F B U m k d : PTm n}

theorem projected_image_floor (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (nz : Γ ⊢[PRAAx] nonzero (testProduct H V X Y m k))
    (hf : Γ ⊢[PRAAx] fullColumns F m d)
    (span : Γ ⊢[PRAAx] matEq (matMul F B m d k) Y m k)
    (left : Γ ⊢[PRAAx] integral p (determinant (pairing H X V m k) k))
    (hu : Γ ⊢[PRAAx] integralRect p U m m)
    (image : Γ ⊢[PRAAx] matEq Y (matMul U V m m k) m k) :
    let z := determinant (projected H V X Y m k) k
    let β := restrictionCost p (metricProjector H V m k) F m m d
    Γ ⊢[PRAAx] zle (-value p z) (ZT.ofNat β) := by
  intro z β
  let L := determinant (pairing H X V m k) k
  let C := matMul (metricLeft H V m k) Y k m k
  let P := metricProjector H V m k
  have eq := rationalEq_trans (determinant_congr_matEq _ _ k (projected_factor (Γ := Γ) H V X Y m k))
    (determinant_matMul _ _ k)
  have val := congr_value p (multiply L (determinant C k)) z hp
    (value_projected hp h nz).andE₁ (rationalEq_symm eq)
  have parts := (nonzero_multiply_iff _ _).iffMp val.andE₁
  have cost := (value_multiply _ _ _ hp parts.andE₁ parts.andE₂).andE₂
  have act : Γ ⊢[PRAAx] matEq (matMul V C m k k) (matMul P (matMul U V m m k) m m k) m k :=
    matEq_trans (matEq_symm (matMul_assoc V (metricLeft H V m k) Y m k m k))
      (matEq_trans (matMul_congr_left Y m m k (metric_right H V m k))
        (matMul_congr_right P m m k image))
  have bound := det_floor_of_image hp (RationalLiftCompression.full_of_gram h) hf hu
    (matEq_trans span image) act parts.andE₂
  have denom := denominator_valuation_zero p L hp left
  have v : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p L) :=
    le_congr ((zero_add _).eqTrans denom).eqSymm (.eqRefl _) (zero_le _)
  ipra_zle zsl v + zsl bound with ZT.toZ_eq cost - ZT.toZ_eq val.andE₂

#print axioms projected_image_floor

end LeanProofs.IPRA.Analysis.RationalMetricPairing
