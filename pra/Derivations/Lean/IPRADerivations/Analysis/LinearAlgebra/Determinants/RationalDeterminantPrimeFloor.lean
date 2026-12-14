import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Core.CertificateTactics

/-!
# Lower bounds from integral products of rational matrices

If `(D * B) * V` is integral at a prime, the two changes of basis bound
the valuation of the middle determinant. All three valuations are signed,
so denominators on either side contribute to the bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 325000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeFloor

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixProductDeterminant (product determinant_product)
open RationalDeterminantPrimeIntegral (integralMatrix determinant_integral denominator_valuation_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_nonnegative (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A m)) := by
  have hv := denominator_valuation_zero p (determinant A m) hp (determinant_integral p A m hp h)
  let v := value p (determinant A m)
  change Γ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
  exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)

/-- The product stays nonsingular, so this formula can be iterated. -/
theorem product_value (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (product A B m) m) ⋏
      ZT.eq (value p (determinant (product A B m) m))
        (value p (determinant A m) + value p (determinant B m)) := by
  have mul := value_multiply _ _ _ hp hA hB
  have eq := congr_value _ _ _ hp mul.andE₁ (determinant_product A B m)
  exact .andI eq.andE₁ (ZT.derive ((ZT.toZ_eq eq.andE₂).trans (ZT.toZ_eq mul.andE₂)))

theorem product_nonnegative (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (h : Γ ⊢[PRAAx] integralMatrix p (product A B m) m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant A m) + value p (determinant B m)) := by
  have mul := product_value p A B m hp hA hB
  have bound := integral_nonnegative _ _ _ hp h
  ipra_zle zsl bound with -ZT.toZ_eq mul.andE₂

/-- Integrality is required only of the final matrix. -/
theorem two_sided_nonnegative (p D B V m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hV : Γ ⊢[PRAAx] nonzero (determinant V m))
    (h : Γ ⊢[PRAAx] integralMatrix p (product (product D B m) V m) m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p (determinant D m) + value p (determinant B m) + value p (determinant V m)) := by
  have left := product_value p D B m hp hD hB
  have bound := product_nonnegative _ _ _ _ hp left.andE₁ hV h
  ipra_zle zsl bound with -ZT.toZ_eq left.andE₂

/-- Upper bounds on the two outer valuations give a lower bound on the middle one. -/
theorem two_sided_floor (p D B V m : PTm n) (t e gain : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hV : Γ ⊢[PRAAx] nonzero (determinant V m))
    (h : Γ ⊢[PRAAx] integralMatrix p (product (product D B m) V m) m)
    (ht : Γ ⊢[PRAAx] zle (value p (determinant D m)) t)
    (he : Γ ⊢[PRAAx] zle (value p (determinant V m)) (e - gain)) :
    Γ ⊢[PRAAx] zle (gain - e - t) (value p (determinant B m)) := by
  have bound := two_sided_nonnegative p D B V m hp hD hB hV h
  ipra_zle zsl bound + zsl ht + zsl he

#print axioms integral_nonnegative
#print axioms product_value
#print axioms product_nonnegative
#print axioms two_sided_nonnegative
#print axioms two_sided_floor

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeFloor
