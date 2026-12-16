import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Weighted Hilbert–Schmidt cross term

Cauchy–Schwarz bounds the cross term by the product of the two weights
times the common bound, including when the multiplier vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply)
open RationalNaturalProducts (multiply_shuffle)
open RationalSquaredBounds (le_of_squares)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg sq_nonneg)
open RationalNonnegativeFiniteSums (product_nonnegative)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H M N A B D R a b : PTm n}

theorem hsInner_of_weighted_bound
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H A M N)) (natCode (pw a two*R)))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H B M N)) (natCode (pw b two*R))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsInner G H A B M N)) (natCode (a*b*R)) := by
  have na := hsNormSq_nonneg G H A M N gs gp hs hp
  have nb := hsNormSq_nonneg G H B M N gs gp hs hp
  have nd := natCode_nonneg_rat (Γ := Γ) D
  have cs := hs_cauchy_schwarz G H A B M N gs gp hs hp
  have cross : Γ ⊢[PRAAx] (pw a two*R)*(pw b two*R) ≐ (a*b*R)*(a*b*R) := by
    ipra_rw [Common.pw_two a, Common.pw_two b]
    ipra_ring
  have scale := (natCode_multiply (Γ := Γ) (pw a two*R) (pw b two*R)).eqTrans
    ((natCode_congr cross).eqTrans (natCode_multiply _ _).eqSymm)
  apply le_of_squares (natCode_nonneg_rat (a*b*R))
  have prod := rationalLE_mul_nonneg (product_nonnegative _ _ nd na)
    (product_nonnegative _ _ nd nb) ha hb
  refine transitive ?_ (rationalLE_congr (.eqRefl _) scale prod)
  exact rationalLE_congr (multiply_shuffle _ _ _ _).eqSymm (multiply_shuffle _ _ _ _).eqSymm
    (rationalLE_mul_nonneg (sq_nonneg _) (sq_nonneg _) (reflexive _) cs)

#print axioms hsInner_of_weighted_bound

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
