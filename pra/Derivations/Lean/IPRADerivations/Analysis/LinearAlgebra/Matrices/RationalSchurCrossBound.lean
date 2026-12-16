import IPRADerivations.Probability.Expectation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Hilbert–Schmidt cross term with independent forward and reverse weights

Cauchy–Schwarz and the arithmetic–geometric mean inequality bound the
sum of the cross terms by the two mixed products of the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_multiply)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalNaturalProducts (multiply_shuffle multiply_interchange)
open LeanProofs.IPRA.Probability.Expectation (four_mul_le)
open RationalSquaredBounds (le_of_squares)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg sq_nonneg)
open RationalNonnegativeFiniteSums (product_nonnegative)
open private natCode_nonneg_rat from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H M N A B D R a b u v : PTm n}

theorem hsInner_of_schur_bounds
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H A M N)) (natCode (a*u*R)))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H B M N)) (natCode (b*v*R))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (multiply (natCode two) (hsInner G H A B M N)))
      (natCode ((a*v+b*u)*R)) := by
  have na := hsNormSq_nonneg G H A M N gs gp hs hp
  have nb := hsNormSq_nonneg G H B M N gs gp hs hp
  have nd := natCode_nonneg_rat (Γ := Γ) D
  have cs := hs_cauchy_schwarz G H A B M N gs gp hs hp
  have cap : Γ ⊢[PRAAx] le (two*two*((a*u*R)*(b*v*R))) (((a*v+b*u)*R)*((a*v+b*u)*R)) := by
    refine le_congr ?_ ?_ (mul_le_mul_right (R*R) (four_mul_le (a*v) (b*u)))
    · ipra_ring
    · ipra_ring
  have prod := rationalLE_mul_nonneg (product_nonnegative _ _ nd na)
    (product_nonnegative _ _ nd nb) ha hb
  have sq := rationalLE_congr (multiply_shuffle _ _ _ _).eqSymm (multiply_shuffle _ _ _ _).eqSymm
    (rationalLE_mul_nonneg (sq_nonneg (natCode D)) (sq_nonneg _) (reflexive _) cs)
  have scaled := rationalLE_mul_nonneg (sq_nonneg (natCode two)) (sq_nonneg _)
    (reflexive _) (transitive sq prod)
  apply le_of_squares (natCode_nonneg_rat ((a*v+b*u)*R))
  refine transitive ?_ (rationalLE_congr (.eqRefl _) (natCode_multiply _ _).eqSymm
    (natCode_order _ _ cap))
  exact rationalLE_congr
    ((multiply_shuffle _ _ _ _).eqSymm.eqTrans
      (multiply_congr (multiply_interchange _ _ _) (multiply_interchange _ _ _)))
    ((multiply_congr (natCode_multiply _ _) (natCode_multiply _ _)).eqTrans
      (natCode_multiply _ _)) scaled

#print axioms hsInner_of_schur_bounds

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
