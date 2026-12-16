import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPairedSquares

/-! # Bounding a scaled pairing from two separately scaled factors

The comparison of squares permits either sign of the pairing. Only
the two denominator factors must be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_order)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_congr)
open RationalNaturalProducts (multiply_interchange multiply_shuffle)
open RationalNonnegativeFiniteSums (product_nonnegative)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg)
open RationalEnergyComparison (cancel_scale)
open RationalSquaredBounds (le_of_squares)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine (d e a b : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (natCode d) a) (multiply (natCode e) b) ≐
      multiply (natCode (d * e)) (multiply a b) :=
  (multiply_shuffle _ _ _ _).eqTrans (multiply_congr (natCode_multiply d e) (.eqRefl _))

theorem scaled_pair_square {a b p d e r W X Y : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a)
    (hb : Γ ⊢[PRAAx] rationalLE (natCode zero) b)
    (cs : Γ ⊢[PRAAx] rationalLE (multiply p p) (multiply a b))
    (hx : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) a) (natCode X))
    (hy : Γ ⊢[PRAAx] rationalLE (multiply (natCode e) b) (natCode Y))
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] le one e)
    (bound : Γ ⊢[PRAAx] le (r * r * (X * Y)) (d * e * (W * W))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) p) (natCode W) := by
  have prod := rationalLE_mul_nonneg
    (product_nonnegative _ _ (natCode_order zero d (zero_le _)) ha)
    (product_nonnegative _ _ (natCode_order zero e (zero_le _)) hb) hx hy
  have pair := transitive (multiply_monotone _ _ _ (natCode_nonnegative (d * e)) cs)
    (rationalLE_congr (combine d e a b) (natCode_multiply X Y) prod)
  have scaled := multiply_monotone _ _ _ (natCode_nonnegative (r * r)) pair
  apply le_of_squares (natCode_order zero W (zero_le _))
  apply cancel_scale (Common.one_le_mul _ _ hd he)
  refine transitive (rationalLE_congr ?_ (natCode_multiply _ _) scaled) ?_
  · exact (multiply_interchange _ _ _).eqTrans (multiply_congr (.eqRefl _) (combine r r p p).eqSymm)
  · exact rationalLE_congr (.eqRefl _)
      ((natCode_multiply _ _).eqSymm.eqTrans (multiply_congr (.eqRefl _) (natCode_multiply W W).eqSymm))
      (natCode_order _ _ bound)

#print axioms scaled_pair_square

end LeanProofs.IPRA.Analysis.RationalClearedSums
