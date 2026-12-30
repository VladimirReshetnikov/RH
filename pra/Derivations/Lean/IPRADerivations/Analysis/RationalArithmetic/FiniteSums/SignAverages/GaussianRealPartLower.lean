import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianRealMaximum
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! # A real part bound gives a modulus bound

If the real part is at least one, even a sample with an error of
one half admits a reciprocal of modulus at most two. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRealMaximum

open_ipra

open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qone)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalNonnegativePowers (fraction_multiply)
open RationalOrderLaws (rationalLE_mul_nonneg rationalLE_of_add_nonneg sq_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lower_of_real (v A B : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] rationalLE (fraction A B) (fstT v)) :
    Γ ⊢[PRAAx] lower v A B := by
  have nz := fraction_order zero one A B (le_refl _) hb
    (le_congr (mul_zero B).eqSymm (.eqRefl _) (zero_le _))
  have sq := rationalLE_mul_nonneg nz nz h h
  exact transitive (rationalLE_congr (fraction_multiply A B A B hb hb) (.eqRefl _) sq)
    (rationalLE_of_add_nonneg (sq_nonneg (sndT v)) (RationalDivision.rationalEq_refl _))

theorem lower_half (z v : PTm n) (h : Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT z))
    (err : Γ ⊢[PRAAx] distanceBounded z v one two) :
    Γ ⊢[PRAAx] lower v one two := by
  refine lower_after_error z v one one two (le_refl _) Common.one_le_two
    (lower_of_real z _ _ Common.one_le_two ?_) err
  exact transitive (fraction_order _ _ one one Common.one_le_two (le_refl _)
    (le_of_eq_add (d := zero) (by ipra_ring))) (rationalLE_congr real_one (.eqRefl _) h)

theorem inverse_of_real (z v : PTm n) (h : Γ ⊢[PRAAx] rationalLE (fstT qone) (fstT z))
    (err : Γ ⊢[PRAAx] distanceBounded z v one two) :
    Γ ⊢[PRAAx] qmul v (reciprocal v) ≐ qone ⋏ bounded (reciprocal v) two one := by
  have low := lower_half z v h err
  exact .andI (reciprocal_identity_of_lower _ _ _ (le_refl _) Common.one_le_two low)
    (inverse_bound _ _ _ (le_refl _) Common.one_le_two low)

#print axioms lower_of_real
#print axioms lower_half
#print axioms inverse_of_real

end LeanProofs.IPRA.Analysis.GaussianRealMaximum
