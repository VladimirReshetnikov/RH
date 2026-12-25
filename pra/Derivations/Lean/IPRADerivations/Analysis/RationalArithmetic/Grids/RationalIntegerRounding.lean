import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalNearestInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Rounding a rational to an integral multiple

Round the signed numerator against the product of the grid spacing
and the decoded denominator. The residual is at most half a grid step,
even for negative values and unreduced inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalIntegerRounding

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianRationalMetric (bounded)
open GaussianRationalNearestInteger (rounded subst_rounded half_residual)
open RationalArgmin (denominator_positive)
open RationalArithmetic (multiply represents)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed bounded_fraction_iff)
open RationalIntegerNormalization (normalize subst_normalize normalize_unit_denominator
  normalize_preserves_value)
open RationalRepresentations (represents_self represents_add represents_negative scalar_congr)
open RationalSignedInteger (natCode normalize_one_mul)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A nearest integer to z / c for a positive grid spacing c. -/
def nearest (c z : PTm n) :=
  normalize (rounded (numeratorOf z) (c*denominatorOf z)) one

ipra_subst nearest [subst_normalize,subst_rounded,subst_numeratorOf,subst_denominatorOf]

theorem integer (c z : PTm n) :
    Γ ⊢[PRAAx] denominatorOf (nearest c z) ≐ one :=
  normalize_unit_denominator _

private theorem residual (c z : PTm n) (w : ZT n) :
    Γ ⊢[PRAAx] represents (subtract z (multiply (natCode c) (normalize w one)))
      (numeratorOf z - ZT.ofNat (c*denominatorOf z)*w) (denominatorOf z) := by
  have scaled : Γ ⊢[PRAAx] represents (multiply (natCode c) (normalize w one))
      (ZT.ofNat c*w) one :=
    scalar_congr (normalize_one_mul (ZT.ofNat c) w).eqSymm (ZT.derive rfl) (.eqRefl _)
      (normalize_preserves_value _ _ (le_refl one))
  refine scalar_congr (.eqRefl _) ?_ (Common.mul_one_right _)
    (represents_add _ _ _ _ _ _ (represents_self z) (represents_negative _ _ _ scaled))
  ipra_lc

theorem half_error (c z : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] bounded (embed (subtract z (multiply (natCode c) (nearest c z)))) c two := by
  have hd := denominator_positive (Γ := Γ) z
  have limit := half_residual (numeratorOf z) _ (Common.one_le_mul _ _ hc hd)
  refine (bounded_fraction_iff c hd Common.one_le_two
    (residual c z (rounded (numeratorOf z) (c*denominatorOf z)))).iffMpr ?_
  exact le_congr (mul_comm _ _) (.eqRefl _) limit

theorem error (c z : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] bounded (embed (subtract z (multiply (natCode c) (nearest c z)))) c one :=
  bounded_radius_mono_den (le_refl one) Common.one_le_two (half_error c z hc)

#print axioms integer
#print axioms half_error
#print axioms error

end LeanProofs.IPRA.Analysis.RationalIntegerRounding
