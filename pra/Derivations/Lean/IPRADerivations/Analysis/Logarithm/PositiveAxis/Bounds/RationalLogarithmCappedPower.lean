import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPower
import IPRADerivations.Core.LinearCombination

/-! # Control a rational power using the logarithm of one factor

The base may have either sign and may vanish. Only the upper
bound on its absolute value must be strictly positive. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_power)
open RationalGaussianEmbedding (embed)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open GaussianRationalL1 (scalar_abs_represents)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (rationalLE transitive denominator_positive)
open RationalArithmetic (order_of_representations)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x A B D r : PTm n} {a b : ZT n}

theorem scalar_ceiling (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] bounded (embed x) A B)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] rationalLE x (normalize (ZT.ofNat (top D a)) (bottom D a)) := by
  have y := (paid D a hd).andE₁.andE₂
  have cmp := RationalEmbeddedBound.cross_bound x A B _ _ h.andE₁.andE₂ bound (fits _ _ _ _ hd h)
  refine transitive (le_abs x) (order_of_representations _ _ _ _ _ _
    (scalar_abs_represents x _ _ (represents_self x))
    (normalize_preserves_value _ _ y) (denominator_positive x) y ?_)
  ipra_zle sl cmp

theorem power_ceiling (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] bounded (embed x) A B)
    (h : Γ ⊢[PRAAx] under A B D a)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat r*a) b) :
    Γ ⊢[PRAAx] rationalLE (RationalScalarPowerGaussianEmbedding.power x r)
      (normalize (ZT.ofNat (top D b)) (bottom D b)) := by
  refine scalar_ceiling (A := pw A r) (B := pw B r) hd ?_ ?_
  · have e := power_embedding (Γ := Γ) x r
    unfold RationalScalarPowerGaussianEmbedding.law at e
    ipra_rw [e] using [subst_bounded]
    exact bounded_power _ _ _ _ h.andE₁.andE₂ bound
  · exact under_weaken hd (power r hd h) fit

#print axioms scalar_ceiling
#print axioms power_ceiling

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
