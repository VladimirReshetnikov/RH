import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteCap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-! # Absolute value bounds for a factor dominated by a rational power

A single comparison with the power of an unreduced fraction suffices.
The second scalar may be signed, and the upper bound on the first
factor may have a different rational representation. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalL1 (scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared bounded subst_bounded)
open GaussianRationalReciprocal (bounded_power)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (rationalLE transitive denominator_positive)
open RationalDivision (positive positive_represents positive_nonzero)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalPositiveCover (top bottom positive_parts)
open RationalRepresentations (represents_self)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B q a v U V r : PTm n}

theorem positive_cross (hq : Γ ⊢[PRAAx] positive q) (h : Γ ⊢[PRAAx] rationalLE q a) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf q)*denominatorOf a) (zabs (numeratorOf a)*denominatorOf q) :=
  le_congr (mul_comm _ _) (.eqRefl _) (comparison_to_cleared _ _ _ _ _ _ (positive_represents hq)
    (scalar_abs_represents a _ _ (represents_self a)) (transitive h (le_abs a)))

theorem covered_cap_of_bound (hq : Γ ⊢[PRAAx] positive q) (h : Γ ⊢[PRAAx] rationalLE q a)
    (hb : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] bounded (embed a) A B)
    (test : Γ ⊢[PRAAx] absoluteCap A B v U V) :
    Γ ⊢[PRAAx] absoluteCap (top q) (bottom q) v U V := by
  have first := positive_cross hq h
  have second := (bounded_embed_iff a A hb).iffMp ha
  have bound : Γ ⊢[PRAAx] le (zabs (numeratorOf q)*B) (A*denominatorOf q) := by
    apply Common.mul_cancel_le (denominator_positive a)
    ipra_le 𝔞 B*sl first + 𝔞 (denominatorOf q)*sl second
  have p := positive_parts (positive_nonzero hq)
  unfold absoluteCap at test ⊢
  ipra_rw [p.andE₁,p.andE₂]
  apply Common.mul_cancel_le hb
  ipra_le 𝔞 (zabs (numeratorOf v)*V)*sl bound + 𝔞 (denominatorOf q)*sl test

theorem covered_cap_of_power (hq : Γ ⊢[PRAAx] positive q) (h : Γ ⊢[PRAAx] rationalLE q (power a r))
    (hb : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] bounded (embed a) A B)
    (test : Γ ⊢[PRAAx] absoluteCap (pw A r) (pw B r) v U V) :
    Γ ⊢[PRAAx] absoluteCap (top q) (bottom q) v U V := by
  refine covered_cap_of_bound hq h (GaussianPolynomialPerturbation.power_positive _ _ hb) ?_ test
  have e := power_embedding (Γ := Γ) a r
  unfold RationalScalarPowerGaussianEmbedding.law at e
  ipra_rw [e] using [subst_bounded]
  exact bounded_power _ _ _ _ hb ha

#print axioms positive_cross
#print axioms covered_cap_of_bound
#print axioms covered_cap_of_power

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
