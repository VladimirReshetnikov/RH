import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWeightBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Analysis.Exponential.Names.Phases.ComplexPhaseVariation

/-! # A dyadic radius for the literal harmonic log sample -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalHarmonicLogDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one)
open QuarticTaylorCoefficientProgram (negativeLog)

export ComplexPhaseVariation (harmonic_log_bounded log_sample_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem negative_log_bounded (p N t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) : Γ ⊢[PRAAx] bounded (negativeLog p N) t one :=
  bound_congr (.eqRefl _) (one_mul t) (.eqRefl _)
    (bounded_product_one NonprincipalTaylorWeightBounds.negative_unit_bounded (log_sample_bounded p N t hN hNt))

/-- The actual displaced logarithmic argument is bounded uniformly in the
mesh clock, including the clock used by the shortened Taylor row. -/
theorem displaced_argument_bounded (z p N t A B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx]
    bounded (qmul (negativeLog p N) z) (t*A) B :=
  bound_congr (.eqRefl _) (.eqRefl _) (one_mul B)
    (bounded_product _ _ _ _ _ _ (le_refl one) hB (negative_log_bounded p N t hN hNt) hz)

/-- The same radius on the actual named exponent, with its exact mesh clock. -/
theorem named_exponent_sample_bounded (z p N t A B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx]
    bounded (ap2 RawCharacterNamedAnchorExponential.exponentF p
      (RawCharacterNamedAnchorExponential.exponentData N z)) (t*A) B :=
  bound_congr (RawCharacterHarmonicExponentialReading.exponent_at p N z).eqSymm (.eqRefl _) (.eqRefl _)
    (displaced_argument_bounded z _ N t A B hN hNt hB hz)

/-- A row within the geometric cutoff q·2^(2j) has this explicit
logarithm radius. It avoids a bit-length search at the full cutoff. -/
theorem geometric_row_bounded (z p q j i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (q*ComplexQuarticDyadicTail.dyadic j))
    (hz : Γ ⊢[PRAAx] bounded z one one) : Γ ⊢[PRAAx]
    bounded (qmul (negativeLog p (succ i)) z) (GaussianRootSchedule.binaryLength q+two*j) one := by
  let b := GaussianRootSchedule.binaryLength q
  have upper : Γ ⊢[PRAAx] le (succ i) (pw two (b+two*j)) :=
    le_trans hi (le_congr (.eqRefl _) (pw_add two b (two*j)).eqSymm
      (mul_le_mul_right (ComplexQuarticDyadicTail.dyadic j) (GaussianRootSchedule.binary_length_correct q).andE₁))
  exact bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (displaced_argument_bounded z p (succ i) (b+two*j) one one (Common.one_le_succ i) upper (le_refl one) hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalHarmonicLogDyadicBound
