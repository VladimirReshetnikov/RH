import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianExponentialCeilingLogarithm
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScaleOrder
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceCrossArchimedeanCeiling

/-! # Logarithmic payment for the computed cross-completion ceiling

The ceiling is formed from the original signed short and auxiliary
charges. A dyadic payment controls its original logarithm. The same
bound applies after raising the literal positive ratio to the power
used in the norm comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionCeilingLogarithm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDelayedExponentialLogSource (compactFloor subst_compactFloor)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianExponentialCeilingLogarithm
  (exponential_ceiling_logarithm_distance subst_ceilingNumerator subst_ceilingDenominator)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameBounds (U subst_U)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator exponential_ceiling_order)
open GaussianNamedInverseRate (rateNumerator rateDenominator denominator_positive)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianPositiveRationalLogarithm (logF source)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalValueBounds (upper upper_of_radius upper_congr upper_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "logData" => GaussianPositiveRationalLogarithm.data
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

abbrev capRadius (D : PTm n) (a : ZT n) : PTm n := RationalLogarithmRate.capRadius D a

abbrev ceilingLogCost (D : PTm n) (a : ZT n) : PTm n := RationalLogarithmRate.ceilingLogCost D a

ipra_subst capRadius
ipra_subst ceilingLogCost

/-- The original logarithm of the actual ceiling is at most the
original signed exponent plus the paid rational amount. -/
theorem paid_ceiling_logarithm_order (D E p : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D a*D) (E*unit p)) :
    let x := embed (normalize a D)
    let R := capRadius D a
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] source Uc Vc ⋏
      realOrder logF constantF (logData Uc Vc) (embed (normalize (a+ZT.ofNat E) D)) :=
  RationalLogarithmRate.paid_ceiling_logarithm_order D E p a hD hPay

/-- Multiplying the bound by the exponent of the literal archimedean
factor preserves the exact original positive-rational logarithm. -/
theorem rational_logarithm_power_order (Uc Vc S D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] source Uc Vc)
    (h : Γ ⊢[PRAAx] realOrder logF constantF (logData Uc Vc) (embed (normalize a D))) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (pw Uc S) (pw Vc S)) (embed (normalize (ZT.ofNat S*a) D)) :=
  RationalLogarithmRate.rational_logarithm_power_order Uc Vc S D a hD hs h

/-- The powered rational factor uses the ceiling of the original
completed short and auxiliary exponent at its unchanged signed scale. -/
theorem paid_completion_archimedean_logarithm (k r S D E p : PTm n) (a e : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D (TerminalCompletionExponential.completionExponent k r a e)*D) (E*unit p)) :
    let v := TerminalCompletionExponential.completionExponent k r a e
    let x := embed (normalize v D)
    let R := capRadius D v
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] source Uc Vc ⋏
      realOrder logF constantF (logData (pw Uc S) (pw Vc S)) (embed (normalize (ZT.ofNat S*(v+ZT.ofNat E)) D)) := by
  intro v x R Uc Vc
  have h := paid_ceiling_logarithm_order D E p v hD hPay
  exact .andI h.andE₁ (rational_logarithm_power_order Uc Vc S D (v+ZT.ofNat E) hD h.andE₁ h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionCeilingLogarithm
