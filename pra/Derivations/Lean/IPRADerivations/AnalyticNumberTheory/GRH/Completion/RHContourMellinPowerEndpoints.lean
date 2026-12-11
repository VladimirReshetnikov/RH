import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinLowerEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinStrictRight

/-! A certified strict-right gap controls the upper endpoint of a
single power primitive, with no factor from the spectral denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPowerEndpoints

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianEulerRealPowerLowerOrder (coefficient_axis)
open GaussianEulerVerticalExponentReference (source)
open GaussianEulerVerticalNativeProjection (argument imaginary_zero upper_source)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderMellinCutoffDecay (real_cutoff_power)
open PrimeRemainderMellinDecayBenchmark (reference)
open PrimeRemainderMellinPowerProjection (power_norm_transfer)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_at_cutoff (p z R B T b : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] source z R B (b*T) b)
    (gap : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (argument z) B)) (fstT (coefficient (reference one) one)))
    (clock : Γ ⊢[PRAAx] le T (unit p)) : Γ ⊢[PRAAx] bounded (point p z B (b*T) b) (num 4) T := by
  let U := unit p
  let r := argument z
  have hU := unit_positive (Γ := Γ) p
  have equal : Γ ⊢[PRAAx] b*T ≐ b*pw T one := congrMul (.eqRefl _) (pw_one T).eqSymm
  have admit : Γ ⊢[PRAAx] source r R B (b*pw T one) b :=
    .andI (upper_source z R B hz.andE₁)
      (.andI (le_congr (.eqRefl _) equal hz.andE₂.andE₁) hz.andE₂.andE₂)
  have t := real_cutoff_power p r R B T one b hT (le_refl _) hR admit
    (coefficient_axis r B hz.andE₁.andE₁ (imaginary_zero z)) gap
  have read : Γ ⊢[PRAAx] point p r B (b*pw T one) b ≐ point p r B (b*T) b := by
    ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl p,.eqRefl r,.eqRefl B,equal.eqSymm,.eqRefl b] using [point]
  have paid := power_norm_transfer p z R B (b*T) b (U+T) (U*T) hz (positive_product _ _ hU hT)
    (bound_congr read (.eqRefl _) (.eqRefl _) t)
  have oldDen := positive_product _ _ (positive_product _ _ hU hT) hU
  refine bounded_radius_mono _ _ _ _ _ oldDen hT ?_ paid
  ipra_le (3*𝔞 U*𝔞 T)*sl clock

#print axioms power_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPowerEndpoints
