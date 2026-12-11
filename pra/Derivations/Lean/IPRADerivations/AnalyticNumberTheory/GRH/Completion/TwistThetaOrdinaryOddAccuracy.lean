import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialAt
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonAssembly

/-! A single dyadic accuracy suffices for both sides of the ordinary
odd theta comparison. The grid uses one Gaussian clock for the spatial
and reciprocal samples, with a separate phase observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddAccuracy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianFourierOddPeriodization (subst_period)
open GaussianFourierOddPeriodizationTail (clockCost)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaOrdinaryDualKernel (subst_kernel)
open TwistThetaOrdinaryGaussClock (energyClock)
open TwistThetaOrdinaryOddSpatialAt (spatial_at)
open TwistThetaOrdinaryOddSpatialFunding (head requiredClock head_extends)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaOrdinaryPoissonAssembly (modeAccuracy at_time_of_residues)
open TwistThetaOrdinaryPoissonInterval (atTime)
open TwistThetaOrdinaryResidueComparison (comparisons subst_comparisons subst_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bits (A P D : PTm n) : PTm n := binaryLength (num 4*D + A*modeAccuracy P D)

theorem precision (A P D : PTm n) :
    let t := bits A P D
    Γ ⊢[PRAAx] le (num 4*D) (unit t) ⋏ le (A*modeAccuracy P D) (unit t) := by
  intro t
  have h := (binary_length_correct (Γ := Γ) (num 4*D + A*modeAccuracy P D)).andE₁
  exact .andI (le_trans (le_add_right _ _) h) (le_trans (le_add_left _ _) h)

theorem rescale (m c d P K l F U V z A t B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (pay : Γ ⊢[PRAAx] le (A*B) (unit t))
    (rows : Γ ⊢[PRAAx] comparisons m c d P K l F U V m z A (unit t)) :
    Γ ⊢[PRAAx] comparisons m c d P K l F U V m z one B := by
  unfold comparisons
  ipra_enter [hr] with [hB, pay, rows] using [subst_comparisons, subst_unit]
  ipra_scope r sh Δ
  unfold comparisons at rows
  ipra_specialize rows at r as row with [hr] using [subst_period, subst_factor, subst_kernel, subst_distanceBounded]
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (sh t)) hB
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) row

/-- The spatial estimate is automatic on any common grid meeting these
lower bounds. The only remaining estimate concerns the Fourier modes. -/
theorem at_time (P U V D z N S p q A F m h K l : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one)
    (class7 : Γ ⊢[PRAAx] rem P (num 8) ≐ num 7)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D) (time : Γ ⊢[PRAAx] le U V)
    (back : Γ ⊢[PRAAx] le V (num 16*(P*U)))
    (high : Γ ⊢[PRAAx] le S F) (early : Γ ⊢[PRAAx] le p m) (late : Γ ⊢[PRAAx] le q m)
    (energy : Γ ⊢[PRAAx] le (energyClock P D) l) :
    let t := bits A P D
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let R := requiredClock P N U one (num 16) t z
    (Γ ⊢[PRAAx] le (head P N one (num 16) t) K) →
    (Γ ⊢[PRAAx] le R h) → (Γ ⊢[PRAAx] le R m) →
    (Γ ⊢[PRAAx] le (clockCost c K) (unit m)) →
    (Γ ⊢[PRAAx] comparisons m c d P K l F U V m z A (unit t)) →
    (Γ ⊢[PRAAx] atTime true P U V D z N S p q) := by
  intro t c d R height root value hour modes
  let H := head P N one (num 16) t
  have hP := le_trans Common.one_le_two hp.andE₁
  have low : Γ ⊢[PRAAx] le N (P*H) :=
    le_trans (head_extends P N one (num 16) t) (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hP))
  ipra_rcases precision (Γ := Γ) A P D as ⟨spatial, dual⟩
  have hB : Γ ⊢[PRAAx] le one (modeAccuracy P D) := by ipra_pos with [hP, hD] using [modeAccuracy]
  exact (at_time_of_residues P U V D z N S p q (P*H) F m m l m c d K hp odd class7 hU hV hD time
    low high early late energy)
    (spatial_at m h P N U V t K D z hp odd class7 hU hV time back height root value hour hD spatial)
    (rescale m c d P K l F U V z A t _ hB dual modes)

#print axioms rescale
#print axioms at_time

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddAccuracy
