import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedRawPrefixOrdinateIncrement

/-!
# The harmonic bound for the amplitude of a Dirichlet row at real part at least one

The amplitude of the `N`-th row of the literal Dirichlet prefix at the real part `a/b` is the
product `χ(N)·N^(-a/b)` of the sampled character value and the sampled real weight.

* `harmonic_amplitude`: for `1 ≤ b ≤ a` and `1 ≤ N` the amplitude is at most `2 / N`.

At real part at least two the amplitude is at most `2 / N²`
(`RetainedRawPrefixOrdinateIncrement.amplitude_bound`); the present bound is the one available on
the whole closed half-plane to the right of one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample)
open ComplexQuarticVariation (weight weight_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product)
open GeneratedExponentTables (count)
open RawCharacterRightStripTail (power_weight)
open RetainedRawPrefixOrdinateIncrement (amplitude)
open LocalEulerScheduledUnit (sample_unit_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sampled real weight `N^(-a/b)` is at most `1 / N` when `a/b ≥ 1`. -/
theorem harmonic_weight (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weight K a b N) one N :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) hN
    (le_congr ((congrMul (Common.pw_one N) (.eqRefl (rootWeight K a b N))).eqTrans (mul_comm _ _))
      (one_mul _).eqSymm
      (power_weight one K a b N hb (le_congr (one_mul b).eqSymm (.eqRefl _) ha) hN))
    (weight_bound K a b N)

/-- **The harmonic amplitude bound.** The amplitude `χ(N)·N^(-a/b)` of a Dirichlet row is at most
`2 / N` on the closed half-plane `a/b ≥ 1`. -/
theorem harmonic_amplitude (q o c K a b N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (amplitude q o c K a b N) two N := by
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have raw := bounded_product (sample q o c N) (weight K a b N) (num 65) (num 64) one N h64 hN
    (sample_unit_reserve q o c N hq ho hc) (harmonic_weight K a b N hb ha hN)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h64 hN) hN
    (le_of_eq_add (d := num 63*N) (by ipra_ring)) raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerHarmonicAmplitude
