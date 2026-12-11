import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelEulerFactorName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueStep
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! A literal local factor at real part at least one half has norm at
least one quarter at sufficiently late observations. Off the source
unit group the observed factor is exactly one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelEulerFactorLower

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelEulerFactorName (factor nameF data name_at_literal_factor)
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelPrimePrefix (source_sample_zero)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (qone bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qone_canonical qsub_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerWithError (lower_after_error)
open LocalEulerScheduledUnit (sample_unit_reserve)
open RawCharacterRightStripTail (phase_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For N at least two and real part at least one half, the compiled
real weight is at most 5/7. -/
theorem half_weight (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hσ : Γ ⊢[PRAAx] le b (two*a))
    (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] le (num 7*rootWeight K a b N) (num 5*unit K) := by
  let w := rootWeight K one two N
  let u := unit K
  have h2b : Γ ⊢[PRAAx] le one (two*b) := by ipra_pos with [hb]
  have same : Γ ⊢[PRAAx] rootWeight K a b N ≐ rootWeight K (two*a) (two*b) N :=
    rw_equivalent_exponents K N hb h2b (by ipra_ring)
  have half : Γ ⊢[PRAAx] rootWeight K b (two*b) N ≐ w :=
    rw_equivalent_exponents K N h2b Common.one_le_two (by ipra_ring)
  have capped : Γ ⊢[PRAAx] le (rootWeight K a b N) w := by
    ipra_rw [same, ← half]
    exact rw_exponent_anti K (two*b) N h2b (le_trans Common.one_le_two hN) hσ
  have base : Γ ⊢[PRAAx] le ((w*w)*N) (u*u) := by
    ipra_rw [← Common.pw_two w, ← pw_one N, ← Common.pw_two u, pw_pow two K two]
    exact rw_spec_le K one two N Common.one_le_two
  have fit : Γ ⊢[PRAAx] le (num 49) (num 25*N) := by ipra_le! with [hN]
  have clear := le_trans (mul_le_mul_right (w*w) fit)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 25) base))
  have square : Γ ⊢[PRAAx] le (pw (num 7*w) two) (pw (num 5*u) two) := by
    ipra_rw* [Common.pw_two]
    exact le_congr (by ipra_ring) (by ipra_ring) clear
  exact le_trans (mul_le_mul_left (num 7) capped) (PowerCleared.pw_le_cancel square)

private theorem prime_sample_bound (q j c K p N a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hσ : Γ ⊢[PRAAx] le b (two*a))
    (hN : Γ ⊢[PRAAx] le two N) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (primeSample q j c K p N a b u v den) (num 3) (num 4) := by
  have realWeight : Γ ⊢[PRAAx] bounded (weight K a b N) (num 5) (num 7) := by
    ipra_radius_mono (weight_bound K a b N) with [half_weight K a b N hb hσ hN]
  have phase := phase_bound p N u v den (le_trans Common.one_le_two hN) hden hp
  have coeff := sample_unit_reserve q j c N (Common.pos_of_one_le hq) hj hc
  have h7 : Γ ⊢[PRAAx] le one (num 7) := by ipra_pos
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_pos
  ipra_radius_mono (bounded_product _ _ _ _ _ _ h64 (positive_product _ _ h7 h64) coeff
    (bounded_product _ _ _ _ _ _ h7 h64 realWeight phase))

/-- The literal named factor has the local quarter lower bound. -/
theorem named_factor_lower (r q j N a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hr : Γ ⊢[PRAAx] le (num 26) r) (hb : Γ ⊢[PRAAx] le one b)
    (hσ : Γ ⊢[PRAAx] le b (two*a)) (hN : Γ ⊢[PRAAx] le two N)
    (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] lower (ap2 nameF r (data q j N a b u v den)) one (num 4) := by
  let p := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost r
  let c := phasePrecisionFloor p
  let K := RawCharacterRealWeightAgreement.rawClock p b
  let e := primeSample q j c K p N a b u v den
  let f := factor q j c K p N a b u v den
  have later : Γ ⊢[PRAAx] le (num 26) p := le_trans hr (le_add_right _ _)
  have hc : Γ ⊢[PRAAx] le (num 552) c := by
    unfold c phasePrecisionFloor
    ipra_le! with [later]
  have hp : Γ ⊢[PRAAx] le (num 7) p := by ipra_le! with [later]
  have small := prime_sample_bound q j c K p N a b u v den hq hj hc hp hb hσ hN hden
  have near : Γ ⊢[PRAAx] bounded (qsub qone f) (num 3) (num 4) := by
    have eq : Γ ⊢[PRAAx] qsub qone f ≐ e := by
      unfold f factor e primeSample
      ipra_gauss_eq
    ipra_metric_congr small with [eq]
  have h4 := Common.one_le_succ (Γ := Γ) (num 3)
  have start := LargeValueStep.lower_weaken qone (one+num 3) (num 4) (one+one) two
    h4 Common.one_le_two (by ipra_le!) LargeValueStep.one_lower
  ipra_rw [name_at_literal_factor r q j N a b u v den]
  exact lower_after_error qone f one (num 3) (num 4) (Common.one_le_succ (num 2)) h4 start near

/-- Every observation at a nonunit is the exact neutral factor. -/
theorem named_factor_one_of_nonunit (r q j N a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hu : Γ ⊢[PRAAx] neg (gcd N q ≐ one)) :
    Γ ⊢[PRAAx] ap2 nameF r (data q j N a b u v den) ≐ qone := by
  let p := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost r
  let c := phasePrecisionFloor p
  let w := weightedPhase (RawCharacterRealWeightAgreement.rawClock p b) p a b u v den N
  have zero := source_sample_zero q j c N (Common.pos_of_one_le hq) hj hu
  have product := (qmul_congr zero (.eqRefl w)).eqTrans (qmul_zero_left w)
  exact (name_at_literal_factor r q j N a b u v den).eqTrans
    ((qsub_congr (.eqRefl qone) product).eqTrans (qsub_zero_right qone qone_canonical))

#print axioms half_weight
#print axioms named_factor_lower
#print axioms named_factor_one_of_nonunit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelEulerFactorLower
