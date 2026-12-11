import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelEulerFactorName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueStep
import IPRADerivations.Core.BinderTactics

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
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (qone bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qone_canonical qsub_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalLowerBounds (lower lower_congr)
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
  have h2b := positive_product two b Common.one_le_two hb
  have same : Γ ⊢[PRAAx] rootWeight K a b N ≐ rootWeight K (two*a) (two*b) N :=
    rw_equivalent_exponents K N hb h2b (by ipra_ring)
  have half : Γ ⊢[PRAAx] rootWeight K b (two*b) N ≐ w :=
    rw_equivalent_exponents K N h2b Common.one_le_two (by ipra_ring)
  have decrease := rw_exponent_anti K (two*b) N h2b (le_trans Common.one_le_two hN) hσ
  have capped := le_congr same.eqSymm half decrease
  have base : Γ ⊢[PRAAx] le ((w*w)*N) (u*u) :=
    le_congr (congrMul (Common.pw_two w) (pw_one N))
      ((pw_pow two K two).eqSymm.eqTrans (Common.pw_two u))
      (rw_spec_le K one two N Common.one_le_two)
  have fit : Γ ⊢[PRAAx] le (num 49) (num 25*N) :=
    le_trans (by ipra_le!) (mul_le_mul_left (num 25) hN)
  have square : Γ ⊢[PRAAx] le (pw (num 7*w) two) (pw (num 5*u) two) := by
    have clear : Γ ⊢[PRAAx] le (num 49*(w*w)) (num 25*(u*u)) :=
      le_trans (mul_le_mul_right (w*w) fit)
        (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 25) base))
    exact le_congr ((Common.pw_two _).eqTrans (by ipra_ring)).eqSymm
      ((Common.pw_two _).eqTrans (by ipra_ring)).eqSymm clear
  exact le_trans (mul_le_mul_left (num 7) capped) (PowerCleared.pw_le_cancel square)

private theorem prime_sample_bound (q j c K p N a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hσ : Γ ⊢[PRAAx] le b (two*a))
    (hN : Γ ⊢[PRAAx] le two N) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (primeSample q j c K p N a b u v den) (num 3) (num 4) := by
  have h7 := Common.one_le_succ (Γ := Γ) (num 6)
  have h64 := Common.one_le_succ (Γ := Γ) (num 63)
  have realWeight : Γ ⊢[PRAAx] bounded (weight K a b N) (num 5) (num 7) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) h7
      (le_congr (mul_comm _ _) (.eqRefl _) (half_weight K a b N hb hσ hN)) (weight_bound K a b N)
  have phase := phase_bound p N u v den (le_trans Common.one_le_two hN) hden hp
  have coeff := sample_unit_reserve q j c N (Common.pos_of_one_le hq) hj hc
  have productPhase := bounded_product _ _ _ _ _ _ h7 h64 realWeight phase
  have dPos := positive_product _ _ h7 h64
  have combined := bounded_product _ _ _ _ _ _ h64 dPos coeff productPhase
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h64 dPos)
    (Common.one_le_succ (num 3)) (by ipra_le!) combined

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
  have hc : Γ ⊢[PRAAx] le (num 552) c :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 526) later)
  have hp : Γ ⊢[PRAAx] le (num 7) p := le_trans (by ipra_le!) later
  have small := prime_sample_bound q j c K p N a b u v den hq hj hc hp hb hσ hN hden
  have eq : Γ ⊢[PRAAx] qsub qone f ≐ e := by
    unfold f factor e primeSample
    ipra_gauss_eq
  have near : Γ ⊢[PRAAx] distanceBounded qone f (num 3) (num 4) :=
    bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) small
  have h4 := Common.one_le_succ (Γ := Γ) (num 3)
  have start := LargeValueStep.lower_weaken qone (one+num 3) (num 4) (one+one) two
    h4 Common.one_le_two (by ipra_le!) LargeValueStep.one_lower
  exact lower_congr (name_at_literal_factor r q j N a b u v den).eqSymm (.eqRefl _) (.eqRefl _)
    (lower_after_error qone f one (num 3) (num 4) (Common.one_le_succ (num 2)) h4 start near)

/-- Every observation at a nonunit is the exact neutral factor. -/
theorem named_factor_one_of_nonunit (r q j N a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j (count q))
    (hu : Γ ⊢[PRAAx] neg (gcd N q ≐ one)) :
    Γ ⊢[PRAAx] ap2 nameF r (data q j N a b u v den) ≐ qone := by
  refine (name_at_literal_factor r q j N a b u v den).eqTrans ?_
  unfold factor primeSample
  let p := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost r
  let c := phasePrecisionFloor p
  let w := weightedPhase (RawCharacterRealWeightAgreement.rawClock p b) p a b u v den N
  have zero := source_sample_zero q j c N (Common.pos_of_one_le hq) hj hu
  have product := (qmul_congr zero (.eqRefl w)).eqTrans (qmul_zero_left w)
  exact (qsub_congr (.eqRefl qone) product).eqTrans (qsub_zero_right qone qone_canonical)

#print axioms half_weight
#print axioms named_factor_lower
#print axioms named_factor_one_of_nonunit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelEulerFactorLower
