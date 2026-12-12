import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallOrdinateWeightedPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.SmallOrdinateBudget

/-! A fixed finite observation compares the original signed raw Dirichlet
name with its certified real prefix at the same modulus and coefficient clocks. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateRawFloor
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open PrincipalPoleOrdinateFloor (height)
open RawCharacterPrunedSampling (shortCutoff shortPrefix comparisonCost inputPrecision name_against_prefix)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One complete-period prefix margin, evaluated at the actual original
coefficients and allowed to refine all three finite clocks. -/
def realPrefix (m : ℕ) : Prop := ∀ {n : ℕ} {Δ : List (Fm PTm n)} (M o c K p a b tn den s : PTm n),
  (Δ ⊢[PRAAx] lt o (count (num m))) → (Δ ⊢[PRAAx] le one b) → (Δ ⊢[PRAAx] le b (two*a)) →
  (Δ ⊢[PRAAx] le one den) → (Δ ⊢[PRAAx] le (num 128*succ M) (unit K)) →
  (Δ ⊢[PRAAx] le (num 384*succ M+one) (unit s)) →
  (Δ ⊢[PRAAx] le (phaseClock s) c) → (Δ ⊢[PRAAx] le (cycleSamplePrecision (num m) s) c) →
  (Δ ⊢[PRAAx] lower (shortPrefix (succ M*num m) (num m) o c K p a b tn tn den) one (num 128))

theorem of_four (m h y : ℕ) (g : FourUnitCharacterName.PeriodCertificate m h y) : realPrefix m :=
  fun M o c K p a b tn den s ho hb half hd weights samples phase cyc =>
    FourUnitCharacterName.prefix_lower m h y g M o c K p a b tn tn den s ho hb half hd (.eqRefl tn)
      weights samples phase cyc

theorem of_two (m r : ℕ) (period : TwoResidueCharacterAxis.periodLaw m r) (mpos : 1≤m) (rpos : 2≤r) : realPrefix m := by
  intro n Δ M o c K p a b tn den s ho hb half hd _ samples phase _
  have need : Δ ⊢[PRAAx] le (num 8*succ M+one) (unit s) := by ipra_le! with [samples]
  have bound := TwoResidueCharacterAxis.prefix_lower m r period (Foundations.NumeralPrimes.num_le mpos)
    (Foundations.NumeralPrimes.num_le rpos) M o c K p a b tn tn den s ho hb half hd (.eqRefl _) phase need
  exact PrincipalRawPoleSample.lower_weaken _ one (num 128) one (num 8) (by ipra_pos) (by ipra_pos) (by ipra_le!) bound

/-- A 36-bit sample of the genuine signed raw name has magnitude at least
1/256 throughout the physical band |Im(s)| ≤ 2^(-70). -/
theorem signed_raw_wide (m : ℕ) (floor : realPrefix m) (mpos : 1≤m) (small : m≤12)
    (o a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num m))) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (band : Γ ⊢[PRAAx] le (unit (num 70)*height tp tn) den) :
    Γ ⊢[PRAAx] lower (ap2 RawCharacterGrowingWeightName.nameF (num 36)
      (RawCharacterGrowingWeightName.data (num m) o a b tp tn den one)) one (num 256) := by
  let q : PTm n := num m
  let s : PTm n := num 36
  let j : PTm n := num 86
  let M := unit (num 72 : PTm n)
  let N := shortCutoff q s
  let p := inputPrecision s N
  let K := p+j
  let c := phasePrecisionFloor p+(phaseClock j+cycleSamplePrecision q j)
  let A := shortPrefix N q o c K p a b tn tn den
  let B := shortPrefix N q o c K p a b tp tn den
  let X := ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q o a b tp tn den one)
  have hq : Γ ⊢[PRAAx] le one q := Foundations.NumeralPrimes.num_le mpos
  have qm : Γ ⊢[PRAAx] le q (num 12) := Foundations.NumeralPrimes.num_le small
  have hm : Γ ⊢[PRAAx] le one M := by ipra_pos using [M, unit]
  have eM := Common.pos_of_one_le hm
  have jPaid : Γ ⊢[PRAAx] le (phaseClock j) c := by ipra_le! using [c, p, j, q]
  have cyPaid : Γ ⊢[PRAAx] le (cycleSamplePrecision q j) c := by ipra_le! using [c, p, j, q]
  have weights : Γ ⊢[PRAAx] le (num 128*succ (pred M)) (unit K) := by
    have hK := unit_monotone (le_add_left (Γ := Γ) j p)
    ipra_le! with [eM, SmallOrdinateBudget.weight_budget (Γ := Γ), hK] using [M, K, j]
  have samples : Γ ⊢[PRAAx] le (num 384*succ (pred M)+one) (unit j) := by
    ipra_le! with [eM, SmallOrdinateBudget.sample_budget (Γ := Γ)] using [M, j]
  have length : Γ ⊢[PRAAx] succ (pred M)*q ≐ N := (congrMul eM.eqSymm (.eqRefl q)).eqTrans
    ((mul_comm M q).eqTrans (SmallOrdinateBudget.cutoff_at q).eqSymm)
  have low := floor (pred M) o c K p a b tn den j ho hb half hd weights samples jPaid cyPaid
  have base : Γ ⊢[PRAAx] lower A one (num 128) :=
    lower_congr (sum_index_congr CorrectedCharacterWeightedTail.body length (.eqRefl _)) (.eqRefl _) (.eqRefl _) low
  have level : Γ ⊢[PRAAx] le (height tp tn) (one*den) := by
    ipra_le! with [band, ((by ipra_pos using [unit]) : Γ ⊢[PRAAx] le one (unit (num 70)))]
  have src : Γ ⊢[PRAAx] RawCharacterCauchyName.source q o a b tp tn den one :=
    .andI hq (.andI ho (.andI hb (.andI half (.andI hd (ComplexPhaseVariation.coefficient_bound _ _ _ one hd level)))))
  have Npos : Γ ⊢[PRAAx] le one N := by
    ipra_le! with [SmallOrdinateBudget.cutoff_at (Γ := Γ) q, ((by ipra_pos with [hq, hm]) : Γ ⊢[PRAAx] le one (q*M))]
      using [N, q, s, M, unit]
  have cofinal : Γ ⊢[PRAAx] distanceBounded X B (comparisonCost q one) (unit s) :=
    name_against_prefix s s q o c K p a b tp tn den one src (le_refl _) Npos (le_add_right _ _) (le_add_right _ _) (le_refl _)
  have variation := SmallOrdinateWeightedPrefix.short_prefix N q o c K p a b tp tn den j (num 62) (num 76)
    (unit (num 70)) (num 25) hq ho jPaid hd hb half (SmallOrdinateBudget.cutoff_bound q qm)
    (SmallOrdinateBudget.weighted_start q hq) band SmallOrdinateBudget.weighted_phase_room
  have h512 : Γ ⊢[PRAAx] le one (num 512) := by ipra_pos
  have e1 := distance_radius_mono X B _ _ one (num 512) (by ipra_pos using [s, unit]) h512
    (by ipra_le! with [SmallOrdinateBudget.cost_budget q qm] using [q, s]) cofinal
  have e2 := distance_radius_mono B A _ _ one (num 512) (by ipra_pos using [unit]) h512
    (by ipra_le! with [SmallOrdinateBudget.weighted_error_budget q qm] using [q]) variation
  have close := distance_symmetric X A (one+one) (num 512) h512 (distance_triangle_same X B A one one (num 512) h512 e1 e2)
  have fit := distance_radius_mono A X _ _ (one*one) (two*num 128) h512 (by ipra_pos) (by ipra_le!) close
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (lower_after_relative_error A X one (num 128) one (by ipra_pos) (le_refl one) base fit)
theorem signed_raw (m : ℕ) (floor : realPrefix m) (mpos : 1≤m) (small : m≤12)
    (o a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num m))) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (band : Γ ⊢[PRAAx] le (unit (num 94)*height tp tn) den) :
    Γ ⊢[PRAAx] lower (ap2 RawCharacterGrowingWeightName.nameF (num 36)
      (RawCharacterGrowingWeightName.data (num m) o a b tp tn den one)) one (num 256) :=
  signed_raw_wide m floor mpos small o a b tp tn den ho hb half hd
    (by ipra_le! with [unit_monotone (by ipra_le! : Γ ⊢[PRAAx] le (num 70) (num 94)), band])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateRawFloor
