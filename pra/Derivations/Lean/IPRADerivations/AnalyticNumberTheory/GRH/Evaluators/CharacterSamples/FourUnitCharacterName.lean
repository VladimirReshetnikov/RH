import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResiduePrefix
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.LogicTactics

/-! Schedule the literal four-residue prefix of a certified period and transfer its
margin to the raw Dirichlet name and the prescribed centered vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalFiniteSum (sum_index_congr)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortCutoff shortPrefix comparisonCost inputPrecision name_against_prefix)
open RetainedCharacterDyadicRadius (phaseClock)
open QuadraticRightBoxGrid (centeredVertex)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block)
open ChangedLevelCharacterSamples (sample)
open FourResidueAxisMargin (cycle)
open RetainedCharacterCycle (cycleSum)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)

structure PeriodCertificate (q h y : ℕ) : Prop where
  positive : 1 ≤ q
  offset : 1 ≤ h
  middle : 2 ≤ y
  period : FourResiduePrefix.periodLaw q h y
  cycle_readback : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (o c : PTm k), (Δ ⊢[PRAAx] lt o (count (num q))) →
    let Q : PTm k := num q
    let T := entry (block Q) o
    let z := sample Q o c
    Δ ⊢[PRAAx] cycleSum (sndT T) Q (fstT T) c ≐ cycle (z (one+num h)) (z (num y)) (z (num y+num h))

variable (m h y : ℕ)

theorem prefix_lower (g : PeriodCertificate m h y) (M o c K p a b tp tn den s : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count (num m))) (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a))
    (hd : Γ ⊢[PRAAx] le one den) (axis : Γ ⊢[PRAAx] tp ≐ tn)
    (weightClock : Γ ⊢[PRAAx] le (num 128*succ M) (unit K))
    (samples : Γ ⊢[PRAAx] le (num 384*succ M+one) (unit s))
    (hc : Γ ⊢[PRAAx] le (phaseClock s) c) (cyc : Γ ⊢[PRAAx] le (cycleSamplePrecision (num m) s) c) :
    Γ ⊢[PRAAx] lower (shortPrefix (succ M*num m) (num m) o c K p a b tp tn den) one (num 128) :=
  lower_congr (FourResiduePrefix.prefix_eq m h y g.period (succ M) o c K p a b tp tn den ho hd axis).eqSymm (.eqRefl _) (.eqRefl _)
    (FourResidueCharacterMass.lower_at M K a b (num m) (num h) (num y) o c s (Foundations.NumeralPrimes.num_le g.positive)
      ho hb half (Foundations.NumeralPrimes.num_le g.offset) (Foundations.NumeralPrimes.num_le g.middle)
      weightClock samples hc cyc (g.cycle_readback o c ho))

def observation (R : PTm n) := binaryLength (num 256*comparisonCost (num m) R)

theorem raw_lower (g : PeriodCertificate m h y) (s o a b tp tn den R : PTm n)
    (source : Γ ⊢[PRAAx] RawCharacterCauchyName.source (num m) o a b tp tn den R)
    (real : Γ ⊢[PRAAx] tp ≐ tn) (hs : Γ ⊢[PRAAx] le (observation m R) s) :
    Γ ⊢[PRAAx] lower (ap2 RawCharacterGrowingWeightName.nameF s
      (RawCharacterGrowingWeightName.data (num m) o a b tp tn den R)) one (num 256) := by
  have hq : Γ ⊢[PRAAx] le one (num m) := Foundations.NumeralPrimes.num_le g.positive
  let t := s+binaryLength R
  let M := unit (two*t)
  let H := shortCutoff (num m) t
  let j := binaryLength (num 384*M+one)
  let k := inputPrecision s H
  let K := k+binaryLength (num 128*M)
  let c := phasePrecisionFloor k+(phaseClock j+RetainedCharacterDyadicCycle.cycleSamplePrecision (num m) j)
  let P (N : PTm n) := shortPrefix N (num m) o c K k a b tp tn den
  let raw := ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data (num m) o a b tp tn den R)
  let C := comparisonCost (num m) R
  have eM := Common.pos_of_one_le (by ipra_metric_pos : Γ ⊢[PRAAx] le one M)
  have region : Γ ⊢[PRAAx] le R H :=
    le_trans (binary_length_correct R).andE₁
      (le_trans (unit_monotone (by ipra_le! using [t] : Γ ⊢[PRAAx] le (binaryLength R) (two*t)))
        (le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M hq)))
  have compare : Γ ⊢[PRAAx] distanceBounded raw (P H) C (unit s) :=
    name_against_prefix s t (num m) o c K k a b tp tn den R source (le_add_right _ _)
      region (le_add_right _ _) (le_add_right _ _) (le_refl _)
  have cost : Γ ⊢[PRAAx] le (num 256*C) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone hs)
  have weights : Γ ⊢[PRAAx] le (num 128*succ (pred M)) (unit K) :=
    le_congr (congrMul (.eqRefl _) eM) (.eqRefl _)
      (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _)))
  have samples : Γ ⊢[PRAAx] le (num 384*succ (pred M)+one) (unit j) :=
    le_congr (congrAdd (congrMul (.eqRefl _) eM) (.eqRefl _)) (.eqRefl _) (binary_length_correct _).andE₁
  have src := source
  dsimp only [RawCharacterCauchyName.source] at src
  ipra_rcases src as ⟨_, ho, hb, half, hd, _⟩
  have floor := prefix_lower m h y g (pred M) o c K k a b tp tn den j ho hb half hd real
    weights samples (by ipra_le! using [c]) (by ipra_le! using [c])
  have plen : Γ ⊢[PRAAx] P (succ (pred M)*num m) ≐ P H :=
    sum_index_congr CorrectedCharacterWeightedTail.body
      ((congrMul eM.eqSymm (.eqRefl _)).eqTrans (mul_comm M (num m))) (.eqRefl _)
  have base := lower_congr plen (.eqRefl _) (.eqRefl _) floor
  have near : Γ ⊢[PRAAx] distanceBounded (P H) raw (one*one) (two*num 128) := by
    ipra_radius_mono compare with [cost]
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (lower_after_relative_error (P H) raw one (num 128) one (Common.one_le_succ (num 127)) (le_refl one) base near)

/-- The raw observation for the analytic tail can be arbitrarily late.
The original Taylor stage only needs to pay the fixed observation s=12. -/
theorem stored_lower (g : PeriodCertificate m h y) (o J S H i j k : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num m)))
    (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (real : Γ ⊢[PRAAx] j ≐ S*H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 12)) k) :
    Γ ⊢[PRAAx] lower (RetainedTaylorEvaluationName.scheduled (num m) o J k (centeredVertex J S H i j))
      one (num 512) := by
  let q : PTm n := num m
  have hq : Γ ⊢[PRAAx] le one (num m) := Foundations.NumeralPrimes.num_le g.positive
  let s : PTm n := num 12
  let r := s+observation m H
  let z := centeredVertex J S H i j
  let T := RetainedTaylorEvaluationName.scheduled q o J k z
  let x := RetainedTaylorEvaluationName.data q o J z
  let data := RawCharacterGrowingWeightName.data q o i S j (S*H) S H
  let A := ap2 RetainedTaylorEvaluationName.nameF s x
  let B := ap2 RawCharacterGrowingWeightName.nameF r data
  have hj : Γ ⊢[PRAAx] le j (two*(S*H)) := by ipra_le! with [real]
  have src : Γ ⊢[PRAAx] RawCharacterCauchyName.source q o i S j (S*H) S H :=
    .andI hq (.andI ho (.andI hS (.andI half (.andI hS
      (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj)))))
  have floor := raw_lower m h y g r o i S j (S*H) S H src real (le_add_left _ _)
  have agreement := RetainedReportVertexAgreement.cross_agreement_at_vertex q o J S H i j hq ho hS half hr hj hH
  have comparison := GaussianNameEquivalence.cross_at RetainedTaylorEvaluationName.nameF
    RawCharacterGrowingWeightName.nameF x data s r agreement
  have ca : Γ ⊢[PRAAx] distanceBounded A B two (unit s) := by
    ipra_radius_mono comparison with
      [mul_le_mul_left (unit s) (unit_monotone (by ipra_le! using [r] : Γ ⊢[PRAAx] le s r))]
  have hl : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le! with [half]
  have tSrc := RetainedCenterVertexCollar.vertex_source q o J S H i j hq ho hS hl hr hj hH
  have ta : Γ ⊢[PRAAx] distanceBounded T A one (unit s) := by
    ipra_dist_congr (RetainedTaylorEvaluationName.later_observation s k q o J z tSrc hk) with
      [RetainedTaylorEvaluationName.sample_at s q o J z]
  have near : Γ ⊢[PRAAx] distanceBounded B T (one*one) (two*num 256) := by
    ipra_metric_chain [ca, ta]
    exact le_congr (.eqRefl _) (congrMul (.eqRefl (one*one)) (pw_numeral 2 12)).eqSymm
      (le_of_eq_add (d := num 2560) (by ipra_ring))
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (lower_after_relative_error B T one (num 256) one (Common.one_le_succ (num 255)) (le_refl one) floor near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterName
