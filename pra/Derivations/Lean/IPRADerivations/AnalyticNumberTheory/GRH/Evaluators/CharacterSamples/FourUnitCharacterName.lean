import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResiduePrefix
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement

/-! Schedule the literal four-residue prefix of a certified period and transfer its
margin to the raw Dirichlet name and the prescribed centered vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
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
  have hM := unit_positive (Γ := Γ) (two*t)
  have eM := Common.pos_of_one_le hM
  have region : Γ ⊢[PRAAx] le R H :=
    le_trans (le_trans (binary_length_correct R).andE₁ (unit_monotone (le_trans (le_add_left (binaryLength R) s)
      (le_congr (one_mul t) (.eqRefl _) (mul_le_mul_right t Common.one_le_two)))))
      (le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M hq))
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
  have floor := prefix_lower m h y g (pred M) o c K k a b tp tn den j source.andE₂.andE₁
    source.andE₂.andE₂.andE₁ source.andE₂.andE₂.andE₂.andE₁ source.andE₂.andE₂.andE₂.andE₂.andE₁ real
    weights samples (le_trans (le_add_right _ _) (le_add_left _ _)) (le_trans (le_add_left _ _) (le_add_left _ _))
  have plen : Γ ⊢[PRAAx] P (succ (pred M)*num m) ≐ P H :=
    sum_index_congr CorrectedCharacterWeightedTail.body
      ((congrMul eM.eqSymm (.eqRefl _)).eqTrans (mul_comm M (num m))) (.eqRefl _)
  have base := lower_congr plen (.eqRefl _) (.eqRefl _) floor
  have h256 : Γ ⊢[PRAAx] le one (two*num 128 : PTm n) :=
    positive_product _ _ Common.one_le_two (Common.one_le_succ (num 127))
  have near := distance_radius_mono (P H) raw C (unit s) (one*one) (two*num 128) (unit_positive s) h256
    (le_congr (by ipra_ring) (by ipra_ring) cost) (distance_symmetric _ _ _ _ (unit_positive _) compare)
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
  have hj : Γ ⊢[PRAAx] le j (two*(S*H)) :=
    le_congr real.eqSymm (.eqRefl _) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))
  have src : Γ ⊢[PRAAx] RawCharacterCauchyName.source q o i S j (S*H) S H :=
    .andI hq (.andI ho (.andI hS (.andI half (.andI hS
      (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj)))))
  have floor := raw_lower m h y g r o i S j (S*H) S H src real (le_add_left _ _)
  have agreement := RetainedReportVertexAgreement.cross_agreement_at_vertex q o J S H i j hq ho hS half hr hj hH
  have comparison := GaussianNameEquivalence.cross_at RetainedTaylorEvaluationName.nameF
    RawCharacterGrowingWeightName.nameF x data s r agreement
  have hu := unit_positive (Γ := Γ) s
  have hv := unit_positive (Γ := Γ) r
  have radius : Γ ⊢[PRAAx] le ((unit s+unit r)*unit s) (two*(unit s*unit r)) := by
    have h := mul_le_mul_left (unit s) (unit_monotone (Γ := Γ) (le_add_right s (observation m H)))
    ipra_le sl h
  have ca : Γ ⊢[PRAAx] distanceBounded A B two (unit s) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hu hv) hu radius comparison
  have hl : Γ ⊢[PRAAx] le S (num 32*i) := by ipra_le sl half + 30*sl (zero_le i)
  have tSrc := RetainedCenterVertexCollar.vertex_source q o J S H i j hq ho hS hl hr hj hH
  have ta : Γ ⊢[PRAAx] distanceBounded T A one (unit s) :=
    distance_congr (.eqRefl _) (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedTaylorEvaluationName.later_observation s k q o J z tSrc hk)
  have entire := distance_triangle_same B A T two one (unit s) hu (distance_symmetric _ _ _ _ hu ca)
    (distance_symmetric _ _ _ _ hu ta)
  have d := positive_product (Γ := Γ) two (num 256) Common.one_le_two (Common.one_le_succ (num 255))
  have room : Γ ⊢[PRAAx] le ((two+one)*(two*num 256)) ((one*one)*unit s) := by
    exact le_congr (.eqRefl _) (congrMul (.eqRefl (one*one)) (pw_numeral 2 12)).eqSymm
      (le_of_eq_add (d := num 2560) (by ipra_ring))
  have near := distance_radius_mono B T _ _ (one*one) (two*num 256) hu d room entire
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (lower_after_relative_error B T one (num 256) one (Common.one_le_succ (num 255)) (le_refl one) floor near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterName
