import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorRawTerminalAgreement

/-! At real part at least one half, a cofinal family of corrected Dirichlet
prefixes approximates the original counted principal Taylor stage without
changing the report resolution. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedCofinalComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open PrincipalRegularizedCofinalTail (cutoff commonPhaseClock subst_rawCorrected)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell suffixPrecision prescribed_stage_eq)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorOuterRows (samplingClock)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterRealWeightAgreement (comparisonBit rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open GaussianRationalReciprocal (bound_congr)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open CountedGridResolutionTerm (resolutionT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shell (q J L : PTm n) :=
  let k := prescribedStage q J L
  activeShell q J (workingPrecision q J k) k

def length (q J L steps : PTm n) := cutoff q two (shell q J L+steps)

def phaseFloor (q J L steps a b u v den : PTm n) :=
  let t := shell q J L
  commonPhaseClock q t steps a b u v den (anchor J) two +
    inputPrecision (workingPrecision q J (prescribedStage q J L)) (shortCutoff q t)

def weightFloor (q J L p b : PTm n) :=
  let k := prescribedStage q J L
  let t := shell q J L
  let s := workingPrecision q J k
  samplingClock q J k (binaryLength q+two*t) (inputPrecision s (shortCutoff q t)) b+rawClock p b

def cost (q J : PTm n) :=
  let A := anchor J
  two*PrincipalRegularizedCofinalTail.cost q A (monus A one+A) A two + ((monus A one+A+one)*num 4+num 7)

private theorem phase_before_weight (q J k B p b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le p (samplingClock q J k B p b) := by
  let m := meshPrecisionAtRadius p B (anchor J)
  let o := observationClockAtRadius p B (anchor J) (termCountFor q J k)
  have po : Γ ⊢[PRAAx] le p o := le_trans (le_add_right _ _) (le_add_right m _)
  have ob : Γ ⊢[PRAAx] le o (o*b) := le_congr (Common.mul_one_right o) (.eqRefl _) (mul_le_mul_left o hb)
  exact le_trans po (le_trans ob (le_trans (le_succ_self _) (le_add_right (comparisonBit o b) _)))

/-- Every later aligned prefix and any pair of clocks above its two
computed floors can be compared directly at real part at least one half with the original prescribed
principal Taylor value. The numerator is independent of the length. -/
theorem against_prescribed_half (q J L steps K p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den) (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J L steps a b u v den) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J L p b) K) :
    let z := centeredQuery J a b u v den
    let k := prescribedStage q J L
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (length q J L steps) q K p a b u v den (anchor J) z)
      (principalValue q J k z) (cost q J) (unit k) := by
  intro z k
  let A := anchor J
  let C := monus A one+A
  let s := workingPrecision q J k
  let t := shell q J L
  let N := shortCutoff q t
  let P := inputPrecision s N
  let K₀ := samplingClock q J k (binaryLength q+two*t) P b
  let F := PrincipalRegularizedCofinalTail.cost q A C A two
  let U := unit steps
  let B := (monus A one+A+one)*num 4
  let D := resolutionT q L (J+num 8)
  have hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have hzA := PrincipalTaylorCommonCutoff.report_integral_radius_at 3 J z hz
  have hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one := bounded_sum_one (radius_bounded _ one (le_refl _)) hzA
  let m := PrincipalTaylorPrescribedBudget.majorantBits q J
  have caps := PrincipalTaylorPrescribedBudget.majorant_caps q J hq
  have mk : Γ ⊢[PRAAx] le (m+m) k := le_congr (.eqRefl _) (prescribed_stage_eq q J L).eqSymm (by
    change Γ ⊢[PRAAx] le (m+m) (m*(num 13+num 11*binaryLength (num 128*L))+num 4)
    ipra_le 11*sl (zero_le m)+11*sl (zero_le (m*binaryLength (num 128*L)))+4)
  have ks : Γ ⊢[PRAAx] le k s := le_add_right _ _
  have st : Γ ⊢[PRAAx] le s t := by
    change Γ ⊢[PRAAx] le s (num 5*(s+binaryLength (termCountFor q J k)))
    ipra_le 4*sl (zero_le s)+5*sl (zero_le (binaryLength (termCountFor q J k)))
  have ten : Γ ⊢[PRAAx] le (num 10) (unit m) := le_trans (le_of_eq_add (d := num 6) (by ipra_ring))
    (le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone
      (le_trans (le_of_eq_add (d := num 14) (by ipra_ring)) caps.andE₁)))
  have product := le_congr (.eqRefl _) (pw_add two m m).eqSymm (le_trans (mul_le_mul_right A ten) (mul_le_mul_left (unit m) caps.andE₂.andE₁))
  have hN : Γ ⊢[PRAAx] le (num 10*A) N := le_trans product (le_trans (unit_monotone (le_trans mk (le_trans ks (le_trans st (le_of_eq_add (d := t) (by ipra_ring))))))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq)))
  have atN : Γ ⊢[PRAAx] cutoff q two t ≐ N := .eqRefl _
  have capN := le_congr (.eqRefl _) atN.eqSymm hN
  have aN : Γ ⊢[PRAAx] le A (cutoff q two t) := le_trans (by ipra_le 9*sl (zero_le A)) capN
  have raw := PrincipalRegularizedCofinalTail.cofinal_at_later q t steps K p a b u v den A two A z C A
    hq hb ha hd hPhase aN capN hC hCoord hA (.eqRefl _)
    (le_trans (le_add_right _ _) hp) (le_trans (le_add_left _ _) hK)
  have read : Γ ⊢[PRAAx] rawCorrected (cutoff q two t) q K p a b u v den A z ≐ rawCorrected N q K p a b u v den A z := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [atN,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
      using [subst_rawCorrected]
  have predU : Γ ⊢[PRAAx] le (pred U) U := le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive steps)).eqSymm (le_succ_self _)
  have tailPay : Γ ⊢[PRAAx] le ((two*F*pred U)*unit k) ((two*F)*unit (t+steps)) := by
    have s1 := mul_le_mul_right (unit k) (mul_le_mul_left (two*F) predU)
    have s2 := mul_le_mul_left (two*F*U) (unit_monotone (le_trans ks st))
    exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] two*F*U*unit t ≐ two*F*(unit t*U)).eqTrans
      (congrMul (.eqRefl _) (pw_add two t steps).eqSymm)) (le_trans s1 s2)
  have first := distance_radius_mono _ _ _ _ (two*F) (unit k) (unit_positive _) (unit_positive _) tailPay
    (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) raw)
  have ret := PrincipalRawPrefixRetiming.corrected_later N q K₀ K P p a b u v den A z A hq
    (positive_product _ _ hq (unit_positive (two*t))) hb hd hzA (phase_before_weight q J k _ P b hb)
    (le_trans (le_add_right _ _) hK) (le_trans (le_add_left _ _) hp)
  have binary : Γ ⊢[PRAAx] le (N*unit k) (unit P) :=
    le_trans (mul_le_mul_left N (unit_monotone ks)) (le_congr (.eqRefl _)
      (((pw_add two s (binaryLength N)).eqTrans (mul_comm _ _)).eqSymm)
      (mul_le_mul_right (unit s) (binary_length_correct N).andE₁))
  have retPay : Γ ⊢[PRAAx] le (rowCost N A A (num 4)*unit k) (B*unit P) :=
    le_congr (by dsimp only [rowCost,B]; ipra_ring) (.eqRefl _) (mul_le_mul_left B binary)
  have second := distance_radius_mono _ _ _ _ B (unit k) (unit_positive _) (unit_positive _) retPay ret
  have scale := PrincipalTaylorActiveAgreement.sampling_denominator (Γ := Γ) q J L
  have d16 : Γ ⊢[PRAAx] le (unit k) (num 16*D) := le_congr scale.eqSymm (.eqRefl _)
    (by ipra_le 8*sl (zero_le D))
  have third := distance_radius_mono_den (unit_positive k) d16
    (PrincipalTaylorActiveAgreement.against_prescribed q J L a b u v den hq hL hb hd hz)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive k) first
    (distance_triangle_same _ _ _ B (num 7) _ (unit_positive k) second third)

/-- Every later aligned prefix and any pair of clocks above its two
computed floors can be compared directly with the original prescribed
principal Taylor value. The numerator is independent of the length. -/
theorem against_prescribed (q J L steps K p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one den) (ha : Γ ⊢[PRAAx] le b a)
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den) (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J L steps a b u v den) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J L p b) K) :
    let z := centeredQuery J a b u v den
    let k := prescribedStage q J L
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (length q J L steps) q K p a b u v den (anchor J) z)
      (principalValue q J k z) (cost q J) (unit k) :=
  against_prescribed_half q J L steps K p a b u v den hq hL hb hd
    (le_trans ha (le_of_eq_add (d := a) (by ipra_ring))) hPhase hCoord hz hp hK

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedCofinalComparison
