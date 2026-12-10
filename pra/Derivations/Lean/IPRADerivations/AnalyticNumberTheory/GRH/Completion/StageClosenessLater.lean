import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorInnerRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplit

/-!
# The stored principal table of an arbitrary stage against the later corrected prefixes

Notation. `q J s k steps K p a b u v den` are arbitrary terms, `A = anchor J = 1024·(J+12)²`,
`T_k = PrincipalTaylorSplit.source q J k` is the stored Taylor table of the principal function of
the level `q` at the stage `k` (the term `scheduledTable q J k`), and

    `z = centeredQuery J a b u v den`     (the chart point of `σ + iτ`, `σ = a/b`, `τ = (u − v)/den`).

For a precision `s` put `t = shell q J s k = 5·(s + binaryLength (termCountFor q J k))` and

    `R(x, K, p) = rawCorrected (q·2^(2x)) q K p a b u v den A z`,

the corrected Dirichlet prefix of length `q·4^x` at the root clock `K` and the phase precision `p`
(`PrincipalTaylorSharedObservation.rawCorrected`). The prefix does not mention the stage `k`: the
stage enters only through the length exponent `x = t + steps` and the two clocks.

`PrincipalPrescribedCofinalComparison.against_prescribed_half` is this comparison at the single
stage `k = prescribedStage q J L` and the precision `workingPrecision q J k`. Here the stage and
the precision are arbitrary and the guards of the stage are a hypothesis.

## Results

* `cutoff_large`: `10·A ≤ q·4^t` for `q ≥ 1`.
* `stage_against_later` (**one stage against every later prefix**): if `q ≥ 1`, `b, den ≥ 1`,
  `σ ≥ 1/2` (`b ≤ 2a`), `|τ| ≤ A`, `|σ + iτ| ≤ A`, `|z| ≤ A − 1/4`, the window guards
  `WindowGuards Γ q J s k t 9` of the stage hold and `s ≤ 2k + 1`, then for every `steps`, every
  `p ≥ phaseFloor q J s k steps a b u v den` and every `K ≥ weightFloor q J s k p b`

      `|R(t + steps, K, p) − T_k(z)| ≤ stageCost q J / 2^s`,

  with `stageCost q J = 2·F + 4·(2A) + comparisonCost q A + 5`, `F` the cost of one band of the
  cofinal tail (`PrincipalRegularizedCofinalTail.cost q A (2A − 1) A 2`). The numerator depends on
  `q` and `J` only.

The four summands are, in this order: the later prefix against the prefix of length `q·4^t`
(`PrincipalRegularizedCofinalTail.cofinal_at_later`), the two clocks against the clocks of the
stage (`PrincipalRawPrefixRetiming.corrected_later`), the prefix against the exact pole table of
the stage (`PrincipalTaylorOuterAgreement.against_active_window`), and the pole table against the
stored table (`PrincipalTaylorInnerRetiming.scheduled_inner_error`, accuracy `5/2^(2k+1)`).

Not proved here: the window guards of the stage (hypothesis `g`; `StageCloseness.stage_guards`
derives them at the precision `s = k` for every stage), and the bounds on the point.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageClosenessLater

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open PrincipalRegularizedCofinalTail (cutoff commonPhaseClock subst_rawCorrected)
open PrincipalTaylorPrescribedBudget (activeShell offset suffixPrecision WindowGuards)
open PrincipalTaylorOuterAgreement (against_active_window comparisonCost)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorInnerRetiming (scheduled_inner_error)
open PrincipalTaylorSplit (source)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterRealWeightAgreement (comparisonBit rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open NonprincipalTaylorWideWeight (radiusNumeratorAt)
open RetainedTaylorWideCutoffTail (reducedAnchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The length exponent of the stage `k` at the precision `s`. -/
def shell (q J s k : PTm n) : PTm n := activeShell q J s k

/-- The length `q·4^(t + steps)` of the later prefix. -/
def length (q J s k steps : PTm n) : PTm n := cutoff q two (shell q J s k+steps)

/-- The least phase precision of the comparison of the stage `k` with the prefix `steps` later. -/
def phaseFloor (q J s k steps a b u v den : PTm n) : PTm n :=
  let t := shell q J s k
  commonPhaseClock q t steps a b u v den (anchor J) two+inputPrecision s (shortCutoff q t)

/-- The least root clock of the comparison of the stage `k` at the phase precision `p`. -/
def weightFloor (q J s k p b : PTm n) : PTm n :=
  let t := shell q J s k
  samplingClock q J k (binaryLength q+two*t) (inputPrecision s (shortCutoff q t)) b+rawClock p b

/-- The numerator of the accuracy of one stage; it depends on `q` and `J` only. -/
def stageCost (q J : PTm n) : PTm n :=
  let A := anchor J
  two*PrincipalRegularizedCofinalTail.cost q A (monus A one+A) A two+
    ((monus A one+A+one)*num 4+(comparisonCost q A+num 5))

private theorem phase_before_weight (q J k B p b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le p (samplingClock q J k B p b) := by
  let m := meshPrecisionAtRadius p B (anchor J)
  let o := observationClockAtRadius p B (anchor J) (termCountFor q J k)
  have po : Γ ⊢[PRAAx] le p o := le_trans (le_add_right _ _) (le_add_right m _)
  have ob : Γ ⊢[PRAAx] le o (o*b) := le_congr (Common.mul_one_right o) (.eqRefl _) (mul_le_mul_left o hb)
  exact le_trans po (le_trans ob (le_trans (le_succ_self _) (le_add_right (comparisonBit o b) _)))

/-- `termCountFor q J k = 128·(k + offset q J)·A`. -/
theorem term_count_shape (q J k : PTm n) :
    Γ ⊢[PRAAx] termCountFor q J k ≐ (num 128*(k+offset q J))*anchor J :=
  (congrMul (congrMul (pw_numeral 2 7) (.eqRefl (anchor J))) (.eqRefl (k+offset q J))).eqTrans
    (by ipra_ring)

/-- `1 ≤ k + offset q J`. -/
theorem stride_positive (q J k : PTm n) : Γ ⊢[PRAAx] le one (k+offset q J) :=
  le_trans (QuarticTaylorBudgets.strictBinaryLength_positive _) (le_add_left (offset q J) k)

/-- **The prefix of the stage is longer than ten anchors**: `10·A ≤ q·4^t`. -/
theorem cutoff_large (q J s k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 10*anchor J) (shortCutoff q (shell q J s k)) := by
  let A := anchor J
  let M := termCountFor q J k
  let t := shell q J s k
  have hk := stride_positive (Γ := Γ) q J k
  have big : Γ ⊢[PRAAx] le (num 10) (num 128*(k+offset q J)) := by ipra_le 128*sl hk+118
  have hM : Γ ⊢[PRAAx] le (num 10*A) M :=
    le_congr (.eqRefl _) (term_count_shape q J k).eqSymm (mul_le_mul_right A big)
  have bits : Γ ⊢[PRAAx] le (binaryLength M) (two*t) := by
    change Γ ⊢[PRAAx] le (binaryLength M) (two*(num 5*(s+binaryLength M)))
    ipra_le 10*sl (zero_le s)+9*sl (zero_le (binaryLength M))
  exact le_trans hM (le_trans (binary_length_correct M).andE₁ (le_trans (unit_monotone bits)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq))))

/-- **One stage against every later corrected prefix.** -/
theorem stage_against_later (q J s k steps K p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (ha : Γ ⊢[PRAAx] le b (two*a))
    (hPhase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient u v den) (anchor J) one)
    (hCoord : Γ ⊢[PRAAx] bounded (coordinate a b u v den) (anchor J) one)
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b u v den)
      (radiusNumeratorAt 3 (succ (succ (reducedAnchor J)))) (num 4))
    (g : WindowGuards Γ q J s k (shell q J s k) (num 9))
    (hs : Γ ⊢[PRAAx] le s (succ (two*k)))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J s k steps a b u v den) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J s k p b) K) :
    let z := centeredQuery J a b u v den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (length q J s k steps) q K p a b u v den (anchor J) z)
      (evaluate (source q J k) z) (stageCost q J) (unit s) := by
  intro z
  let A := anchor J
  let C := monus A one+A
  let t := shell q J s k
  let N := shortCutoff q t
  let P := inputPrecision s N
  let K₀ := samplingClock q J k (binaryLength q+two*t) P b
  let F := PrincipalRegularizedCofinalTail.cost q A C A two
  let U := unit steps
  let B := (monus A one+A+one)*num 4
  let Cc := comparisonCost q A
  have hA := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have hU := unit_positive (Γ := Γ) s
  have hzA := PrincipalTaylorCommonCutoff.report_integral_radius_at 3 J z hz
  have hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one :=
    bounded_sum_one (radius_bounded _ one (le_refl _)) hzA
  have st : Γ ⊢[PRAAx] le s t := by
    change Γ ⊢[PRAAx] le s (num 5*(s+binaryLength (termCountFor q J k)))
    ipra_le 4*sl (zero_le s)+5*sl (zero_le (binaryLength (termCountFor q J k)))
  have hN : Γ ⊢[PRAAx] le (num 10*A) N := cutoff_large q J s k hq
  have hN1 : Γ ⊢[PRAAx] le one N := positive_product _ _ hq (unit_positive (two*t))
  have atN : Γ ⊢[PRAAx] cutoff q two t ≐ N := .eqRefl _
  have capN := le_congr (.eqRefl _) atN.eqSymm hN
  have aN : Γ ⊢[PRAAx] le A (cutoff q two t) := le_trans (by ipra_le 9*sl (zero_le A)) capN
  have raw := PrincipalRegularizedCofinalTail.cofinal_at_later q t steps K p a b u v den A two A z C A
    hq hb ha hd hPhase aN capN hC hCoord hA (.eqRefl _)
    (le_trans (le_add_right _ _) hp) (le_trans (le_add_left _ _) hK)
  have read : Γ ⊢[PRAAx] rawCorrected (cutoff q two t) q K p a b u v den A z ≐
      rawCorrected N q K p a b u v den A z := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : PTm 11) with [atN,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
        .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
      using [subst_rawCorrected]
  have predU : Γ ⊢[PRAAx] le (pred U) U :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive steps)).eqSymm (le_succ_self _)
  have tailPay : Γ ⊢[PRAAx] le ((two*F*pred U)*unit s) ((two*F)*unit (t+steps)) := by
    have s1 := mul_le_mul_right (unit s) (mul_le_mul_left (two*F) predU)
    have s2 := mul_le_mul_left (two*F*U) (unit_monotone st)
    exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] two*F*U*unit t ≐ two*F*(unit t*U)).eqTrans
      (congrMul (.eqRefl _) (pw_add two t steps).eqSymm)) (le_trans s1 s2)
  have first := distance_radius_mono _ _ _ _ (two*F) (unit s) (unit_positive _) hU tailPay
    (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) raw)
  have ret := PrincipalRawPrefixRetiming.corrected_later N q K₀ K P p a b u v den A z A hq hN1 hb hd hzA
    (phase_before_weight q J k _ P b hb)
    (le_trans (le_add_right _ _) hK) (le_trans (le_add_left _ _) hp)
  have binary : Γ ⊢[PRAAx] le (N*unit s) (unit P) :=
    le_congr (.eqRefl _) (((pw_add two s (binaryLength N)).eqTrans (mul_comm _ _)).eqSymm)
      (mul_le_mul_right (unit s) (binary_length_correct N).andE₁)
  have retPay : Γ ⊢[PRAAx] le (rowCost N A A (num 4)*unit s) (B*unit P) :=
    le_congr (by dsimp only [rowCost,B]; ipra_ring) (.eqRefl _) (mul_le_mul_left B binary)
  have second := distance_radius_mono _ _ _ _ B (unit s) (unit_positive _) hU retPay ret
  have third := against_active_window q J s k N (binaryLength q+two*t) (suffixPrecision q J s k)
    a b u v den hq hb hd hz hN1 g.radiusCap g.shorter g.mesh g.adjacent g.suffix g.sumPaid
  have fourth := distance_radius_mono_den hU (unit_monotone hs) (scheduled_inner_error q J k z hq hzA)
  exact distance_triangle_same _ _ _ _ _ _ hU first
    (distance_triangle_same _ _ _ B (Cc+num 5) _ hU second
      (distance_triangle_same _ _ _ Cc (num 5) _ hU third fourth))

#print axioms cutoff_large
#print axioms stage_against_later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageClosenessLater
