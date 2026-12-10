import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginReference
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRootCount
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter

/-!
# The stored margin of a retained character from the counted disk

This is the retained counterpart of `CountedDiskPrincipalReportMargin.stored_margin`.

Fix a modulus `q ≥ 1`, a retained ordinal `b < count q`, the report anchor `J`, the report length
`L ≥ 8`, a grid denominator `S ≥ 1` and a vertex `(i, j)` with `S ≤ 2i ≤ 4S` (real part in
`[1/2, 2]`) and `j ≤ 2 S (J+8)`. Write `β = majorantBits q J`, `γ = binaryLength (128 L)`,
`D = 2^{β(13+11γ)+1}` for the counted resolution, `k = prescribedStage q J L` for the stage at which
the report stores its values (`k = samplingPrecisionT D` by definition, and `2^k = 8D`), and
`t = k − 1` for the split stage. Let `P` be the counted reference of `RetainedCountedMarginReference`
on the chart centred at real part two on the ordinate of the vertex, `R` its selected roots (chart
radius at most `14/15`), `G` its Blaschke remainder and `w` the chart coordinate of the vertex.

`stored_margin` proves: if `β ≥ 36` and

* (a) every root in `R` is at distance at least `2^{-(γ-1)}` from `w` (`rootGuard`),
* (b) `R` has at most `11β` entries,
* (c) `|G(w)| ≥ 2^{-13β}`,

then the stored Taylor value `V` of the packet at the vertex satisfies `|V| ≥ 1/D`.
`slot_margin` restates the conclusion as the comparison `1/D² ≤ |V|²` on the stored squared norm in
slot `b + 1` of `vertexSamples`, the form consumed by `CompletionPointwise.RetainedSlotGoal`.

Everything else in the principal list of hypotheses is derived here from existing lemmas:
success of the splitter (`RetainedHorizontalNonprincipalCenter.split_success`, because
`t ≥ 550`), the factorization of `P` into selected roots times the outward polynomial, the radius
bound of the selected roots, the length of the outward polynomial, and the comparison between `P`
and the stored value (`RetainedTaylorSplitValueError.scheduled_error`, with error `1/(8D)`).

Not proved here: (a), (b) and (c) are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginStored

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskMarginArithmetic (original_polynomial_margin)
open CountedDiskPrincipalReportMargin (separationPrecision counted_exponent)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_bound)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (distanceBounded squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values samples vertexSamples values_length samples_qnormSq)
open NonprincipalExponentTaylorSplit (status)
open PrincipalRightGridFormula (samplingPrecisionT)
open PrincipalTaylorActiveAgreement (sampling_denominator)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage prescribed_stage_eq)
open QuadraticRightBoxGrid (centeredVertex)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open RetainedCountedMarginReference (reference selectedRoots outwardRoots outside remainder
  selected_factorization selected_root_radii outside_length vertex_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The split stage is the predecessor of the stored stage. -/
theorem stage_succ (q J L : PTm n) :
    Γ ⊢[PRAAx] succ (reportSplitStage q J L) ≐ prescribedStage q J L :=
  (Common.pos_of_one_le (le_trans Common.one_le_two (le_add_right two _))).eqSymm

/-- The counted resolution forces the split stage past the threshold `550` of the retained
right-strip margin. -/
theorem stage_large (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hβ : Γ ⊢[PRAAx] le (num 36) (majorantBits q J)) :
    Γ ⊢[PRAAx] le (num 550) (reportSplitStage q J L) := by
  have hE := natEq (counted_exponent (Γ := Γ) q J L hL)
  have hk := natEq (show Γ ⊢[PRAAx] prescribedStage q J L ≐ precisionExponentT q L (J+num 8)+num 4 from
    prescribed_stage_eq q J L)
  have hs := natEq (stage_succ (Γ := Γ) q J L)
  ipra_le (24 + 11 * 𝔞 (separationPrecision L)) * sl hβ + 317 + 396 * 𝔞 (separationPrecision L)
    with hs + hk - hE

/-- A margin `2^{-E}` is a margin `2/D` at the counted resolution `D = 2^{E+1}`. -/
private theorem pay_reference (v E : PTm n)
    (h : Γ ⊢[PRAAx] lower v one (unit E)) :
    Γ ⊢[PRAAx] lower v (one+one) (unit (succ E)) := by
  have bPos := unit_positive (Γ := Γ) E
  have dPos := unit_positive (Γ := Γ) (succ E)
  have hd := natEq (show Γ ⊢[PRAAx] unit (succ E) ≐ unit E*two from pw_succ two E)
  exact RationalArgmin.transitive
    (comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ dPos dPos) (positive_product _ _ bPos bPos)
      (squared_tolerance_represents (one+one) _ dPos) (squared_tolerance_represents one _ bPos)
      (by ipra_le 0 with (𝔞 (unit (succ E)) + 2 * 𝔞 (unit E)) * hd))
    h

/-- **Retained stored margin.** Root guard, root count and remainder margin of the counted
reference give the lower bound `1/D` on the stored Taylor value at an active left vertex. -/
theorem stored_margin (q J L S i j b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hβ : Γ ⊢[PRAAx] le (num 36) (majorantBits q J))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    let H := J+num 8
    let D := resolutionT q L H
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let w := vertexQuery S i
    let β := majorantBits q J
    let R := selectedRoots q b J t c
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] le (length R) (num 11*β)) →
    (Γ ⊢[PRAAx] lower (evaluate (remainder q b J t c) w) one (unit (num 13*β))) →
    (Γ ⊢[PRAAx] lower (entry (values q J (prescribedStage q J L) (centeredVertex J S H i j)) (succ b)) one D) := by
  intro H D t c w β R hguard hcount hrem
  let k := prescribedStage q J L
  let z := centeredVertex J S H i j
  let E := precisionExponentT q L H
  let δ := separationPrecision L
  let P := reference q b J t c
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans (Common.one_le_succ (num 7)) hL
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hStage : Γ ⊢[PRAAx] succ t ≐ k := stage_succ q J L
  have hs := RetainedHorizontalNonprincipalCenter.split_success q b J t hq hb (stage_large q J L hL1 hβ)
  have hz := RetainedTaylorRightEdgeSplitMargin.vertex_radius q b J S H i j hq hb hS
    (by ipra_le sl hl + 30 * 𝔞 i) (by ipra_le sl hr + 2 * 𝔞 S) hj (le_refl H)
  have dle : Γ ⊢[PRAAx] le D (unit (succ t)) := by
    have hsc := natEq (show Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D from
      (congrAp2 powF hStage (.eqRefl two)).eqTrans (sampling_denominator q J L))
    ipra_le 7 * 𝔞 D with hsc
  have restage : Γ ⊢[PRAAx] entry (values q J (succ t) z) (succ b) ≐ entry (values q J k z) (succ b) := by
    ipra_congr (entry (values (var 0) (var 1) (var 2) (var 3)) (succ (var 4)) : PTm 5)
      with [.eqRefl q, .eqRefl J, hStage, .eqRefl z, .eqRefl b]
      using [GeneratedVertexNormSamples.subst_values]
  exact lower_congr restage (.eqRefl _) (.eqRefl _)
    (lower_after_error _ _ one one D (le_refl one) hD
      (pay_reference (evaluate P w) E
        (lower_congr (.eqRefl _) (.eqRefl _) (congrAp2 powF (counted_exponent q J L hL1) (.eqRefl two))
          (original_polynomial_margin P (outside q b J t c) R (length (outwardRoots q b J t c))
            (length R) w β δ (outside_length q b J t c) (vertex_query_bound S i hS hl hr)
            (selected_root_radii q b J t c) hguard hcount hrem (selected_factorization q b J t c w hs))))
      (distance_radius_mono_den hD dle
        (distance_symmetric _ _ _ _ (unit_positive _) (vertex_gap q b J t S H i j hq hb hs hS hz))))

/-- A lower bound `1/D` on the stored Gaussian value in slot `b + 1` is the comparison
`1/D² ≤` (stored squared norm in slot `b + 1`). -/
theorem floor_of_lower (q J k w D b : PTm n) (hb : Γ ⊢[PRAAx] lt b (count q))
    (h : Γ ⊢[PRAAx] lower (entry (values q J k w) (succ b)) one D) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D)) (entry (samples q J k w) (succ b)) :=
  RationalArgmin.rationalLE_congr
    (by unfold squaredTolerance; ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
          [one_mul one,.eqRefl (D*D)] using [RationalIntegerNormalization.subst_normalize,ZT.subst,ZT.ofNat])
    (samples_qnormSq q J k w (succ b) (lt_congr (.eqRefl _) (values_length q J k w).eqSymm (Common.succ_le_succ hb))) h

/-- **Retained slot margin.** The conclusion of `stored_margin` on the stored squared norm, in
the form of the retained per-slot contract. -/
theorem slot_margin (q J L S i j b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hβ : Γ ⊢[PRAAx] le (num 36) (majorantBits q J))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    let H := J+num 8
    let D := resolutionT q L H
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let w := vertexQuery S i
    let β := majorantBits q J
    let R := selectedRoots q b J t c
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] le (length R) (num 11*β)) →
    (Γ ⊢[PRAAx] lower (evaluate (remainder q b J t c) w) one (unit (num 13*β))) →
    (Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D))
      (entry (vertexSamples q J (samplingPrecisionT D) S H i j) (succ b))) :=
  fun hguard hcount hrem =>
    floor_of_lower q J (prescribedStage q J L) (centeredVertex J S (J+num 8) i j)
      (resolutionT q L (J+num 8)) b hb (stored_margin q J L S i j b hq hb hL hβ hS hl hr hj hguard hcount hrem)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginStored
