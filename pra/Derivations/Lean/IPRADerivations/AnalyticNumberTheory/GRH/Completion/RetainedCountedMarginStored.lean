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
    Γ ⊢[PRAAx] succ (reportSplitStage q J L) ≐ prescribedStage q J L := by
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J L) := le_trans Common.one_le_two (le_add_right two _)
  exact (Common.pos_of_one_le h).eqSymm

/-- The counted resolution forces the split stage past the threshold `550` of the retained
right-strip margin. -/
theorem stage_large (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hβ : Γ ⊢[PRAAx] le (num 36) (majorantBits q J)) :
    Γ ⊢[PRAAx] le (num 550) (reportSplitStage q J L) := by
  let β := majorantBits q J
  let δ := separationPrecision L
  let E := precisionExponentT q L (J+num 8)
  let k := prescribedStage q J L
  have hE : Γ ⊢[PRAAx] β*(num 13+num 11*succ δ) ≐ E := counted_exponent q J L hL
  have hkE : Γ ⊢[PRAAx] k ≐ E+num 4 := prescribed_stage_eq q J L
  have small : Γ ⊢[PRAAx] le (num 547) (num 36*(num 13+num 11*succ δ)) :=
    le_of_eq_add (d := num 317+num 396*δ) (by ipra_ring)
  have big : Γ ⊢[PRAAx] le (num 547) E :=
    le_congr (.eqRefl _) hE (le_trans small (mul_le_mul_right _ hβ))
  have h551 : Γ ⊢[PRAAx] le (num 551) k :=
    le_congr (by ipra_ring) hkE.eqSymm (add_le_add_right (num 4) big)
  have shifted : Γ ⊢[PRAAx] lt (num 550) (succ (reportSplitStage q J L)) :=
    le_congr (.eqRefl _) (stage_succ q J L).eqSymm h551
  exact Common.le_of_lt_succ shifted

/-- A margin `2^{-E}` is a margin `2/D` at the counted resolution `D = 2^{E+1}`. -/
private theorem pay_reference (v E : PTm n)
    (h : Γ ⊢[PRAAx] lower v one (unit E)) :
    Γ ⊢[PRAAx] lower v (one+one) (unit (succ E)) := by
  let B := unit E
  let D := unit (succ E)
  have bPos := unit_positive (Γ := Γ) E
  have dPos := unit_positive (Γ := Γ) (succ E)
  have d : Γ ⊢[PRAAx] D ≐ B*two := pw_succ two E
  have enough : Γ ⊢[PRAAx] le ((one+one)*B) (one*D) :=
    le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] (one+one)*B ≐ one*(B*two)).eqTrans (congrMul (.eqRefl one) d.eqSymm))
      (le_refl _)
  have cmp : Γ ⊢[PRAAx] rationalLE (squaredTolerance (one+one) D) (squaredTolerance one B) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ dPos dPos) (positive_product _ _ bPos bPos)
      (squared_tolerance_represents (one+one) D dPos) (squared_tolerance_represents one B bPos)
      (le_congr (by ipra_ring) (by ipra_ring) (AnalyticNumberTheory.PhiLower.le_mul_mono enough enough))
  exact RationalArgmin.transitive cmp h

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
  have left : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans hl (mul_le_mul_right i (le_of_eq_add (d := num 30) (by ipra_ring)))
  have right : Γ ⊢[PRAAx] le i (num 4*S) := le_trans hr (le_of_eq_add (d := two*S) (by ipra_ring))
  have hz := RetainedTaylorRightEdgeSplitMargin.vertex_radius q b J S H i j hq hb hS left right hj (le_refl H)
  have factor := selected_factorization q b J t c w hs
  have cut := original_polynomial_margin P (outside q b J t c) R (length (outwardRoots q b J t c)) (length R)
    w β δ (outside_length q b J t c) (vertex_query_bound S i hS hl hr) (selected_root_radii q b J t c)
    hguard hcount hrem factor
  have atE : Γ ⊢[PRAAx] lower (evaluate P w) one (unit E) :=
    lower_congr (.eqRefl _) (.eqRefl _) (congrAp2 powF (counted_exponent q J L hL1) (.eqRefl two)) cut
  have paid : Γ ⊢[PRAAx] lower (evaluate P w) (one+one) D := pay_reference (evaluate P w) E atE
  have gap := vertex_gap q b J t S H i j hq hb hs hS hz
  have scale : Γ ⊢[PRAAx] unit (succ t) ≐ num 8*D :=
    (congrAp2 powF hStage (.eqRefl two)).eqTrans (sampling_denominator q J L)
  have hU := unit_positive (Γ := Γ) (succ t)
  have dle : Γ ⊢[PRAAx] le D (unit (succ t)) :=
    le_congr (one_mul D) scale.eqSymm (mul_le_mul_right D (Common.one_le_succ (num 7)))
  have near : Γ ⊢[PRAAx] distanceBounded (evaluate P w) (entry (values q J (succ t) z) (succ b)) one D :=
    distance_radius_mono_den hD dle (distance_symmetric _ _ _ _ hU gap)
  have stored : Γ ⊢[PRAAx] lower (entry (values q J (succ t) z) (succ b)) one D :=
    lower_after_error _ _ one one D (le_refl one) hD paid near
  have restage : Γ ⊢[PRAAx] entry (values q J (succ t) z) (succ b) ≐ entry (values q J k z) (succ b) := by
    ipra_congr (entry (values (var 0) (var 1) (var 2) (var 3)) (succ (var 4)) : PTm 5)
      with [.eqRefl q, .eqRefl J, hStage, .eqRefl z, .eqRefl b]
      using [GeneratedVertexNormSamples.subst_values, subst_entry, PTm.subst_succ]
  exact lower_congr restage (.eqRefl _) (.eqRefl _) stored

/-- A lower bound `1/D` on the stored Gaussian value in slot `b + 1` is the comparison
`1/D² ≤` (stored squared norm in slot `b + 1`). -/
theorem floor_of_lower (q J k w D b : PTm n) (hb : Γ ⊢[PRAAx] lt b (count q))
    (h : Γ ⊢[PRAAx] lower (entry (values q J k w) (succ b)) one D) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D)) (entry (samples q J k w) (succ b)) := by
  have live : Γ ⊢[PRAAx] lt (succ b) (length (values q J k w)) :=
    lt_congr (.eqRefl _) (values_length q J k w).eqSymm (Common.succ_le_succ hb)
  have unitForm : Γ ⊢[PRAAx] squaredTolerance one D ≐ normalize (ZT.ofNat one) (D*D) := by
    unfold squaredTolerance
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [one_mul one,.eqRefl (D*D)]
      using [RationalIntegerNormalization.subst_normalize,ZT.subst,ZT.ofNat]
  exact RationalArgmin.rationalLE_congr unitForm (samples_qnormSq q J k w (succ b) live) h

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
      (entry (vertexSamples q J (samplingPrecisionT D) S H i j) (succ b))) := by
  intro H D t c w β R hguard hcount hrem
  exact floor_of_lower q J (prescribedStage q J L) (centeredVertex J S H i j) D b hb
    (stored_margin q J L S i j b hq hb hL hβ hS hl hr hj hguard hcount hrem)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginStored
