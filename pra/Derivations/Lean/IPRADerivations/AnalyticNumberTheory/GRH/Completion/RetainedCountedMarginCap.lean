import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginStored
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalActualRemainder

/-!
# Root count and remainder margin of a retained character from one circle cap

`RetainedCountedMarginStored.stored_margin` consumes three facts about the counted reference of a
retained packet at a vertex: (a) the root guard, (b) the count `#R ≤ 11β` of selected roots and
(c) the remainder margin `|G(w)| ≥ 2^{-13β}`. This module derives (b) and (c) from a single bound:

  `unitCircleCap G M`:  `|G(u)| ≤ M` for every canonical Gaussian rational `u` with `|u| = 1`,

where `G` is the Blaschke remainder of the reference and `M = majorantT q (J+8) = 256 (q+1) (J+16)²`
is the majorant whose bit length is `β` (`2M ≤ 2^β`). On the unit circle the Blaschke factors have
modulus one, so `|G(u)|` is the modulus of the reference polynomial at `u`: the cap says that the
returned split of the `b`-th retained Taylor table is bounded by `M` on the circle of radius `15/8`
about the point of real part two on the ordinate of the vertex.

* `counted_of_cap`: the cap gives (b) and (c). The count is the existing centre comparison
  `CountedDiskBlaschkeCount.count_of_center_with_reserve` with the centre margin
  `RetainedCountedMarginReference.reference_center_lower` and the centre value of the cap
  (`CountedDiskUnitCenteredMean.center_upper`). The remainder margin is the existing
  `CountedDiskPrincipalRemainderUpperTransfer.report_remainder_lower`, which is stated for an
  arbitrary normalized remainder, with `RetainedCountedMarginFactors.normalized_remainder`.
* `slot_margin_of_cap`: root guard and cap give the slot floor `1/D² ≤ |V|²`.

Here `J = reportJT q y` with `y ≥ 100`, as in the report; this is what makes `β ≥ 36` and the
exponent bookkeeping of `report_remainder_lower` available.

Not proved here: the root guard and the circle cap are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (count_of_center_with_reserve remainder_center_lower)
open CountedDiskBlaschkeRemainderPolynomial (remainder_factorization)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskMercatorPhysicalQuery (queryInput query_input_bound query_readback)
open CountedDiskNormalizedRootPartition (outward_radii)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalRemainderUpperTransfer (report_remainder_lower)
open CountedDiskPrincipalRootCount (report_majorant_bits)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_bound)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedDiskUnitCenteredMean (center_upper)
open CountedGridResolutionTerm (majorantT resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate qzero canonical positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRootSchedule (binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (vertexSamples)
open OneSidedReportScaleTerms (reportJT)
open PrincipalRightGridFormula (samplingPrecisionT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open RetainedCountedMarginReference (reference packet chartLeading selectedRoots outwardRoots outside
  remainder selected_factorization selected_root_radii outside_length packet_canonical reference_center_lower)
open RetainedCountedMarginStored (stage_large slot_margin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lower_denominator_mono (z D E : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] le D E) (hz : Γ ⊢[PRAAx] lower z one D) :
    Γ ⊢[PRAAx] lower z one E := by
  have pos := le_trans hD hE
  have order : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance one E) (squaredTolerance one D) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product E E pos pos) (positive_product D D hD hD)
      (squared_tolerance_represents one E pos) (squared_tolerance_represents one D hD)
      (le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono hE hE))
  exact RationalArgmin.transitive order hz

/-- **Root count and remainder margin from the circle cap.** -/
theorem counted_of_cap (q y L S i j b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hb : Γ ⊢[PRAAx] lt b (count q)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(reportJT q y+num 8)))) :
    let J := reportJT q y
    let H := J+num 8
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let w := vertexQuery S i
    let β := majorantBits q J
    let R := selectedRoots q b J t c
    let G := remainder q b J t c
    (Γ ⊢[PRAAx] unitCircleCap G (majorantT q H)) →
    ((Γ ⊢[PRAAx] le (length R) (num 11*β)) ∧
      (Γ ⊢[PRAAx] lower (evaluate G w) one (unit (num 13*β)))) := by
  intro J H t c w β R G hcap
  let K := packet q b J t c
  let a := chartLeading q b J t
  let U := outwardRoots q b J t c
  let C := outside q b J t c
  let P := reference q b J t c
  let M := majorantT q H
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans (Common.one_le_succ (num 7)) hL
  have hβ : Γ ⊢[PRAAx] le (num 36) β := report_majorant_bits q y
  have hStage := stage_large q J L hL1 hβ
  have hs := RetainedHorizontalNonprincipalCenter.split_success q b J t hq hb hStage
  have hroots := selected_root_radii (Γ := Γ) q b J t c
  have hzero : Γ ⊢[PRAAx] bounded qzero one one :=
    GaussianMonicResidualRadius.zero_bounded _ _ (le_refl one)
  have read := remainder_factorization C R (length U) (length R) (evaluate P qzero) qzero
    (outside_length q b J t c) hzero hroots (selected_factorization q b J t c qzero hs)
  have center8 := reference_center_lower q b J t S H j hq hb hS hj (le_refl H) hStage hs
  have center : Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 16) :=
    lower_denominator_mono _ (num 8) (num 16) (Common.one_le_succ (num 7))
      (le_of_eq_add (d := num 8) (by ipra_ring)) center8
  have hlen : Γ ⊢[PRAAx] length G ≐ succ (length U+length R) :=
    RetainedCountedMarginFactors.remainder_length K a
  have atCenter := center_upper G _ M hlen hcap
  have budget : Γ ⊢[PRAAx] le (two*M) (unit β) := (binary_length_correct (two*M)).andE₁
  have rootCount := count_of_center_with_reserve R (length R) (evaluate P qzero) (evaluate G qzero) M β
    hroots read center atCenter budget hβ
  have centerG := remainder_center_lower R (length R) (evaluate P qzero) (evaluate G qzero) (num 16)
    hroots read center
  have hw : Γ ⊢[PRAAx] canonical w := GaussianRationalHorner.qmul_canonical _ _
  have bw := vertex_query_bound S i hS hl hr
  let v := queryInput w
  have out := report_remainder_lower q y G (length U+length R) R U v hq hy hlen hroots
    (outward_radii K) (query_input_bound w bw)
    (RetainedCountedMarginFactors.normalized_remainder K a (packet_canonical q b J t c)) centerG hcap
  have ev : Γ ⊢[PRAAx] evaluate G (CountedDiskMercatorFactor.chartPoint (CountedDiskPoissonKernelMean.query v)) ≐
      evaluate G w := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl _,query_readback w hw]
  exact ⟨rootCount, lower_congr ev (.eqRefl _) (.eqRefl _) out⟩

/-- **Retained slot margin from the root guard and the circle cap.** -/
theorem slot_margin_of_cap (q y L S i j b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hb : Γ ⊢[PRAAx] lt b (count q)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(reportJT q y+num 8)))) :
    let J := reportJT q y
    let H := J+num 8
    let D := resolutionT q L H
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let w := vertexQuery S i
    let R := selectedRoots q b J t c
    let G := remainder q b J t c
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] unitCircleCap G (majorantT q H)) →
    (Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D*D))
      (entry (vertexSamples q J (samplingPrecisionT D) S H i j) (succ b))) := by
  intro J H D t c w R G hguard hcap
  have both := counted_of_cap q y L S i j b hq hy hb hL hS hl hr hj hcap
  exact slot_margin q J L S i j b hq hb hL (report_majorant_bits q y) hS hl hr hj hguard both.1 both.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginCap
