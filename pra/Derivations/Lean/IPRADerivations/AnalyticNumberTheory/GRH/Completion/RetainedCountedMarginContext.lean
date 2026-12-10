import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CompletionPointwise

/-!
# The context of a retained slot

`CompletionPointwise.RetainedSlotGoal Γ N y q` is a derivation in the context

  `var 0 < count q` :: (context of an unresolved vertex, shifted),

over `n + 3` variables: the column of the vertex is `Syn.shift (var 1)`, its row is
`Syn.shift (var 0)` and the retained ordinal is `var 0`. This module names that context
(`slotContext`), writes the report scales as functions of the parameters (`scaleH`, `scaleD`,
`scaleS`, `scaleF`, so that they commute with the three shifts), and proves two bookkeeping facts:

* `slot_facts`: in the slot context, `q ≥ 1`, `y ≥ 100`, the slot bound, `L ≥ 8`, `S ≥ 1`, and the
  position of the vertex: `S ≤ 2i` (active column), `i ≤ 2S` (the frontier bound gives `i ≤ S`) and
  `j ≤ 2SH` (row bound);
* `slot_floor_eq`: the floor formula of the contract is the comparison
  `1/D² ≤ entry (vertexSamples …) (b + 1)` written in the parameters of the slot context.

No analytic input is used and nothing is assumed beyond `q ≥ 1`, `N ≥ 100`, `y ≥ 100` in `Γ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginContext

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CompletionInput (divisor divisorContext)
open CompletionPointwise (RetainedSlotGoal RetainedVertexGoal retainedSlotFloor retainedVertexContext
  vertices_of_slots)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedGridResolutionTerm (majorantT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (vertexSamples)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT denominator_positive
  denominator_le_of_active)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open CompletionPointwise (PrincipalNodeGoal grh_of_pointwise_slot_reports)
open RetainedReportLeftFrontier (firstCovered)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ}

/-! ### The report scales as functions of the three parameters -/

/-- The report height `H = J + 8`. -/
def scaleH (q y : PTm n) : PTm n := reportJT q y+num 8

/-- The counted resolution `D`. -/
def scaleD (q y N : PTm n) : PTm n := resolutionT q (reportLT N) (scaleH q y)

/-- The grid denominator `S`. -/
def scaleS (q y N : PTm n) : PTm n := denominatorT q (reportLT N) (scaleH q y) (scaleD q y N)

/-- The first active column. -/
def scaleF (q y N : PTm n) : PTm n := firstT q (reportLT N) (scaleH q y) (scaleD q y N)

/-- The floor `1/D²`. -/
def floorTerm (D : PTm n) : PTm n := normalize (ZT.ofNat one) (D*D)

/-- The stored array of squared norms at a vertex. -/
def sampleArray (q J D S H i j : PTm n) : PTm n := vertexSamples q J (samplingPrecisionT D) S H i j

ipra_subst scaleH [OneSidedReportScaleTerms.subst_reportJT]
ipra_subst scaleD [PrincipalTaylorPrescribedAcceptance.subst_resolutionT,
  OneSidedReportScaleTerms.subst_reportLT, subst_scaleH]
ipra_subst scaleS [PrincipalRightGridFormula.subst_denominatorT,
  OneSidedReportScaleTerms.subst_reportLT, subst_scaleH, subst_scaleD]
ipra_subst scaleF [PrincipalRightGridFormula.subst_firstT,
  OneSidedReportScaleTerms.subst_reportLT, subst_scaleH, subst_scaleD]
ipra_subst floorTerm [RationalIntegerNormalization.subst_normalize, ZT.subst, ZT.ofNat]
ipra_subst sampleArray [vertexSamples, GeneratedVertexNormSamples.subst_samples,
  ChangedLevelGridMesh.subst_centeredVertex, ChangedLevelInflatedGridMargin.subst_samplingPrecisionT]

/-! ### The slot context and its facts -/

/-- The context of `RetainedSlotGoal`: the slot bound `var 0 < count q` over the shifted context of
an unresolved vertex. The column is `Syn.shift (var 1)`, the row `Syn.shift (var 0)` and the
retained ordinal `var 0`. -/
def slotContext (Γ : List (Fm PTm n)) (N y q : PTm n) : List (Fm PTm (n+3)) :=
  lt (var 0) (Syn.shift (count (liftGrid q))) :: (retainedVertexContext Γ N y q).map Fm.shift

/-- The column of the vertex in the slot context. -/
abbrev column : PTm (n+3) := Syn.shift (var 1 : PTm (n+2))

/-- The row of the vertex in the slot context. -/
abbrev row : PTm (n+3) := Syn.shift (var 0 : PTm (n+2))

/-- A parameter of the report in the slot context. -/
abbrev lift (a : PTm n) : PTm (n+3) := Syn.shift (liftGrid a)

private theorem from_base {Γ : List (Fm PTm n)} (N y q : PTm n) {φ : Fm PTm (n+3)}
    (h : ((Γ.map Fm.shift).map Fm.shift).map Fm.shift ⊢[PRAAx] φ) :
    slotContext Γ N y q ⊢[PRAAx] φ :=
  h.weaken (by intro ψ hψ; (repeat apply List.mem_cons_of_mem); exact hψ)

/-- The order facts available at every retained slot: positivity of the parameters, the slot
bound, and the position of the vertex (`S ≤ 2i`, `i ≤ 2S`, `j ≤ 2SH`). -/
theorem slot_facts {Γ : List (Fm PTm n)} (N y q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    let Δ := slotContext Γ N y q
    let S := scaleS (lift q) (lift y) (lift N)
    (Δ ⊢[PRAAx] le one (lift q)) ∧ (Δ ⊢[PRAAx] le (num 100) (lift y)) ∧
    (Δ ⊢[PRAAx] lt (var 0) (count (lift q))) ∧ (Δ ⊢[PRAAx] le (num 8) (reportLT (lift N))) ∧
    (Δ ⊢[PRAAx] le one S) ∧ (Δ ⊢[PRAAx] le S (two*column)) ∧ (Δ ⊢[PRAAx] le column (two*S)) ∧
    (Δ ⊢[PRAAx] le row (two*(S*scaleH (lift q) (lift y)))) := by
  intro Δ S
  let Ω := retainedVertexContext Γ N y q
  let shift3 {c a} (h : Γ ⊢[PRAAx] le (num c) a) : Δ ⊢[PRAAx] le (num c) (lift a) :=
    from_base N y q (by simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using h.shift.shift.shift)
  have hq₃ : Δ ⊢[PRAAx] le one (lift q) :=
    from_base N y q (Order.shift_one_le (Order.shift_one_le (Order.shift_one_le hq)))
  have hL₃ : Δ ⊢[PRAAx] le (num 8) (reportLT (lift N)) := report_length_paid (lift N) (shift3 hN)
  have hS₃ : Δ ⊢[PRAAx] le one S :=
    denominator_positive (lift q) (reportLT (lift N)) (scaleH (lift q) (lift y))
      (scaleD (lift q) (lift y) (lift N)) hq₃ (le_trans (Common.one_le_succ (num 7)) hL₃) (unit_positive _)
  have hb₃ : Δ ⊢[PRAAx] lt (var 0) (count (lift q)) := by
    dsimp only [lift, Syn.shift]; rw [← GeneratedExponentTables.subst_count]; exact Prf.hyp0
  have first₃' : Δ ⊢[PRAAx] le (scaleF (lift q) (lift y) (lift N)) column := by
    dsimp only [lift, liftGrid, Syn.shift]; rw [← subst_scaleF, ← subst_scaleF, ← subst_scaleF]
    exact (Order.shift_le (Prf.hyp0.wk.wk : Ω ⊢[PRAAx] _)).wk
  have iS₃' : Δ ⊢[PRAAx] le column S := by
    dsimp only [S, lift, liftGrid, Syn.shift]; rw [← subst_scaleS, ← subst_scaleS, ← subst_scaleS]
    exact (Order.shift_le (le_trans (le_of_lt (Prf.hyp0.wk : Ω ⊢[PRAAx] _)) (Common.monus_le_self _ _))).wk
  have row₃' : Δ ⊢[PRAAx] lt row (succ (two*scaleH (lift q) (lift y)*S)) := by
    rw [show succ (two*scaleH (lift q) (lift y)*S) =
        Syn.shift (liftGrid (succ (two*scaleH q y*scaleS q y N))) by
      simp only [S, lift, liftGrid, Syn.shift, PTm.subst_succ, PTm.subst_mul, PTm.subst_zero, two, one,
        subst_scaleH, subst_scaleS]]
    exact (Order.shift_lt (Prf.hyp0.wk.wk.wk : Ω ⊢[PRAAx] _)).wk
  exact ⟨hq₃, shift3 hy, hb₃, hL₃, hS₃, denominator_le_of_active _ _ _ _ _ first₃',
    by ipra_le sl iS₃' + 𝔞 S, le_congr (.eqRefl _) (by ipra_ring) (Order.le_of_lt_succ row₃')⟩

/-- The floor of the slot contract in the parameters of the slot context. -/
theorem slot_floor_eq (N y q : PTm n) :
    retainedSlotFloor N y q =
      rationalLE (floorTerm (scaleD (lift q) (lift y) (lift N)))
        (entry (sampleArray (lift q) (reportJT (lift q) (lift y)) (scaleD (lift q) (lift y) (lift N))
          (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) column row) (succ (var 0))) := by
  show rationalLE (Syn.shift (floorTerm (liftGrid (scaleD q y N))))
      (entry (Syn.shift (sampleArray (liftGrid q) (liftGrid (reportJT q y)) (liftGrid (scaleD q y N))
        (liftGrid (scaleS q y N)) (liftGrid (scaleH q y)) (var 1) (var 0))) (succ (var 0))) = _
  simp only [lift, liftGrid, Syn.shift, subst_floorTerm, subst_sampleArray, subst_scaleD,
    subst_scaleS, subst_scaleH, OneSidedReportScaleTerms.subst_reportJT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginContext
