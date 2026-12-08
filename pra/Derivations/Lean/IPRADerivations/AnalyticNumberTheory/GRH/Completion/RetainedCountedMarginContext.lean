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

private theorem lift_J (q y : PTm n) :
    Syn.shift (liftGrid (reportJT q y)) = reportJT (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y)) := by
  simp only [liftGrid, Syn.shift, OneSidedReportScaleTerms.subst_reportJT]

private theorem lift_H (q y : PTm n) :
    Syn.shift (liftGrid (scaleH q y)) = scaleH (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y)) := by
  simp only [liftGrid, Syn.shift, subst_scaleH]

private theorem lift_D (q y N : PTm n) :
    Syn.shift (liftGrid (scaleD q y N)) =
      scaleD (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y)) (Syn.shift (liftGrid N)) := by
  simp only [liftGrid, Syn.shift, subst_scaleD]

private theorem lift_S (q y N : PTm n) :
    Syn.shift (liftGrid (scaleS q y N)) =
      scaleS (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y)) (Syn.shift (liftGrid N)) := by
  simp only [liftGrid, Syn.shift, subst_scaleS]

private theorem lift_F (q y N : PTm n) :
    Syn.shift (liftGrid (scaleF q y N)) =
      scaleF (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y)) (Syn.shift (liftGrid N)) := by
  simp only [liftGrid, Syn.shift, subst_scaleF]

private theorem lift_row (q y N : PTm n) :
    Syn.shift (liftGrid (succ (two*scaleH q y*scaleS q y N))) =
      succ (two*scaleH (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y))*
        scaleS (Syn.shift (liftGrid q)) (Syn.shift (liftGrid y)) (Syn.shift (liftGrid N))) := by
  simp only [liftGrid, Syn.shift, PTm.subst_succ, PTm.subst_mul, PTm.subst_zero, two, one,
    subst_scaleH, subst_scaleS]

private theorem lift_count (q : PTm n) :
    Syn.shift (count (liftGrid q)) = count (Syn.shift (liftGrid q)) := by
  simp only [Syn.shift, GeneratedExponentTables.subst_count]

private theorem shift_floorTerm (D : PTm n) : Syn.shift (floorTerm D) = floorTerm (Syn.shift D) := by
  simp only [Syn.shift, subst_floorTerm]

private theorem shift_sampleArray (q J D S H i j : PTm n) :
    Syn.shift (sampleArray q J D S H i j) =
      sampleArray (Syn.shift q) (Syn.shift J) (Syn.shift D) (Syn.shift S) (Syn.shift H)
        (Syn.shift i) (Syn.shift j) := by
  simp only [Syn.shift, subst_sampleArray]

private theorem shift_num_le {Γ : List (Fm PTm n)} (c : ℕ) (a : PTm n)
    (h : Γ ⊢[PRAAx] le (num c) a) : Γ.map Fm.shift ⊢[PRAAx] le (num c) (Syn.shift a) := by
  simpa only [Syn.shift, PTm.subst_num] using Order.shift_le h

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
  h.weaken (by
    intro ψ hψ
    repeat apply List.mem_cons_of_mem
    exact hψ)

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
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  have hq₃ : Δ ⊢[PRAAx] le one (lift q) :=
    from_base N y q (Order.shift_one_le (Order.shift_one_le (Order.shift_one_le hq)))
  have hy₃ : Δ ⊢[PRAAx] le (num 100) (lift y) :=
    from_base N y q (shift_num_le 100 _ (shift_num_le 100 _ (shift_num_le 100 _ hy)))
  have hN₃ : Δ ⊢[PRAAx] le (num 100) (lift N) :=
    from_base N y q (shift_num_le 100 _ (shift_num_le 100 _ (shift_num_le 100 _ hN)))
  have hL₃ : Δ ⊢[PRAAx] le (num 8) (reportLT (lift N)) := report_length_paid (lift N) hN₃
  have hS₃ : Δ ⊢[PRAAx] le one S :=
    denominator_positive (lift q) (reportLT (lift N)) (scaleH (lift q) (lift y))
      (scaleD (lift q) (lift y) (lift N)) hq₃ (le_trans (Common.one_le_succ (num 7)) hL₃) (unit_positive _)
  have slot : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (count (liftGrid q))) := Prf.hyp0
  have hb₃ : Δ ⊢[PRAAx] lt (var 0) (count (lift q)) := lift_count q ▸ slot
  have frontier₂ : Ω ⊢[PRAAx] lt i (firstCovered (liftGrid q) (liftGrid (reportJT q y)) (liftGrid (scaleS q y N))) :=
    Prf.hyp0.wk
  have first₂ : Ω ⊢[PRAAx] le (liftGrid (scaleF q y N)) i := Prf.hyp0.wk.wk
  have row₂ : Ω ⊢[PRAAx] lt j (liftGrid (succ (two*scaleH q y*scaleS q y N))) := Prf.hyp0.wk.wk.wk
  have iS₂ : Ω ⊢[PRAAx] le i (liftGrid (scaleS q y N)) :=
    le_trans (le_of_lt frontier₂) (Common.monus_le_self _ _)
  have first₃ : Δ ⊢[PRAAx] le (Syn.shift (liftGrid (scaleF q y N))) column := (Order.shift_le first₂).wk
  have iS₃ : Δ ⊢[PRAAx] le column (Syn.shift (liftGrid (scaleS q y N))) := (Order.shift_le iS₂).wk
  have row₃ : Δ ⊢[PRAAx] lt row (Syn.shift (liftGrid (succ (two*scaleH q y*scaleS q y N)))) :=
    (Order.shift_lt row₂).wk
  have first₃' : Δ ⊢[PRAAx] le (scaleF (lift q) (lift y) (lift N)) column := lift_F q y N ▸ first₃
  have iS₃' : Δ ⊢[PRAAx] le column (scaleS (lift q) (lift y) (lift N)) := lift_S q y N ▸ iS₃
  have row₃' : Δ ⊢[PRAAx] lt row (succ (two*scaleH (lift q) (lift y)*scaleS (lift q) (lift y) (lift N))) :=
    lift_row q y N ▸ row₃
  have hl₃ : Δ ⊢[PRAAx] le S (two*column) := denominator_le_of_active _ _ _ _ _ first₃'
  have hr₃ : Δ ⊢[PRAAx] le column (two*S) :=
    le_trans iS₃' (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right S Common.one_le_two))
  have hj₃ : Δ ⊢[PRAAx] le row (two*(S*scaleH (lift q) (lift y))) :=
    le_congr (.eqRefl _) (by ipra_ring) (Order.le_of_lt_succ row₃')
  exact ⟨hq₃, hy₃, hb₃, hL₃, hS₃, hl₃, hr₃, hj₃⟩

/-- The floor of the slot contract in the parameters of the slot context. -/
theorem slot_floor_eq (N y q : PTm n) :
    retainedSlotFloor N y q =
      rationalLE (floorTerm (scaleD (lift q) (lift y) (lift N)))
        (entry (sampleArray (lift q) (reportJT (lift q) (lift y)) (scaleD (lift q) (lift y) (lift N))
          (scaleS (lift q) (lift y) (lift N)) (scaleH (lift q) (lift y)) column row) (succ (var 0))) := by
  show rationalLE (Syn.shift (floorTerm (liftGrid (scaleD q y N))))
      (entry (Syn.shift (sampleArray (liftGrid q) (liftGrid (reportJT q y)) (liftGrid (scaleD q y N))
        (liftGrid (scaleS q y N)) (liftGrid (scaleH q y)) (var 1) (var 0))) (succ (var 0))) = _
  rw [shift_floorTerm, shift_sampleArray, lift_D, lift_S, lift_H, lift_J]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCountedMarginContext
