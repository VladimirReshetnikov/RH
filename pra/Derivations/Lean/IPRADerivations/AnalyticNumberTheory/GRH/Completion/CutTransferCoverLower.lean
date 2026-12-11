import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCoverRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCoverGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCounted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut

/-!
# The lower bound of the high-stage table away from its roots, at a crossed root

`CutTransferCut.LowerAwayFromRoots Γ n₀ y q k' a G m D` is one of the four named hypotheses of the
cut transfer: in the context of a crossed root `r` of the pinned stage right of the cut, if every
root of the split of the stage `k'` is at distance at least `a/G` from `r`, then the table of the
stage `k'` has `|P'(r)| ≥ m/D`. This module derives it for a stage of the form
`k' = reportSplitStage q J L`, `J = reportJT q y`, `L` an arbitrary length term, from the counted
margin `CutTransferCounted.counted_table_lower`, the covering `CutTransferCoverRow.root_cover` and
the chart guard `CutTransferCoverGuard.principal_chart_guard`.

Notation: `T = reportLT n₀` the length of the pinned stage (the cut is `Re s > 1/2 + 1/(16T)`),
`H = J + 8`, `V = denominatorT q L H (resolutionT q L H)` the mesh of the length term `L`,
`t = reportSplitStage q J L`, `β = majorantBits q J`, `g` a separation exponent,
`E = β·(13 + 11·(g+1))`.

## Results

* `covered_table_lower`: in an arbitrary context, for a canonical point `r` strictly inside a
  rectangle `X/S < Re s < 2`, `|Im s| < U/S ≤ J + 1` with `Re s > 1/2 + 1/(16T)` (`T` an arbitrary
  term, `1 ≤ T`):

      `factorsApart (PrincipalTaylorSplit.roots q J t) r a G ⟶
        lower (evaluate (PrincipalTaylorSplit.source q J (t+1)) r) x (2^E·2^(2(t+1)))`

  under `8·T ≤ V·V`, `15·G ≤ 8·a·2^g` and `x + 2^E ≤ 2^(2(t+1))`.
* `lower_away_from_roots_of_mesh`:
  `LowerAwayFromRoots Γ n₀ y q t a G x (2^E·2^(2(t+1)))` under the same three inequalities with
  `T = reportLT n₀`, for `100 ≤ n₀`, `1 ≤ q`, `100 ≤ y`, `8 ≤ L`, `1 ≤ G`.
* `mesh_of_length`: `8·T ≤ V·V` from `T ≤ L` (and `1 ≤ q`, `8 ≤ L`).
* `lower_away_from_roots`: the same with `reportLT n₀ ≤ L` in place of the mesh inequality.
* `counted_cut_transfer`: `RootExclusion Γ n₀ y q` from `HighStageCut`, `TablesClose` and `SizeRoom`
  at these `m`, `D` (`CutTransferCut.cut_transfer` with the fourth hypothesis discharged).

So `m/D = x/(2^E·2^(2(t+1)))`; with `x = 2^(2(t+1)) − 2^E` this is `1/2^E − 1/2^(2(t+1))`.

Hypotheses that remain, all explicit, all in `Γ`:

* `15·G ≤ 8·a·2^g`: the chart separation `1/2^g` is at most `(8/15)·(a/G)`;
* `x + 2^E ≤ 2^(2(t+1))`: a LOWER bound on the stage `t` of the length term `L` in terms of `g`
  (through `E`) and `x`;
* `reportLT n₀ ≤ L` (or `8·reportLT n₀ ≤ V·V`): the length term of the high stage is at least the
  length of the pinned stage; a LOWER bound on `L`;
* `100 ≤ n₀`, `1 ≤ q`, `100 ≤ y`, `8 ≤ L`, `1 ≤ G`.

No hypothesis bounds `L` or `t` from above, and none relates `t` to the pinned stage other than
through `reportLT n₀ ≤ L`.

Not proved here: the three other hypotheses of the cut transfer (`HighStageCut`, `TablesClose`,
`SizeRoom`), and the choice of `a`, `G`, `g`, `x`, `L` that makes the four compatible.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCoverLower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalTranslation (evaluate_congr)
open CountedDiskPrincipalNormalizedRoots (normalized)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedGridResolutionTerm (resolutionT)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open PrincipalRightGridFormula (denominatorT denominator_positive subst_denominatorT)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT subst_majorantBits)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRightCrossingSeparation (rightVertexRow)
open TubeMarksNodes (factorsApart)
open CutTransferCounted (counted_table_lower_at_reserve)
open CountedDiskPrincipalRemainderUpperTransfer (reserve_at_report)
open CutTransferCoverGuard (principal_chart_guard)
open CutTransferCoverRow (coverRow root_cover)
open CutTransferCut (LowerAwayFromRoots HighStageCut TablesClose SizeRoom cut_transfer context_guards
  crossed_root_position subst_reportSplitStage)
open RHRootGuardExclusion (rectS rectX rectU rootContext root_interior RootExclusion)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### One point, one context -/

/-- The chart may come from a different modulus. The row construction
covers the whole height through J + 8. -/
theorem covered_table_lower_at_reserve (q J L T S X U r a G g x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hβ : Γ ⊢[PRAAx] le (num 89) (majorantBits q J)) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*(J+num 8))) (hG : Γ ⊢[PRAAx] le one G)
    (hr : Γ ⊢[PRAAx] canonical r) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen r) ((num 16*T)*rootAbscissa J r)) :
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le (num 8*T) (V*V)) →
    (Γ ⊢[PRAAx] le (num 15*G) (num 8*a*unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    (Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J t) r a G ⟶
      lower (evaluate (PrincipalTaylorSplit.source q J (succ t)) r) x
        (unit E*unit (two*succ t))) := by
  intro H V t E mesh hsep hx
  let j := coverRow V (rawDen r) (rightVertexRow H r)
  let c := vertexCenter J V H j
  let w := normalized r c
  have hV : Γ ⊢[PRAAx] le one V := denominator_positive q L H (resolutionT q L H) hq
    (by ipra_le!) (by ipra_pos using [resolutionT])
  have cov := root_cover J V H T S X U r hV hT hS hU hr hi cut mesh
  refine .impI ?_
  exact lower_congr (evaluate_congr (.eqRefl _) cov.andE₁.wk) (.eqRefl _) (.eqRefl _)
    (counted_table_lower_at_reserve q J L j w g x hq.wk hβ.wk hL.wk cov.andE₂.andE₁.wk
      cov.andE₂.andE₂.andE₁.wk cov.andE₂.andE₂.andE₂.wk
      (principal_chart_guard q J t c r a G g (report_split_success q J L hq hL).wk hG.wk
        hsep.wk Prf.hyp0) hx.wk)

/-- **The lower bound of the table at a point right of the cut, away from the roots of the split.**
`J = reportJT q y`; the stage is that of the length term `L`; `T` is the length of the cut. -/
theorem covered_table_lower (q y J L T S X U r a G g x : PTm n) (hJ : J = reportJT q y)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hT : Γ ⊢[PRAAx] le one T) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hG : Γ ⊢[PRAAx] le one G)
    (hr : Γ ⊢[PRAAx] canonical r) (hi : Γ ⊢[PRAAx] strictInterior J S X U r)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*rawDen r) ((num 16*T)*rootAbscissa J r)) :
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le (num 8*T) (V*V)) →
    (Γ ⊢[PRAAx] le (num 15*G) (num 8*a*unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    (Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J t) r a G ⟶
      lower (evaluate (PrincipalTaylorSplit.source q J (succ t)) r) x
        (unit E*unit (two*succ t))) := by
  subst hJ
  exact covered_table_lower_at_reserve q _ L T S X U r a G g x hq (reserve_at_report q y hq hy)
    hL hT hS (le_trans hU (mul_le_mul_left S (by ipra_le!))) hG hr hi cut

/-! ### The named hypothesis of the cut transfer -/

/-- A derivation of `Γ`, in the context of a crossed root. -/
private theorem lift {φ : Fm PTm n} (n₀ y q : PTm n) (h : Γ ⊢[PRAAx] φ) :
    rootContext Γ n₀ y q ⊢[PRAAx] φ.shift := h.shift.wk.wk.wk

/-- **`LowerAwayFromRoots` at the stage of a length term**, from the mesh inequality
`8·reportLT n₀ ≤ V·V`: `m/D = x/(2^E·2^(2(t+1)))`. -/
theorem lower_away_from_roots_of_mesh (n₀ y q L a G g x : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) :
    let J := reportJT q y
    let H := J+num 8
    let V := denominatorT q L H (resolutionT q L H)
    let t := reportSplitStage q J L
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le (num 8*reportLT n₀) (V*V)) →
    (Γ ⊢[PRAAx] le (num 15*G) (num 8*a*unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    LowerAwayFromRoots Γ n₀ y q t a G x (unit E*unit (two*succ t)) := by
  intro J H V t E mesh hsep hx
  let s (u : PTm n) : PTm (n+1) := Syn.shift u
  have hJ : s J = reportJT (s q) (s y) := by simp only [s, J, Syn.shift, subst_reportJT]
  have guards := context_guards n₀ y q hn₀ hq
  have pos := crossed_root_position n₀ y q hn₀ hq
  have key := covered_table_lower (Γ := rootContext Γ n₀ y q) (s q) (s y) (s J) (s L)
    (s (reportLT n₀)) (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q))
    (entry (s (RHRootGuardExclusion.roots n₀ y q)) (var 0)) (s a) (s G) (s g) (s x) hJ
    guards.andE₁
    (by simpa only [s, Fm.shift, Syn.shift, subst_le, PTm.subst_num] using lift n₀ y q hy)
    (by simpa only [s, Fm.shift, Syn.shift, subst_le, PTm.subst_num] using lift n₀ y q hL)
    (le_trans (Common.one_le_succ (num 7)) guards.andE₂.andE₁)
    guards.andE₂.andE₂.andE₁ guards.andE₂.andE₂.andE₂.andE₂
    (Order.shift_one_le hG).wk.wk.wk pos.andE₁ (root_interior n₀ y q hn₀ hq) Prf.hyp0
    (by simpa only [s, J, H, V, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add,
      PTm.subst_num, subst_denominatorT, subst_resolutionT, subst_reportLT, subst_reportJT] using
      lift n₀ y q mesh)
    (by simpa only [s, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num, subst_unit] using
      lift n₀ y q hsep)
    (by simpa only [s, J, t, E, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_add,
      PTm.subst_num, PTm.subst_succ, PTm.subst_zero, subst_unit, subst_majorantBits,
      subst_reportSplitStage, subst_reportJT, two, one] using lift n₀ y q hx)
  simpa only [LowerAwayFromRoots, s, J, t, E, Syn.shift, PTm.subst_mul, PTm.subst_add,
    PTm.subst_num, PTm.subst_succ, PTm.subst_zero, subst_unit, subst_majorantBits,
    subst_reportSplitStage, subst_reportJT, two, one] using key

/-- **The mesh of a length term that is at least the length of the cut.** `V ≥ 16·L`, so
`8·T ≤ V·V` for `T ≤ L` and `8 ≤ L`. -/
theorem mesh_of_length (q L H T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hTL : Γ ⊢[PRAAx] le T L) :
    let V := denominatorT q L H (resolutionT q L H)
    Γ ⊢[PRAAx] le (num 8*T) (V*V) := by
  intro V
  have hM : Γ ⊢[PRAAx] le one (num 8*resolutionT q L H*(num 262144*q*pw (H+num 14) two)) := by
    ipra_pos using [resolutionT]
  have h16 : Γ ⊢[PRAAx] le (num 16*L) V :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (num 16*L) hM)
  ipra_le sl h16^2+32*𝔞 L*sl h16+8*sl hTL+8*𝔞 L*(32*sl hL+255)

/-- **`LowerAwayFromRoots` at the stage of a length term `L ≥ reportLT n₀`.** -/
theorem lower_away_from_roots (n₀ y q L a G g x : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hTL : Γ ⊢[PRAAx] le (reportLT n₀) L) :
    let J := reportJT q y
    let t := reportSplitStage q J L
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le (num 15*G) (num 8*a*unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    LowerAwayFromRoots Γ n₀ y q t a G x (unit E*unit (two*succ t)) := by
  intro J t E hsep hx
  exact lower_away_from_roots_of_mesh n₀ y q L a G g x hn₀ hq hy hL hG
    (mesh_of_length q L (J+num 8) (reportLT n₀) hq hL hTL) hsep hx

/-- **The root exclusion of the pinned stage with the counted lower bound.** `cut_transfer` with
`LowerAwayFromRoots` discharged: the remaining named hypotheses are `HighStageCut`, `TablesClose`
and `SizeRoom` at `m/D = x/(2^E·2^(2(t+1)))`. -/
theorem counted_cut_transfer (n₀ y q L a G g x e F : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hG : Γ ⊢[PRAAx] le one G) (hF : Γ ⊢[PRAAx] le one F)
    (hTL : Γ ⊢[PRAAx] le (reportLT n₀) L) :
    let J := reportJT q y
    let t := reportSplitStage q J L
    let E := majorantBits q J*(num 13+num 11*succ g)
    (Γ ⊢[PRAAx] le (num 15*G) (num 8*a*unit g)) →
    (Γ ⊢[PRAAx] le (x+unit E) (unit (two*succ t))) →
    HighStageCut Γ n₀ y q t a G →
    TablesClose Γ n₀ y q t e F →
    SizeRoom Γ n₀ y q e F x (unit E*unit (two*succ t)) →
    RootExclusion Γ n₀ y q := by
  intro J t E hsep hx excl close size
  exact cut_transfer n₀ y q t a G e F x (unit E*unit (two*succ t)) hn₀ hq hG hF
    (by ipra_pos) excl close
    (lower_away_from_roots n₀ y q L a G g x hn₀ hq hy hL hG hTL hsep hx) size

#print axioms covered_table_lower_at_reserve
#print axioms covered_table_lower
#print axioms lower_away_from_roots_of_mesh
#print axioms mesh_of_length
#print axioms lower_away_from_roots
#print axioms counted_cut_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCoverLower
