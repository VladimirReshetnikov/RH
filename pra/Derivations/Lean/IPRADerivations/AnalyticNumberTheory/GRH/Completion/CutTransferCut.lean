import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferNear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion

/-!
# The crossed-root cut of the pinned stage from the roots of a free, higher stage

`RHRootGuardExclusion.RootExclusion Γ n₀ y q` (equivalently the crossed-root cut
`RHRootGuardCut.markedCut n₀ y q`) speaks about the roots of the principal split at the stage
`k = reportSplitStage q J T`, `J = reportJT q y`, `T = reportLT n₀`: the list
`roots n₀ y q = PrincipalTaylorSplit.roots q J k`. That stage is fixed by the consumers of the cut.
This module derives the exclusion from a statement about the roots `PrincipalTaylorSplit.roots q J k'`
of the split at an arbitrary stage `k'`.

Notation: `P = PrincipalTaylorSplit.source q J (k+1)`, `P' = PrincipalTaylorSplit.source q J (k'+1)`
the two tables, `R' = PrincipalTaylorSplit.roots q J k'`, `(S, X, U)` the marks of the report
rectangle (`rectS`, `rectX`, `rectU`, computed from the roots of the stage `k`), `a/G` a distance.

* `highCut J T S X U R' a G` is the formula: every entry `ρ` of `R'` with
  `X/S − a/G ≤ Re ρ ≤ 2 + a/G` and `|Im ρ| ≤ U/S + a/G` has
  `Re ρ ≤ 1/2 + 1/(16T) − a/G` (cleared, in the coordinates of `CutTransferNear`).

The argument, for a root `r` of the stage `k` with crossing bit one and `Re r > 1/2 + 1/(16T)`:
a root `ρ` of the stage `k'` within `a/G` of `r` lies in the enlarged rectangle and to the right
of the lowered cut, against `highCut`; so no root of the stage `k'` is within `a/G` of `r`. Then the
lower bound of `P'` at such a point, the residual `|P(r)| ≤ 1/2^(2(k+1))` and the closeness
`|P'(r) − P(r)| ≤ e/F` are contradictory under the size inequality.

## Results

* `apart_of_high_cut`: `TubeMarksNodes.factorsApart R' r a G` for a node `r` right of the cut inside
  the rectangle, from `highCut` (arbitrary terms).
* `principal_crossed_root_absurd`: the contradiction at one root, in one context, all terms
  arbitrary (`q`, `J`, the length term `L` of the pinned stage, the stage `k'`, the marks).
* `crossed_root_position`: in `rootContext Γ n₀ y q` the root is canonical and `|r| ≤ anchor J`.
* `cut_transfer`: `RootExclusion Γ n₀ y q` from the named hypotheses
  `HighStageCut`, `TablesClose`, `LowerAwayFromRoots` and `SizeRoom`.
* `marked_cut_transfer`: the same conclusion as `Γ ⊢ markedCut n₀ y q`.

Size inequality (`SizeRoom`): `(e·W + F)·D < m·W·F` with `W = 2^(2(k+1))`, i.e.
`e/F + 1/2^(2(k+1)) < m/D`.

Not proved here (the named hypotheses; all are explicit):

* `HighStageCut Γ n₀ y q k' a G`: `Γ ⊢ highCut …` for the roots of the stage `k'`. Its region
  reaches `a/G` beyond the report rectangle on every side, in particular beyond `Re = 2`, where
  `crossingBit` (which tests `Re ≤ 2`) says nothing.
* `TablesClose Γ n₀ y q k' e F`: `|P'(r) − P(r)| ≤ e/F` at a crossed root `r` of the stage `k`
  right of the cut (`CutTransferEndpoint.tables_close_of_disk` reduces it to closeness on the disk
  `|z| ≤ anchor J`).
* `LowerAwayFromRoots Γ n₀ y q k' a G m D`: `|P'(r)| ≥ m/D` at such a root if no root of the stage
  `k'` is within `a/G` of it.
* `SizeRoom`.

The stage `k'` is an arbitrary term: no hypothesis of this module bounds it or relates it to `k`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (qsub qnormSq squaredTolerance bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (canonical_coefficient_at)
open GaussianRationalL1 (rawDen raw_den_positive subst_rawDen)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalScheduledRootResidual (principal_roots_canonical)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedCrossedRootBin (realCut)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedInteriorKernelCoordinates (rootAbscissa centered_root_coordinates)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingBit)
open SideMarksLines (subst_realPositive subst_realNegative subst_imagPositive subst_imagNegative)
open TubeMarksNodes (factorsApart)
open CutTransferPoint (transfer_at_root principal_root_residual)
open CutTransferNear (near_root_region interior_coordinates interior_root_position)
open RHRootGuardCut (markedCut)
open RHRootGuardExclusion (roots rectS rectX rectU rootContext RootExclusion cut_of_exclusion
  root_interior rect_geometry)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cut of the higher stage, with a margin -/

/-- **The lowered cut on the enlarged rectangle.** Every entry `ρ` of `R'` with
`X/S − a/G ≤ Re ρ ≤ 2 + a/G` and `|Im ρ| ≤ U/S + a/G` has `Re ρ ≤ 1/2 + 1/(16T) − a/G`. -/
def highCut (J T S X U R' a G : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R')) ⟶
    le (Syn.shift G*(Syn.shift X*rawDen (entry (Syn.shift R') (var 0))+
        Syn.shift S*realNegative (entry (Syn.shift R') (var 0))))
      (Syn.shift S*(Syn.shift G*realPositive (Syn.shift J) (entry (Syn.shift R') (var 0))+
        Syn.shift a*rawDen (entry (Syn.shift R') (var 0)))) ⟶
    le (Syn.shift G*realPositive (Syn.shift J) (entry (Syn.shift R') (var 0)))
      (Syn.shift G*(two*rawDen (entry (Syn.shift R') (var 0))+
        realNegative (entry (Syn.shift R') (var 0)))+
        Syn.shift a*rawDen (entry (Syn.shift R') (var 0))) ⟶
    le (Syn.shift G*(Syn.shift S*imagPositive (entry (Syn.shift R') (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry (Syn.shift R') (var 0))+
        Syn.shift S*imagNegative (entry (Syn.shift R') (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry (Syn.shift R') (var 0)))) ⟶
    le (Syn.shift G*(Syn.shift S*imagNegative (entry (Syn.shift R') (var 0))))
      (Syn.shift G*(Syn.shift U*rawDen (entry (Syn.shift R') (var 0))+
        Syn.shift S*imagPositive (entry (Syn.shift R') (var 0)))+
        Syn.shift S*(Syn.shift a*rawDen (entry (Syn.shift R') (var 0)))) ⟶
    le ((num 16*Syn.shift T)*(Syn.shift G*realPositive (Syn.shift J) (entry (Syn.shift R') (var 0))+
        Syn.shift a*rawDen (entry (Syn.shift R') (var 0))))
      ((num 8*Syn.shift T+one)*(Syn.shift G*rawDen (entry (Syn.shift R') (var 0)))+
        (num 16*Syn.shift T)*(Syn.shift G*realNegative (entry (Syn.shift R') (var 0)))))

ipra_subst highCut [Syn.subst_shift, Syn.shift_subst, subst_entry, subst_length, subst_rawDen,
  subst_realPositive, subst_realNegative, subst_imagPositive, subst_imagNegative]

/-- **No root of the other list near a node right of the cut.** For a node `r = centered J x d p m`
with `X/S < x/d < 2`, `|p − m|/d < U/S` and `x/d > 1/2 + 1/(16T)`: every entry of `R'` is at
distance at least `a/G` from `r`, if `R'` satisfies `highCut`. -/
theorem apart_of_high_cut (J T S X U R' a G x d p m r : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hG : Γ ⊢[PRAAx] le one G)
    (node : Γ ⊢[PRAAx] centered J x d p m ≐ r)
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*d) ((num 16*T)*x))
    (left : Γ ⊢[PRAAx] lt (X*d) (S*x)) (right : Γ ⊢[PRAAx] lt x (two*d))
    (low : Γ ⊢[PRAAx] lt (S*m) (U*d+S*p)) (high : Γ ⊢[PRAAx] lt (S*p) (U*d+S*m))
    (excl : Γ ⊢[PRAAx] highCut J T S X U R' a G) :
    Γ ⊢[PRAAx] factorsApart R' r a G := by
  refine .allI (.impI ?_)
  let s (t : PTm n) : PTm (n+1) := Syn.shift t
  let ρ : PTm (n+1) := entry (s R') (var 0)
  let live : Fm PTm (n+1) := lt (var 0) (length (s R'))
  have hd' : Γ.map Fm.shift ⊢[PRAAx] le one (s d) := Order.shift_one_le hd
  have hG' : Γ.map Fm.shift ⊢[PRAAx] le one (s G) := Order.shift_one_le hG
  have node' : Γ.map Fm.shift ⊢[PRAAx] centered (s J) (s x) (s d) (s p) (s m) ≐ s r := by
    simpa only [s, Fm.shift, Syn.shift, Fm.subst_eq, subst_centered] using node.shift
  have cut' : Γ.map Fm.shift ⊢[PRAAx] lt ((num 8*s T+one)*s d) ((num 16*s T)*s x) := by
    simpa only [s, Fm.shift, Syn.shift, subst_lt, PTm.subst_mul, PTm.subst_add, PTm.subst_num,
      PTm.subst_succ, PTm.subst_zero, one] using cut.shift
  have left' : Γ.map Fm.shift ⊢[PRAAx] lt (s X*s d) (s S*s x) := by
    simpa only [s, Fm.shift, Syn.shift, subst_lt, PTm.subst_mul] using left.shift
  have right' : Γ.map Fm.shift ⊢[PRAAx] lt (s x) (two*s d) := by
    simpa only [s, Fm.shift, Syn.shift, subst_lt, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
      two, one] using right.shift
  have low' : Γ.map Fm.shift ⊢[PRAAx] lt (s S*s m) (s U*s d+s S*s p) := by
    simpa only [s, Fm.shift, Syn.shift, subst_lt, PTm.subst_mul, PTm.subst_add] using low.shift
  have high' : Γ.map Fm.shift ⊢[PRAAx] lt (s S*s p) (s U*s d+s S*s m) := by
    simpa only [s, Fm.shift, Syn.shift, subst_lt, PTm.subst_mul, PTm.subst_add] using high.shift
  refine (RationalArgmin.total (squaredTolerance (s a) (s G)) (qnormSq (qsub (s r) ρ))).orE
    Prf.hyp0 ?_
  have near : bounded (qsub (s r) ρ) (s a) (s G) :: live :: Γ.map Fm.shift ⊢[PRAAx]
      bounded (qsub (centered (s J) (s x) (s d) (s p) (s m)) ρ) (s a) (s G) :=
    distance_congr node'.eqSymm.wk.wk (.eqRefl ρ) (.eqRefl _) (.eqRefl _)
      (Prf.hyp0 (φ := distanceBounded (s r) ρ (s a) (s G)))
  have region := near_root_region (s J) (s T) (s S) (s X) (s U) (s x) (s d) (s p) (s m) ρ (s a)
    (s G) hd'.wk.wk hG'.wk.wk cut'.wk.wk left'.wk.wk right'.wk.wk low'.wk.wk high'.wk.wk near
  have body : bounded (qsub (s r) ρ) (s a) (s G) :: live :: Γ.map Fm.shift ⊢[PRAAx] _ :=
    excl.allOpen.wk.wk
  have alive : bounded (qsub (s r) ρ) (s a) (s G) :: live :: Γ.map Fm.shift ⊢[PRAAx] live :=
    Prf.hyp1
  exact le_lt_absurd _
    (((((body.impE alive).impE region.andE₁).impE region.andE₂.andE₁).impE
      region.andE₂.andE₂.andE₁).impE region.andE₂.andE₂.andE₂.andE₁)
    region.andE₂.andE₂.andE₂.andE₂

/-! ### One root, one context -/

/-- **A crossed root of the pinned stage right of the cut is contradictory.** `R` is the root list
of the principal split at the stage of the length term `L`; `k'` is an arbitrary stage. -/
theorem principal_crossed_root_absurd (q J L k' S X U R i a G e F m D : PTm n) (φ : Fm PTm n)
    (hR : R = principalRoots q J L)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hG : Γ ⊢[PRAAx] le one G) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry R i) ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U (entry R i))
    (bad : Γ ⊢[PRAAx] lt ((num 8*L+one)*rawDen (entry R i)) ((num 16*L)*rootAbscissa J (entry R i)))
    (close : Γ ⊢[PRAAx] distanceBounded
      (evaluate (PrincipalTaylorSplit.source q J (succ k')) (entry R i))
      (evaluate (PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L))) (entry R i)) e F)
    (low : Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J k') (entry R i) a G ⟶
      lower (evaluate (PrincipalTaylorSplit.source q J (succ k')) (entry R i)) m D)
    (excl : Γ ⊢[PRAAx] highCut J L S X U (PrincipalTaylorSplit.roots q J k') a G)
    (size : Γ ⊢[PRAAx] lt ((e*unit (two*succ (reportSplitStage q J L))+F)*D)
      (m*(unit (two*succ (reportSplitStage q J L))*F))) :
    Γ ⊢[PRAAx] φ := by
  subst hR
  let k := reportSplitStage q J L
  let r := entry (principalRoots q J L) i
  have hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one := report_split_success q J L hq hL
  have hc : Γ ⊢[PRAAx] canonical r :=
    canonical_coefficient_at _ i (principal_roots_canonical q J L hq hL) live
  have coords := interior_coordinates J S X U r hS hi
  have apart : Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J k') r a G :=
    apart_of_high_cut J L S X U _ a G (rootAbscissa J r) (rawDen r) (imagPositive r)
      (imagNegative r) r (raw_den_positive r) hG (centered_root_coordinates J S X U r hS hi hc)
      bad coords.andE₁ coords.andE₂.andE₁ coords.andE₂.andE₂.andE₁ coords.andE₂.andE₂.andE₂ excl
  have resid : Γ ⊢[PRAAx] bounded (evaluate (PrincipalTaylorSplit.source q J (succ k)) r) one
      (unit (two*succ k)) :=
    principal_root_residual q J k i hs live (interior_root_position J S X U r hS hX hU hc hit hi)
  exact transfer_at_root (PrincipalTaylorSplit.source q J (succ k))
    (PrincipalTaylorSplit.source q J (succ k')) r e F (unit (two*succ k)) m D φ hF
    (unit_positive _) hD close resid (low.impE apart) size

/-! ### The report rectangle -/

/-- The stage of the split whose roots the endpoint reads. -/
def pinnedStage (n₀ y q : PTm n) : PTm n := reportSplitStage q (reportJT q y) (reportLT n₀)

theorem subst_reportSplitStage {m : ℕ} (σ : Fin n → PTm m) (q J L : PTm n) :
    Syn.subst σ (reportSplitStage q J L) =
      reportSplitStage (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ L) := by
  simp only [reportSplitStage, PrincipalTaylorPrescribedBudget.prescribedStage, PTm.subst_pred,
    PrincipalRightGridFormula.samplingPrecisionT, QuarticTaylorBudgets.subst_strictBinaryLength,
    PrincipalTaylorPrescribedAcceptance.subst_resolutionT, PTm.subst_add, PTm.subst_num,
    PTm.subst_succ, PTm.subst_zero]

/-- **The cut of the stage `k'` with the margin `a/G` (named hypothesis).** Every root of the
principal split of the stage `k'` in the report rectangle enlarged by `a/G` on every side has real
part at most `1/2 + 1/(16T) − a/G`. -/
def HighStageCut (Γ : List (Fm PTm n)) (n₀ y q k' a G : PTm n) : Prop :=
  Γ ⊢[PRAAx] highCut (reportJT q y) (reportLT n₀) (rectS n₀ y q) (rectX n₀ y q) (rectU n₀ y q)
    (PrincipalTaylorSplit.roots q (reportJT q y) k') a G

/-- **Closeness of the two tables at a crossed root right of the cut (named hypothesis).** In the
context of such a root `r` of the pinned stage: `|P'(r) − P(r)| ≤ e/F`. -/
def TablesClose (Γ : List (Fm PTm n)) (n₀ y q k' e F : PTm n) : Prop :=
  rootContext Γ n₀ y q ⊢[PRAAx] distanceBounded
    (evaluate (PrincipalTaylorSplit.source (Syn.shift q) (Syn.shift (reportJT q y))
      (succ (Syn.shift k'))) (entry (Syn.shift (roots n₀ y q)) (var 0)))
    (evaluate (PrincipalTaylorSplit.source (Syn.shift q) (Syn.shift (reportJT q y))
      (succ (reportSplitStage (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift (reportLT n₀)))))
      (entry (Syn.shift (roots n₀ y q)) (var 0)))
    (Syn.shift e) (Syn.shift F)

/-- **The lower bound of the table of the stage `k'` away from its roots (named hypothesis).** In
the context of a crossed root `r` of the pinned stage right of the cut: if every root of the split
of the stage `k'` is at distance at least `a/G` from `r`, then `|P'(r)| ≥ m/D`. -/
def LowerAwayFromRoots (Γ : List (Fm PTm n)) (n₀ y q k' a G m D : PTm n) : Prop :=
  rootContext Γ n₀ y q ⊢[PRAAx]
    factorsApart (PrincipalTaylorSplit.roots (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift k'))
      (entry (Syn.shift (roots n₀ y q)) (var 0)) (Syn.shift a) (Syn.shift G) ⟶
    lower (evaluate (PrincipalTaylorSplit.source (Syn.shift q) (Syn.shift (reportJT q y))
      (succ (Syn.shift k'))) (entry (Syn.shift (roots n₀ y q)) (var 0))) (Syn.shift m) (Syn.shift D)

/-- **The size inequality (named hypothesis).** `e/F + 1/2^(2(k+1)) < m/D` for the pinned stage
`k`, cleared. -/
def SizeRoom (Γ : List (Fm PTm n)) (n₀ y q e F m D : PTm n) : Prop :=
  Γ ⊢[PRAAx] lt ((e*unit (two*succ (pinnedStage n₀ y q))+F)*D)
    (m*(unit (two*succ (pinnedStage n₀ y q))*F))

/-- The root list of the endpoint, shifted, is the root list at the shifted terms. -/
theorem shift_roots (n₀ y q : PTm n) :
    (Syn.shift (roots n₀ y q) : PTm (n+1)) =
      principalRoots (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift (reportLT n₀)) := by
  simp only [roots, Syn.shift, subst_principalRoots]

/-- The side conditions of the report rectangle, in the context of a crossed root right of the
cut: `1 ≤ q`, `8 ≤ T`, `1 ≤ S`, `S ≤ 4X`, `U ≤ S(J+1)`. -/
theorem context_guards (n₀ y q : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift q) ⋏
      (le (num 8) (Syn.shift (reportLT n₀)) ⋏
      (le one (Syn.shift (rectS n₀ y q)) ⋏
      (le (Syn.shift (rectS n₀ y q)) (num 4*Syn.shift (rectX n₀ y q)) ⋏
        le (Syn.shift (rectU n₀ y q))
          (Syn.shift (rectS n₀ y q)*succ (Syn.shift (reportJT q y)))))) := by
  have clock := report_length_paid (Γ := Γ) n₀ hn₀
  have geometry := rect_geometry n₀ y q hn₀ hq
  have positive : rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift q) :=
    (Order.shift_one_le hq).wk.wk.wk
  have large : rootContext Γ n₀ y q ⊢[PRAAx] le (num 8) (Syn.shift (reportLT n₀)) := by
    have h : rootContext Γ n₀ y q ⊢[PRAAx] (le (num 8) (reportLT n₀)).shift := clock.shift.wk.wk.wk
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using h
  have hS : rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift (rectS n₀ y q)) :=
    (Order.shift_one_le geometry.andE₁).wk.wk.wk
  have hX : rootContext Γ n₀ y q ⊢[PRAAx]
      le (Syn.shift (rectS n₀ y q)) (num 4*Syn.shift (rectX n₀ y q)) := by
    have h : rootContext Γ n₀ y q ⊢[PRAAx] (le (rectS n₀ y q) (num 4*rectX n₀ y q)).shift :=
      geometry.andE₂.andE₁.shift.wk.wk.wk
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num] using h
  have hU : rootContext Γ n₀ y q ⊢[PRAAx]
      le (Syn.shift (rectU n₀ y q)) (Syn.shift (rectS n₀ y q)*succ (Syn.shift (reportJT q y))) := by
    have h : rootContext Γ n₀ y q ⊢[PRAAx]
        (le (rectU n₀ y q) (rectS n₀ y q*succ (reportJT q y))).shift :=
      geometry.andE₂.andE₂.shift.wk.wk.wk
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_succ] using h
  exact .andI positive (.andI large (.andI hS (.andI hX hU)))

/-- A canonical root of the principal split in a rectangle is in the disk of the anchor. -/
theorem principal_root_position (q J L S X U R i : PTm n)
    (hR : R = principalRoots q J L)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry R i) ≐ one)
    (hi : Γ ⊢[PRAAx] strictInterior J S X U (entry R i)) :
    Γ ⊢[PRAAx] canonical (entry R i) ⋏ bounded (entry R i) (anchor J) one := by
  subst hR
  have hc : Γ ⊢[PRAAx] canonical (entry (principalRoots q J L) i) :=
    canonical_coefficient_at _ i (principal_roots_canonical q J L hq hL) live
  exact .andI hc (interior_root_position J S X U _ hS hX hU hc hit hi)

/-- **A crossed root right of the cut is canonical and lies in the disk of the anchor**:
`|r| ≤ anchor J` in the chart. -/
theorem crossed_root_position (n₀ y q : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] canonical (entry (Syn.shift (roots n₀ y q)) (var 0)) ⋏
      bounded (entry (Syn.shift (roots n₀ y q)) (var 0)) (anchor (Syn.shift (reportJT q y))) one := by
  have g := context_guards n₀ y q hn₀ hq
  exact principal_root_position (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift (reportLT n₀))
    (Syn.shift (rectS n₀ y q)) (Syn.shift (rectX n₀ y q)) (Syn.shift (rectU n₀ y q))
    (Syn.shift (roots n₀ y q)) (var 0) (shift_roots n₀ y q) g.andE₁ g.andE₂.andE₁
    g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂
    Prf.hyp0.wk.wk Prf.hyp0.wk (root_interior n₀ y q hn₀ hq)

/-- **The root exclusion of the pinned stage from the cut of a higher stage.** -/
theorem cut_transfer (n₀ y q k' a G e F m D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hG : Γ ⊢[PRAAx] le one G) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (excl : HighStageCut Γ n₀ y q k' a G)
    (close : TablesClose Γ n₀ y q k' e F)
    (low : LowerAwayFromRoots Γ n₀ y q k' a G m D)
    (size : SizeRoom Γ n₀ y q e F m D) :
    RootExclusion Γ n₀ y q := by
  have g := context_guards n₀ y q hn₀ hq
  have hG' : rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift G) := (Order.shift_one_le hG).wk.wk.wk
  have hF' : rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift F) := (Order.shift_one_le hF).wk.wk.wk
  have hD' : rootContext Γ n₀ y q ⊢[PRAAx] le one (Syn.shift D) := (Order.shift_one_le hD).wk.wk.wk
  have excl' : rootContext Γ n₀ y q ⊢[PRAAx] highCut (Syn.shift (reportJT q y))
      (Syn.shift (reportLT n₀)) (Syn.shift (rectS n₀ y q)) (Syn.shift (rectX n₀ y q))
      (Syn.shift (rectU n₀ y q))
      (PrincipalTaylorSplit.roots (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift k'))
      (Syn.shift a) (Syn.shift G) := by
    have h : rootContext Γ n₀ y q ⊢[PRAAx] (highCut (reportJT q y) (reportLT n₀) (rectS n₀ y q)
        (rectX n₀ y q) (rectU n₀ y q) (PrincipalTaylorSplit.roots q (reportJT q y) k') a G).shift :=
      (Prf.shift excl).wk.wk.wk
    simpa only [Fm.shift, Syn.shift, subst_highCut, PrincipalTaylorSplit.subst_roots] using h
  have size' : rootContext Γ n₀ y q ⊢[PRAAx]
      lt ((Syn.shift e*unit (two*succ (reportSplitStage (Syn.shift q) (Syn.shift (reportJT q y))
          (Syn.shift (reportLT n₀))))+Syn.shift F)*Syn.shift D)
        (Syn.shift m*(unit (two*succ (reportSplitStage (Syn.shift q) (Syn.shift (reportJT q y))
          (Syn.shift (reportLT n₀))))*Syn.shift F)) := by
    have h : rootContext Γ n₀ y q ⊢[PRAAx]
        (lt ((e*unit (two*succ (pinnedStage n₀ y q))+F)*D)
          (m*(unit (two*succ (pinnedStage n₀ y q))*F))).shift :=
      (Prf.shift size).wk.wk.wk
    simpa only [Fm.shift, Syn.shift, subst_lt, PTm.subst_mul, PTm.subst_add, PTm.subst_succ,
      PTm.subst_zero, subst_unit, pinnedStage, subst_reportSplitStage, two, one] using h
  exact principal_crossed_root_absurd (Syn.shift q) (Syn.shift (reportJT q y))
    (Syn.shift (reportLT n₀)) (Syn.shift k') (Syn.shift (rectS n₀ y q)) (Syn.shift (rectX n₀ y q))
    (Syn.shift (rectU n₀ y q)) (Syn.shift (roots n₀ y q)) (var 0) (Syn.shift a) (Syn.shift G)
    (Syn.shift e) (Syn.shift F) (Syn.shift m) (Syn.shift D) Fm.bot (shift_roots n₀ y q)
    g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂.andE₂
    hG' hF' hD' Prf.hyp0.wk.wk Prf.hyp0.wk (root_interior n₀ y q hn₀ hq) Prf.hyp0 close low
    excl' size'

/-- **The crossed-root cut of the pinned stage from the cut of a higher stage.** -/
theorem marked_cut_transfer (n₀ y q k' a G e F m D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hG : Γ ⊢[PRAAx] le one G) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (excl : HighStageCut Γ n₀ y q k' a G)
    (close : TablesClose Γ n₀ y q k' e F)
    (low : LowerAwayFromRoots Γ n₀ y q k' a G m D)
    (size : SizeRoom Γ n₀ y q e F m D) :
    Γ ⊢[PRAAx] markedCut n₀ y q :=
  cut_of_exclusion n₀ y q (cut_transfer n₀ y q k' a G e F m D hn₀ hq hG hF hD excl close low size)

#print axioms apart_of_high_cut
#print axioms principal_crossed_root_absurd
#print axioms crossed_root_position
#print axioms cut_transfer
#print axioms marked_cut_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCut
