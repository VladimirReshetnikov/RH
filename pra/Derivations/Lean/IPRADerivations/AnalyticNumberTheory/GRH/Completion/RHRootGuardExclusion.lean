import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardEndpoint

/-!
# `RiemannIPRA.RH` from the exclusion of a crossed root to the right of the cut

`RHRootGuardEndpoint.rh_of_root_clearance` derives `[] ⊢ RiemannIPRA.RH` from the crossed-root cut
`RHRootGuardCut.markedCut n y 1` at the cutoffs `y ∈ {n, 2n}` (`n = t + 100`). The cut is a bounded
universal statement over the root list of the principal split with a decidable matrix. This module
replaces it by the statement that a root-counting argument delivers: a root that violates it is
contradictory. A violation is a root of the split, not a small value of the stored table.

Notation, for a modulus `q`, a scale `n₀` and a cutoff `y`: `J = reportJT q y`, `T = reportLT n₀`,

* `roots n₀ y q = principalRoots q J T`: the root list returned by the split of the stored Taylor
  table of the principal function at the report stage (`PrincipalTaylorSplit.roots`), in the chart
  coordinate `z = s − anchor J`;
* `rectS n₀ y q`, `rectX n₀ y q`, `rectU n₀ y q`: the mesh denominator `S`, the left mark `X` and
  the height mark `U` of the report rectangle, the terms that `markedCut` reads.

For a root `r` with raw denominator `d = rawDen r`, the abscissa `x = rootAbscissa J r` is the
numerator of the real part of the point `s` that `r` represents: `Re s = x / d`.

* `rootContext Γ n₀ y q` is the context, over one further variable `i = var 0`, of a root
  `r = entry (roots n₀ y q) i` of the split that is crossed and lies to the right of the cut:
    `(8 T + 1) · d < 16 T · x`       (`Re s > 1/2 + 1/(16 T)`),
    `crossingBit J S X U r = 1`      (`X/S ≤ Re s ≤ 2` and `|Im s| ≤ U/S`),
    `i < length (roots n₀ y q)`,
  in front of `Γ` shifted.
* `RootExclusion Γ n₀ y q` (the named hypothesis): `rootContext Γ n₀ y q ⊢ ⊥`.
* `crossedRootRight n₀ y q`: the formula `∃ i`, the three formulas above.

Proved:

* `cut_of_exclusion`, `exclusion_of_cut`: `RootExclusion Γ n₀ y q` is equivalent to
  `Γ ⊢ markedCut n₀ y q` (the comparison `realCut` is one order comparison of naturals).
* `root_decidable`: `crossedRootRight n₀ y q` is decidable (it is the formula of a bounded
  syntax, `BoundedSyntax.bounded_decidable`).
* `cut_or_root`: `markedCut n₀ y q ∨ crossedRootRight n₀ y q`.
* `root_of_failed_guard`: `¬ markedCut n₀ y q → crossedRootRight n₀ y q`: a failed cut yields an
  index of a crossed root to the right of the cut.
* `rect_geometry`: `1 ≤ S`, `S ≤ 4 X` and `U ≤ S (J + 1)`, for `1 ≤ q` and `100 ≤ n₀`: the left
  side of the rectangle has real part at least `1/4` and its height is at most `J + 1`.
* `root_interior`: in `rootContext Γ n₀ y q`, for `1 ≤ q` and `100 ≤ n₀` in `Γ`, the root is
  strictly inside the rectangle (`strictInterior J S X U r`): `X/S < Re s < 2`, `|Im s| < U/S`.
  Together with the first formula of the context: `max (X/S, 1/2 + 1/(16 T)) < Re s < 2` and
  `|Im s| < U/S ≤ J + 1`.
* `rh_of_root_exclusion`: `[] ⊢ RiemannIPRA.RH` from `RootExclusion unitContext n n 1` and
  `RootExclusion unitContext n (2n) 1`.

Not proved: the two exclusions `RootExclusion unitContext cutoff cutoff one` and
`RootExclusion unitContext cutoff (two*cutoff) one`. They are the hypotheses `exclN`, `excl2N` of
`rh_of_root_exclusion`, and its only hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardExclusion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bounded_decidable)
open GaussianRationalL1 (rawDen)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedCrossedRootBin (realCut)
open RetainedHorizontalMarkSearch (findMark)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedPrincipalMarkedResidue (principal_marked_geometry)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (crossingBit heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardCut (markedCut)
open RHRootGuardEndpoint (rh_of_root_clearance)
open scoped Fm

variable {n : ℕ}

/-! ### The terms of the report rectangle -/

/-- The root list of the principal split at the report stage. -/
def roots (n₀ y q : PTm n) : PTm n := principalRoots q (reportJT q y) (reportLT n₀)

/-- The mesh denominator `S` of the report rectangle. -/
def rectS (n₀ y q : PTm n) : PTm n :=
  let R := roots n₀ y q
  meshDenominator (reportLeftDivisions R (reportJT q y) y (reportHT y)) (reportHeightDivisions R)

/-- The left mark `X` of the report rectangle: its left side has real part `X/S`. -/
def rectX (n₀ y q : PTm n) : PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let R := roots n₀ y q
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let lo := computedBinTable J R false
  let hi := computedBinTable J R true
  let a := RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
    (reportScoreData J h R N chargeDenominator q hi lo) J R N (reportBudget chargeBody J h R q)
  leftNumerator N M a

/-- The height mark `U` of the report rectangle: its horizontal sides have imaginary part
`± U/S`. -/
def rectU (n₀ y q : PTm n) : PTm n :=
  let J := reportJT q y
  let R := roots n₀ y q
  let N := reportLeftDivisions R J y (reportHT y)
  let M := reportHeightDivisions R
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  heightNumerator J N M b

/-! ### The exclusion -/

/-- The context of a crossed root of the principal split to the right of the cut: the root is the
entry `var 0` of the root list. -/
def rootContext (Γ : List (Fm PTm n)) (n₀ y q : PTm n) : List (Fm PTm (n+1)) :=
  let s (x : PTm n) := Syn.shift x
  let J := s (reportJT q y)
  let T := s (reportLT n₀)
  let z : PTm (n+1) := entry (s (roots n₀ y q)) (var 0)
  lt ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z) ::
    (crossingBit J (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q)) z ≐ one) ::
    lt (var 0) (length (s (roots n₀ y q))) :: Γ.map Fm.shift

/-- **Exclusion of a crossed root to the right of the cut (open).** A root of the principal split
in the closed report rectangle with real part greater than `1/2 + 1/(16 T)` derives `⊥`. The index
of the root is a free object variable; `n₀`, `y`, `q` are arbitrary terms over the context `Γ`. -/
def RootExclusion (Γ : List (Fm PTm n)) (n₀ y q : PTm n) : Prop :=
  rootContext Γ n₀ y q ⊢[PRAAx] Fm.bot

/-- **The crossed-root cut from the exclusion of its violation.** -/
theorem cut_of_exclusion {Γ : List (Fm PTm n)} (n₀ y q : PTm n)
    (excl : RootExclusion Γ n₀ y q) : Γ ⊢[PRAAx] markedCut n₀ y q := by
  let s (x : PTm n) := Syn.shift x
  let J := s (reportJT q y)
  let T := s (reportLT n₀)
  let z : PTm (n+1) := entry (s (roots n₀ y q)) (var 0)
  refine .allI (.impI (.impI ?_))
  exact (lt_or_le ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)).orE (.botE _ excl) Prf.hyp0

/-- **The exclusion from the crossed-root cut.** The converse of `cut_of_exclusion`. -/
theorem exclusion_of_cut {Γ : List (Fm PTm n)} (n₀ y q : PTm n)
    (hcut : Γ ⊢[PRAAx] markedCut n₀ y q) : RootExclusion Γ n₀ y q := by
  let s (x : PTm n) := Syn.shift x
  let J := s (reportJT q y)
  let T := s (reportLT n₀)
  let z : PTm (n+1) := entry (s (roots n₀ y q)) (var 0)
  let live := lt (var 0) (length (s (roots n₀ y q)))
  let hit := crossingBit J (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q)) z ≐ one
  let right := lt ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)
  let Δ := right :: hit :: live :: Γ.map Fm.shift
  have opened : Γ.map Fm.shift ⊢[PRAAx] live ⟶ (hit ⟶ realCut J T z) := hcut.allOpen
  have isLive : Δ ⊢[PRAAx] live := Prf.hyp0.wk.wk
  have isHit : Δ ⊢[PRAAx] hit := Prf.hyp0.wk
  have isRight : Δ ⊢[PRAAx] right := Prf.hyp0
  have cut : Δ ⊢[PRAAx] realCut J T z := (opened.wk.wk.wk.impE isLive).impE isHit
  exact (le_lt_absurd Fm.bot cut isRight : Δ ⊢[PRAAx] Fm.bot)

/-- **`RiemannIPRA.RH` from the two root exclusions at modulus one.** If, at the cutoffs `n` and
`2n`, a root of the principal split in the closed report rectangle with real part greater than
`1/2 + 1/(16 T)` derives `⊥`, then `[] ⊢ RiemannIPRA.RH`. -/
theorem rh_of_root_exclusion
    (exclN : RootExclusion unitContext cutoff cutoff one)
    (excl2N : RootExclusion unitContext cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_root_clearance (cut_of_exclusion cutoff cutoff one exclN)
    (cut_of_exclusion cutoff (two*cutoff) one excl2N)

/-! ### Where the root lies -/

/-- The report rectangle: `1 ≤ S`, `S ≤ 4 X` and `U ≤ S (J + 1)`. -/
theorem rect_geometry {Γ : List (Fm PTm n)} (n₀ y q : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (rectS n₀ y q) ⋏ le (rectS n₀ y q) (num 4*rectX n₀ y q) ⋏
      le (rectU n₀ y q) (rectS n₀ y q*succ (reportJT q y)) := by
  have geometry := principal_marked_geometry q (reportJT q y) (reportLT n₀) y (reportHT y) hq
    (report_length_paid n₀ hn₀)
  exact .andI geometry.andE₁ (.andI geometry.andE₂.andE₁ geometry.andE₂.andE₂.andE₁)

/-- **The root is strictly inside the report rectangle.** -/
theorem root_interior {Γ : List (Fm PTm n)} (n₀ y q : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] strictInterior (Syn.shift (reportJT q y))
      (Syn.shift (rectS n₀ y q)) (Syn.shift (rectX n₀ y q)) (Syn.shift (rectU n₀ y q))
      (entry (Syn.shift (roots n₀ y q)) (var 0)) := by
  have geometry := principal_marked_geometry q (reportJT q y) (reportLT n₀) y (reportHT y) hq
    (report_length_paid n₀ hn₀)
  let s (x : PTm n) := Syn.shift x
  let J := s (reportJT q y)
  let T := s (reportLT n₀)
  let z : PTm (n+1) := entry (s (roots n₀ y q)) (var 0)
  let live := lt (var 0) (length (s (roots n₀ y q)))
  let hit := crossingBit J (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q)) z ≐ one
  let right := lt ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)
  let Δ := right :: hit :: live :: Γ.map Fm.shift
  have inside : Γ.map Fm.shift ⊢[PRAAx] live ⟶ (hit ⟶
      strictInterior J (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q)) z) :=
    geometry.andE₂.andE₂.andE₂.allOpen
  have isLive : Δ ⊢[PRAAx] live := Prf.hyp0.wk.wk
  have isHit : Δ ⊢[PRAAx] hit := Prf.hyp0.wk
  exact ((inside.wk.wk.wk.impE isLive).impE isHit : Δ ⊢[PRAAx] _)

/-! ### A failed cut yields a root -/

/-- **A crossed root to the right of the cut exists.** -/
def crossedRootRight (n₀ y q : PTm n) : Fm PTm n :=
  let s (x : PTm n) := Syn.shift x
  let J := s (reportJT q y)
  let T := s (reportLT n₀)
  let z : PTm (n+1) := entry (s (roots n₀ y q)) (var 0)
  Fm.ex (lt (var 0) (length (s (roots n₀ y q))) ⋏
    ((crossingBit J (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q)) z ≐ one) ⋏
      lt ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)))

/-- The bounded syntax of `crossedRootRight`, at arbitrary terms. -/
private def rootSyntax (J S X U T R : PTm n) : BFm n :=
  .ex (length R)
    (.and (.eq (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
        (entry (Syn.shift R) (var 0))) one)
      (BFm.lt ((num 8*Syn.shift T+one)*rawDen (entry (Syn.shift R) (var 0)))
        ((num 16*Syn.shift T)*rootAbscissa (Syn.shift J) (entry (Syn.shift R) (var 0)))))

private theorem formula_rootSyntax (J S X U T R : PTm n) :
    formula (rootSyntax J S X U T R) =
      Fm.ex (lt (var 0) (length (Syn.shift R)) ⋏
        ((crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U)
            (entry (Syn.shift R) (var 0)) ≐ one) ⋏
          lt ((num 8*Syn.shift T+one)*rawDen (entry (Syn.shift R) (var 0)))
            ((num 16*Syn.shift T)*rootAbscissa (Syn.shift J) (entry (Syn.shift R) (var 0))))) := by
  simp only [rootSyntax, formula, BFm.lt, BFm.le, lt, le, Syn.shift, subst_length]

/-- The existence of a crossed root to the right of the cut is decidable. -/
theorem root_decidable {Γ : List (Fm PTm n)} (n₀ y q : PTm n) :
    Γ ⊢[PRAAx] crossedRootRight n₀ y q ⋎ neg (crossedRootRight n₀ y q) := by
  have h := bounded_decidable (Γ := Γ) (rootSyntax (reportJT q y) (rectS n₀ y q) (rectX n₀ y q)
    (rectU n₀ y q) (reportLT n₀) (roots n₀ y q)) var
  rw [Fm.subst_id, formula_rootSyntax] at h
  exact h

private theorem ex_shift_intro {a : Fm PTm (n+1)} {Δ : List (Fm PTm (n+1))}
    (h : Δ ⊢[PRAAx] a) : Δ ⊢[PRAAx] (Fm.ex a).shift :=
  .exI (var 0) (by simpa only [Fm.shift, Fm.subst_ex, Fm.subst_up_succ_inst] using h)

/-- **The cut holds, or a crossed root lies to the right of it.** -/
theorem cut_or_root {Γ : List (Fm PTm n)} (n₀ y q : PTm n) :
    Γ ⊢[PRAAx] markedCut n₀ y q ⋎ crossedRootRight n₀ y q := by
  refine (root_decidable n₀ y q).orE (.orI₂ Prf.hyp0) (.orI₁ ?_)
  let E := crossedRootRight n₀ y q
  let s (x : PTm n) := Syn.shift x
  let J := s (reportJT q y)
  let T := s (reportLT n₀)
  let z : PTm (n+1) := entry (s (roots n₀ y q)) (var 0)
  let live := lt (var 0) (length (s (roots n₀ y q)))
  let hit := crossingBit J (s (rectS n₀ y q)) (s (rectX n₀ y q)) (s (rectU n₀ y q)) z ≐ one
  let right := lt ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)
  let Δ := right :: hit :: live :: (neg E :: Γ).map Fm.shift
  have none : Δ ⊢[PRAAx] (neg E).shift :=
    (Prf.hyp0 : (neg E :: Γ) ⊢[PRAAx] neg E).shift.wk.wk.wk
  have isLive : Δ ⊢[PRAAx] live := Prf.hyp0.wk.wk
  have isHit : Δ ⊢[PRAAx] hit := Prf.hyp0.wk
  have isRight : Δ ⊢[PRAAx] right := Prf.hyp0
  have body : Δ ⊢[PRAAx] live ⋏ (hit ⋏ right) := .andI isLive (.andI isHit isRight)
  have found : Δ ⊢[PRAAx] E.shift := ex_shift_intro body
  have absurd : Δ ⊢[PRAAx] Fm.bot := .impE none found
  refine .allI (.impI (.impI ?_))
  exact (lt_or_le ((num 8*T+one)*rawDen z) ((num 16*T)*rootAbscissa J z)).orE (.botE _ absurd) Prf.hyp0

/-- **A failed cut yields a root.** If the crossed-root cut fails, some root of the principal split
lies in the closed report rectangle with real part greater than `1/2 + 1/(16 T)`. -/
theorem root_of_failed_guard {Γ : List (Fm PTm n)} (n₀ y q : PTm n) :
    Γ ⊢[PRAAx] neg (markedCut n₀ y q) ⟶ crossedRootRight n₀ y q :=
  .impI ((cut_or_root n₀ y q).orE (.botE _ (.impE Prf.hyp1 Prf.hyp0)) Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardExclusion
