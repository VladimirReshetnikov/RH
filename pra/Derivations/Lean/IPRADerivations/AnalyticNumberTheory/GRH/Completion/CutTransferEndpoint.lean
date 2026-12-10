import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut

/-!
# `RiemannIPRA.RH` from the cut of a free, higher stage of the principal split

`RHRootGuardExclusion.rh_of_root_exclusion` derives `[] ⊢ RiemannIPRA.RH` from the two root
exclusions `RootExclusion unitContext n n 1` and `RootExclusion unitContext n (2n) 1`
(`n = t + 100`), which speak about the roots of the principal split at the stage
`pinnedStage n₀ y 1 = reportSplitStage 1 (reportJT 1 y) (reportLT n₀)`. `CutTransferCut.cut_transfer`
replaces each of them by statements about the split at an arbitrary stage.

## Results

* `closeOnDisk P P' A e F`: the formula `∀ z` canonical with `|z| ≤ A`, `|P'(z) − P(z)| ≤ e/F`;
  `close_at` instantiates it.
* `tables_close_of_disk`: `CutTransferCut.TablesClose Γ n₀ y q k' e F` from closeness of the two
  tables on the disk `|z| ≤ anchor J` (`J = reportJT q y`), in the format
  `distanceBounded (evaluate (source q J (succ k')) z) (evaluate (source q J (succ k)) z) e F`.
* `rh_of_high_stage_exclusion`: `[] ⊢[PRAAx] RiemannIPRA.RH` from the named hypotheses of
  `CutTransferCut` at the cutoffs `n` and `2n`, with independent stages `k₁`, `k₂` and constants.
* `rh_of_high_stage_exclusion_disk`: the same with closeness given on the disk.

Not proved here: the hypotheses of `rh_of_high_stage_exclusion` (two instances each of
`HighStageCut`, `TablesClose`, `LowerAwayFromRoots`, `SizeRoom`, and the positivity of the
denominators). The stages `k₁`, `k₂ : PTm 1` are arbitrary terms in the variable `t`; no hypothesis
bounds them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open QuarticTaylorCoefficientProgram (anchor)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardExclusion (roots rootContext rh_of_root_exclusion)
open CutTransferCut (HighStageCut TablesClose LowerAwayFromRoots SizeRoom pinnedStage cut_transfer
  crossed_root_position subst_reportSplitStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Closeness on a disk -/

/-- **Closeness of two tables on a disk.** For every canonical `z` with `|z| ≤ A`:
`|P'(z) − P(z)| ≤ e/F`. -/
def closeOnDisk (P P' A e F : PTm n) : Fm PTm n := .all
  (canonical (var 0) ⟶ bounded (var 0) (Syn.shift A) one ⟶
    distanceBounded (evaluate (Syn.shift P') (var 0)) (evaluate (Syn.shift P) (var 0))
      (Syn.shift e) (Syn.shift F))

ipra_subst closeOnDisk [Syn.shift_subst, Syn.subst_shift]

/-- Closeness on a disk at a point of the disk. -/
theorem close_at (P P' A e F z : PTm n) (h : Γ ⊢[PRAAx] closeOnDisk P P' A e F)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z A one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P' z) (evaluate P z) e F := by
  ipra_elim h at z with [hc, hz] using [closeOnDisk]

/-- **Closeness at the crossed roots from closeness on the disk of the anchor.** -/
theorem tables_close_of_disk (n₀ y q k' e F : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (close : Γ ⊢[PRAAx] closeOnDisk
      (PrincipalTaylorSplit.source q (reportJT q y) (succ (pinnedStage n₀ y q)))
      (PrincipalTaylorSplit.source q (reportJT q y) (succ k')) (anchor (reportJT q y)) e F) :
    TablesClose Γ n₀ y q k' e F := by
  have pos := crossed_root_position n₀ y q hn₀ hq
  have h : rootContext Γ n₀ y q ⊢[PRAAx] (closeOnDisk
      (PrincipalTaylorSplit.source q (reportJT q y) (succ (pinnedStage n₀ y q)))
      (PrincipalTaylorSplit.source q (reportJT q y) (succ k')) (anchor (reportJT q y)) e F).shift :=
    (Prf.shift close).wk.wk.wk
  have h' : rootContext Γ n₀ y q ⊢[PRAAx] closeOnDisk
      (PrincipalTaylorSplit.source (Syn.shift q) (Syn.shift (reportJT q y))
        (succ (reportSplitStage (Syn.shift q) (Syn.shift (reportJT q y)) (Syn.shift (reportLT n₀)))))
      (PrincipalTaylorSplit.source (Syn.shift q) (Syn.shift (reportJT q y)) (succ (Syn.shift k')))
      (anchor (Syn.shift (reportJT q y))) (Syn.shift e) (Syn.shift F) := by
    simpa only [Fm.shift, Syn.shift, subst_closeOnDisk, PrincipalTaylorSplit.subst_source,
      QuarticTaylorCoefficientProgram.subst_anchor, PTm.subst_succ, pinnedStage,
      subst_reportSplitStage] using h
  exact close_at _ _ _ _ _ (entry (Syn.shift (roots n₀ y q)) (var 0)) h' pos.andE₁ pos.andE₂

/-! ### The endpoint -/

/-- **`RiemannIPRA.RH` from the cuts of higher stages.** At each of the cutoffs `y ∈ {n, 2n}`
(`n = t + 100`), with a stage `kᵢ`, a distance `aᵢ/Gᵢ`, a closeness `eᵢ/Fᵢ` and a margin
`mᵢ/Dᵢ`: the cut of the stage `kᵢ` with the margin `aᵢ/Gᵢ`, closeness of the tables of the stages
`kᵢ` and `pinnedStage n y 1` at the crossed roots, the lower bound of the table of the stage `kᵢ`
away from its roots, and the size inequality. -/
theorem rh_of_high_stage_exclusion
    (k₁ a₁ G₁ e₁ F₁ m₁ D₁ k₂ a₂ G₂ e₂ F₂ m₂ D₂ : PTm 1)
    (hG₁ : unitContext ⊢[PRAAx] le one G₁) (hF₁ : unitContext ⊢[PRAAx] le one F₁)
    (hD₁ : unitContext ⊢[PRAAx] le one D₁)
    (hG₂ : unitContext ⊢[PRAAx] le one G₂) (hF₂ : unitContext ⊢[PRAAx] le one F₂)
    (hD₂ : unitContext ⊢[PRAAx] le one D₂)
    (exclN : HighStageCut unitContext cutoff cutoff one k₁ a₁ G₁)
    (closeN : TablesClose unitContext cutoff cutoff one k₁ e₁ F₁)
    (lowN : LowerAwayFromRoots unitContext cutoff cutoff one k₁ a₁ G₁ m₁ D₁)
    (sizeN : SizeRoom unitContext cutoff cutoff one e₁ F₁ m₁ D₁)
    (excl2N : HighStageCut unitContext cutoff (two*cutoff) one k₂ a₂ G₂)
    (close2N : TablesClose unitContext cutoff (two*cutoff) one k₂ e₂ F₂)
    (low2N : LowerAwayFromRoots unitContext cutoff (two*cutoff) one k₂ a₂ G₂ m₂ D₂)
    (size2N : SizeRoom unitContext cutoff (two*cutoff) one e₂ F₂ m₂ D₂) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have big : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_root_exclusion
    (cut_transfer cutoff cutoff one k₁ a₁ G₁ e₁ F₁ m₁ D₁ big (le_refl one) hG₁ hF₁ hD₁
      exclN closeN lowN sizeN)
    (cut_transfer cutoff (two*cutoff) one k₂ a₂ G₂ e₂ F₂ m₂ D₂ big (le_refl one) hG₂ hF₂ hD₂
      excl2N close2N low2N size2N)

/-- **`RiemannIPRA.RH` from the cuts of higher stages, with closeness on the disk of the anchor.** -/
theorem rh_of_high_stage_exclusion_disk
    (k₁ a₁ G₁ e₁ F₁ m₁ D₁ k₂ a₂ G₂ e₂ F₂ m₂ D₂ : PTm 1)
    (hG₁ : unitContext ⊢[PRAAx] le one G₁) (hF₁ : unitContext ⊢[PRAAx] le one F₁)
    (hD₁ : unitContext ⊢[PRAAx] le one D₁)
    (hG₂ : unitContext ⊢[PRAAx] le one G₂) (hF₂ : unitContext ⊢[PRAAx] le one F₂)
    (hD₂ : unitContext ⊢[PRAAx] le one D₂)
    (exclN : HighStageCut unitContext cutoff cutoff one k₁ a₁ G₁)
    (closeN : unitContext ⊢[PRAAx] closeOnDisk
      (PrincipalTaylorSplit.source one (reportJT one cutoff) (succ (pinnedStage cutoff cutoff one)))
      (PrincipalTaylorSplit.source one (reportJT one cutoff) (succ k₁))
      (anchor (reportJT one cutoff)) e₁ F₁)
    (lowN : LowerAwayFromRoots unitContext cutoff cutoff one k₁ a₁ G₁ m₁ D₁)
    (sizeN : SizeRoom unitContext cutoff cutoff one e₁ F₁ m₁ D₁)
    (excl2N : HighStageCut unitContext cutoff (two*cutoff) one k₂ a₂ G₂)
    (close2N : unitContext ⊢[PRAAx] closeOnDisk
      (PrincipalTaylorSplit.source one (reportJT one (two*cutoff))
        (succ (pinnedStage cutoff (two*cutoff) one)))
      (PrincipalTaylorSplit.source one (reportJT one (two*cutoff)) (succ k₂))
      (anchor (reportJT one (two*cutoff))) e₂ F₂)
    (low2N : LowerAwayFromRoots unitContext cutoff (two*cutoff) one k₂ a₂ G₂ m₂ D₂)
    (size2N : SizeRoom unitContext cutoff (two*cutoff) one e₂ F₂ m₂ D₂) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  have big : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)
  exact rh_of_high_stage_exclusion k₁ a₁ G₁ e₁ F₁ m₁ D₁ k₂ a₂ G₂ e₂ F₂ m₂ D₂ hG₁ hF₁ hD₁ hG₂ hF₂ hD₂
    exclN (tables_close_of_disk cutoff cutoff one k₁ e₁ F₁ big (le_refl one) closeN) lowN sizeN
    excl2N (tables_close_of_disk cutoff (two*cutoff) one k₂ e₂ F₂ big (le_refl one) close2N)
    low2N size2N

#print axioms close_at
#print axioms tables_close_of_disk
#print axioms rh_of_high_stage_exclusion
#print axioms rh_of_high_stage_exclusion_disk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferEndpoint
