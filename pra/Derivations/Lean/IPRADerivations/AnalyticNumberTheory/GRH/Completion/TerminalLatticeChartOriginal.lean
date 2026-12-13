import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartColumns

/-! Compute the pivot clock from the original Gram generator samples.
The finer grid and the integer extension are used in the proof only.
In particular the probes and the chosen digit programs do not have
to read either witness. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel modulus nonsingular subst_modulus subst_nonsingular)
open TerminalLatticeChart (coarse subst_coarse checkedSurvey subst_checkedSurvey
  survey_rank survey_rows same_modulus same_hankel extendsTrace refinement refined_survey)
open TerminalTraceGenerator (relation)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coarse_at (U m : PTm 1) (x : PTm n) :
    scalarAt (coarse U m) x = coarse (scalarAt U x) (scalarAt m x) := by
  simp only [scalarAt,subst_coarse]

private theorem original_rank (T W m : PTm n)
    (e : Γ ⊢[PRAAx] extendsTrace W T m) (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular T m) :
    Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular W m := by
  unfold TerminalTraceRecovery.nonsingular
  ipra_rw [same_hankel W T m e] using [TerminalInverseColumn.subst_regular]
  exact hn

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

theorem refined_columns (N x B T H Q D L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt U x) (scalarAt a.degree x) H Q L)
    (hu : Γ ⊢[PRAAx] refinement (scalarAt U x) B T (scalarAt a.degree x) H Q D)
    (ht : Γ ⊢[PRAAx] probesNeeded s P τ h r a g w (coarse U a.degree) N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a (coarse U a.degree))))) N x := by
  have h := refined_survey _ _ _ _ _ _ _ _ hg hu
  have v := h.andE₁
  have e := hf.eqTrans (same_modulus _ _ _ h.andE₂)
  have hn := original_rank _ _ _ h.andE₂ (survey_rank _ _ _ _ _ _ v)
  refine all_trace_columns _ _ _ _ _ _ _ _ _ _ _ hm ?_ ?_
  · rw [coarse_at]
    exact hn
  unfold traceNeeded
  ipra_enter [hi,hp,bad] with [hm,e,v] using [subst_scalarAt,subst_modulus,subst_checkedSurvey]
  ipra_scope p sh Δ shifting [x]
  refine .andI ?_ (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)
  change Δ ⊢[PRAAx] TerminalLocalCompanion.rows p
    (TerminalCrossScalar.rows (scalarAt a.modulus x') (scalarAt a.degree x')) (scalarAt a.degree x')
  ipra_rw [e] using [TerminalLocalCompanion.subst_rows,TerminalCrossScalar.subst_rows]
  exact survey_rows _ _ _ _ _ _ _ hp hm v

#print axioms refined_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
