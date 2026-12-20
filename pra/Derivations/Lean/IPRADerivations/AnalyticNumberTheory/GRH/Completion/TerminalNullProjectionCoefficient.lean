import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionContract

/-! Read a source coefficient after multiplying the projected grid by the filling matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianRationalFubini (rowFirst)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H b l : PTm 1)

def projectionGrid :=
  gridSamples a.records a.fullBase (a.markedSamples (succ H)) a.base a.Q
    (a.outputWeights (succ H) b l)

def projectedCoefficient (K : PTm 3) (j : PTm 1) :=
  rowFirst (gridTimes (a.projectionGrid H b l) K j) (pw a.degree a.Q) a.fullWords (var 0 : PTm 1)

theorem projection_grid_read :
    gridRead (a.projectionGrid H b l)
      (a.schurPolynomial a.pivotMatrix (a.projectedLift H b l) (var 0)) (pw a.degree a.Q)
      a.fullWords (var 0) ∈ theory M x := by
  unfold gridRead
  apply bounded
  · exact True.intro
  simp only [Fm.subst_eq, subst_embed, subst_inst2, GaussianRationalFubini.subst_column,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  intro v _hv
  have h := grid_column (Γ := []) a.records a.fullBase (a.markedSamples (succ H)) v
    a.base a.Q (a.outputWeights (succ H) b l) (pw a.degree a.Q) (var 0 : PTm 1)
  rw [slot_inst] at h
  exact of_derivation (ipra_uses [a.projected_schur_at (M := M) (x := x) H b l v])
    (Prf.hyp0.eqTrans h.wk.eqSymm)

theorem projected_coefficient_at (K : PTm 3) (j : PTm 1) :
    (embed (inst2 (changeWeights a a.pivotMatrix K a.fullWords (a.projectedLift H b l) (var 0))
      j (var 0)) ≐ a.projectedCoefficient H b l K j) ∈ theory M x := by
  have ctx := ipra_uses [a.projection_grid_read (M := M) (x := x) H b l]
  apply of_derivation ctx
  have h := grid_action _ K j _ _ _ _ (item ctx 0)
  rw [slot_inst] at h
  unfold changeWeights
  rw [column_action_at,slot_inst]
  exact h

#print axioms projection_grid_read
#print axioms projected_coefficient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
