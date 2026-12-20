import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRejectedComparison

/-! Compare the actual masked coordinates with the projected Schur polynomial at every word. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory all_instance of_derivation)
open Primes (prime)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianRationalFubini (column subst_column)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1)
    (hl : lt l a.degree ∈ theory M x)

include hp ok hl

theorem retained_schur_agrees (hv : lt v a.fullWords ∈ theory M x) :
    qAgrees a.p (succ (succ P)) (inst2 (a.maskedRetained (succ P) b l) v (var 0))
      (embed (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0))
        v (var 0))) ∈ theory M x := by
  refine a.masked_agreement (succ P) b l v _ _ _ hp ?_
  intro good
  have read := all_instance (a.projection_grid_read (M := M) (x := x) P b l) v
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_inst2, subst_column,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at read
  have e : (embed (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift P b l) (var 0))
      v (var 0)) ≐ column (a.projectionGrid P b l) v (pw a.degree a.Q) (var 0)) ∈ theory M x :=
    read hv
  exact of_derivation (ipra_uses [e, a.grid_column_agrees hp ok P b l v good hl])
    (q_agree_congr (.eqRefl _) Prf.hyp0.eqSymm Prf.hyp1)

#print axioms retained_schur_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
