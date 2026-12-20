import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableStandard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStablePlaces

/-! Read the coordinate prices and change-of-basis condition over the elements of a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (ex_iff)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalWeightedOrbit (maps)

variable {M : PRAModel} {x : M.V}

def adapted (Ω : Set (Fm PTm 1)) (p a b A m : PTm 1) :=
  ∃ B U : PTm 1, nonzero (determinant B m) ∈ Ω ∧ maps A B U m ∈ Ω ∧ prices Ω p a b U m

theorem adapted_iff (gen : Generated M x) (p a b A m : PTm 1) :
    charts p a b A m ∈ theory M x ↔ adapted (theory M x) p a b A m := by
  rw [charts,ex_iff gen]
  simp only [subst_chart,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  refine exists_congr fun B => ?_
  rw [chart,ex_iff gen]
  simp only [subst_certificate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact exists_congr fun U => and_congr Iff.rfl (and_congr Iff.rfl (prices_iff p a b U m))

#print axioms adapted_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
