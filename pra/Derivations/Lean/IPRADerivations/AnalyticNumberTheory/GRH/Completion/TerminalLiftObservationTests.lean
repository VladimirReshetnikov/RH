import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTupleInput
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! # One class bound for all translates and support entries

At a generator, the remaining obligations for an observed family are
exactly its individual program tests. Prove the bound on the list
sizes once at the original parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalLiftKernel.Program (classes observations observedRow observation subst_observation
  subst_observedRow)
open TerminalLiftTuple (small)
open TerminalRestrictedPaths (paths)

variable {M : PRAModel} {x : M.V} (s : Family)
variable (F U m l j h b N G X y v k W J D I H P Q : PTm 1)

def testsAt (M : PRAModel) (x : M.V) (s : Family)
    (F U m l j h b N G X y v k W J D I H P Q : PTm 1) :=
  ∀ t, lt t G ∈ theory M x → ∀ a, lt a X ∈ theory M x →
    let V := paths (RationalRowSpanGaussianEmbedding.matrix F b N) U m l b N X t
    (s.program.withRates rates).test I H (observationInput t a W J D y l j h U v) k
      (read s.projection l j h U v) b P Q (read s.radius l j h U v)
      (read s.precision l j h U v) V a ∈ theory M x

theorem observed_iff_tests {r : PTm 2} (gen : Generated M x)
    (reader : s.program.radix = tupleReader r)
    (bound : small r v k (classes W) ∈ theory M x) :
    s.observed F U m l j h b N G X y v k W J D I H P Q ∈ theory M x ↔
      testsAt M x s F U m l j h b N G X y v k W J D I H P Q := by
  unfold observed observations testsAt
  rw [all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_observedRow,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,mem_imp_iff]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [observedRow,all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_observation,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,mem_imp_iff]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  unfold observation
  rw [mem_and_iff]
  refine and_iff_left ?_
  change small s.program.radix (observationInput t a W J D y l j h U v) k (classes W) ∈ theory M x
  rw [reader]
  ipra_derive [bound]
  exact tuple_small _ _ _ _ _ _ _ _ _ _ _ bound

#print axioms observed_iff_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
