import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftObservationTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSelectedRows

/-! # Testing each packet of a selected column

The coefficient and mass tests refer to the packet itself. Only
the response tests have a translate and a support index. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalLE)
open TerminalLiftTuple (small)
open TerminalRestrictedMass (size)
open TerminalRestrictedMetric (coefficients)

def rowTests (M : PRAModel) (x : M.V) (s : Family)
    (F A m l c b N G X r B y v k W J D I H P Q : PTm 1) :=
  ∀ j, lt j r ∈ theory M x → ∀ h, lt h c ∈ theory M x →
    let U := cell A h j
    coefficients U m l G ∈ theory M x ∧ rationalLE (size U m l X) B ∈ theory M x ∧
      s.testsAt M x F U m l j h b N G X y v k W J D I H P Q

theorem rows_iff_tests {M : PRAModel} {x : M.V} (s : Family)
    (F A m l c b N G X r B y v k W J D I H P Q : PTm 1) {R : PTm 2}
    (gen : Generated M x) (reader : s.program.radix = tupleReader R)
    (bound : small R v k (TerminalLiftKernel.Program.classes W) ∈ theory M x) :
    s.rows F A m l c b N G X r B y v k W J D I H P Q ∈ theory M x ↔
      s.rowTests M x F A m l c b N G X r B y v k W J D I H P Q := by
  unfold rows rowTests
  rw [all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_classes,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,mem_imp_iff]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [classes,all_iff gen]
  simp only [Fm.subst_imp,subst_lt,subst_atPacket,subst_cell,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,mem_imp_iff]
  refine forall_congr' fun h => forall_congr' fun _ => ?_
  unfold atPacket
  rw [mem_and_iff,mem_and_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact s.observed_iff_tests F (cell A h j) m l j h b N G X y v k W J D I H P Q gen reader bound

#print axioms rows_iff_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
