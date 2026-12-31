import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRowTests

/-! # A common class table across the generator labels

Keep the precision, generator, filling and packet table available
to the matrix programs. The radix depends only on the last argument. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Foundations.FamilyComposition (atPoint small_at_point)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalGeneratorReference (sources)
open TerminalGeneratorSide (reference subst_reference)
open TerminalLiftTuple (small)
open TerminalRowGramMixedHadamard (auxiliaryColumns subst_auxiliaryColumns)
open TerminalTraceGram (Data)

def infoParameter : PTm 1 := sndT (sndT (var 0))

def labelReader (R : PTm 2) := tupleReader (atPoint R infoParameter)

theorem info_parameter {n : ℕ} {Γ : List (Fm PTm n)} (d : Data n) (A T v : PTm n) :
    Γ ⊢[PRAAx] inst1 infoParameter (info d A T v) ≐ v := by
  simp only [infoParameter,inst1,info,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_pair_simp

variable {M : PRAModel} {x : M.V}

def labelTests (M : PRAModel) (x : M.V) (s : Family) (d : Data 1)
    (A r T E B L y v k W J D I H P Q : PTm 1) :=
  sources d.generator A d.degree T E d.classes d.coordinates d.columns d.group d.support r ∈ theory M x ∧
  ∀ l, lt l d.degree ∈ theory M x →
    s.rowTests M x d.filling A d.degree l d.classes d.rows d.coordinates d.group d.support r
      B y (info d A T v) k W J D I H P Q ∧
    auxiliaryColumns one (reference d.filling A d.degree l d.classes d.rows d.coordinates
      d.columns d.group d.support r) (d.rows*d.classes) d.columns r zero L ∈ theory M x

theorem reads_iff_tests (s : Family) (d : Data 1) (A r T E B L y v k W J D I H P Q : PTm 1)
    {R : PTm 2} (gen : Generated M x) (reader : s.program.radix = labelReader R)
    (bound : small R v k (TerminalLiftKernel.Program.classes W) ∈ theory M x) :
    s.reads d A r T E B L y v k W J D I H P Q ∈ theory M x ↔
      s.labelTests M x d A r T E B L y v k W J D I H P Q := by
  have cap := ipra_fact [bound] => small_at_point R infoParameter (info_parameter d A T v) bound
  unfold reads labelTests labels
  rw [mem_and_iff,all_iff gen]
  simp only [Fm.subst_imp,Fm.subst_and,subst_lt,subst_rows,subst_auxiliaryColumns,subst_reference,
    PTm.subst_mul,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
    mem_imp_iff,mem_and_iff]
  refine and_congr_right fun _ => forall_congr' fun l => forall_congr' fun _ => ?_
  exact and_congr (s.rows_iff_tests d.filling A d.degree l d.classes d.rows d.coordinates d.group
    d.support r B y (info d A T v) k W J D I H P Q gen reader cap) Iff.rfl

#print axioms info_parameter
#print axioms reads_iff_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
