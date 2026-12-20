import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelCovariance
import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposePolynomial

/-! Check the two action equations at term indices of a pointed arithmetic model. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rowsRealized (Ω : Set (Fm PTm 1)) (P : PTm 1) (R : PTm 2) (K : PTm 3) (J : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i a.words ∈ Ω → tupleFits a.Q a.base a.records i ∈ Ω →
    (entry P i ≐ RationalFiniteFubini.row (TerminalJetChain.second R K) i J (var 0)) ∈ Ω

def columnsRealized (Ω : Set (Fm PTm 1)) (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q N S V r) Z)
      j (slotTerms N S V r) (var 0) ≐
      multiply (normalize (ZT.ofNat c) one) (inst2 (a.schurPolynomial K f y) j (var 0))) ∈ Ω

theorem realized_rows (P : PTm 1) (R : PTm 2) (K : PTm 3) (J : PTm 1)
    (h : a.rowsRealized (theory M x) P R K J) :
    readsRow R K a.Q a.base a.records P J (var 0) ∈ theory M x := by
  unfold readsRow
  refine (bounded_test_iff M x _ ?_ a.words).mpr ?_
  · exact .imp (.all (Syn.shift a.Q) (.qf trivial)) (.qf trivial)
  simp only [Fm.subst_imp,Fm.subst_eq,subst_tupleFits,subst_entry,
    RationalFiniteFubini.subst_row,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

theorem realized_columns (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1)
    (h : a.columnsRealized (theory M x) N S V r K Z J c f y) :
    a.comparesColumns N S V r K Z J c f y ∈ theory M x :=
  RationalKernel.covariant_in_model h

#print axioms realized_rows
#print axioms realized_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
