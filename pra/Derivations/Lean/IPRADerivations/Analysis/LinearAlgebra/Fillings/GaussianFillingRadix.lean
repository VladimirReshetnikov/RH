import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingTraceLabelCounts

/-! # A common radix for all marked fillings

Compiling the labels changes none of the column heights. The same
sum bounds the exponent of every variable in every filling. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramRadix

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingProductAction (selected_label_column_at)
open TerminalFillingDiagramRows (rowLabels label_height_at diagramPolynomials subst_diagramPolynomials diagram_polynomial_at)
open TerminalFillingProductAction (height subst_height selectedLabelColumn)
open TerminalFillingPolynomialProduct (column)
open TerminalFillingTraceLabelCounts (forwardHeightBody)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def originalHeightBody : PTm 2 := height (entry (var 1) (var 0))

/-- The degree budget from the actual original column heights. -/
def diagramDegree (D d : PTm k) : PTm k := ap2 (sumF originalHeightBody) d D

/-- Sum the heights read by the existing selected polynomial compiler. -/
def markingDegree (F d : PTm k) : PTm k := ap2 (sumF forwardHeightBody) d F

/-- Use the same original diagram radix for all its fillings. -/
def diagramRadix (D d : PTm k) : PTm k := succ (succ (diagramDegree D d))

ipra_subst diagramDegree [subst_ap2]
ipra_subst markingDegree [subst_ap2]
ipra_subst diagramRadix [subst_diagramDegree,ConciseIPRA.PTm.subst_succ]

theorem marked_column_height (D P d count i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i count) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] sndT (entry (entry (diagramPolynomials D P d count) i) j) ≐ height (entry D j) := by
  let A := rowLabels D (entry P i) d
  let c := entry A j
  have rows := diagram_polynomial_at D P d count i hi
  have read := (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr rows (.eqRefl j)).eqTrans
    (selected_label_column_at A d j hj)
  have sh : Γ ⊢[PRAAx] sndT (selectedLabelColumn c) ≐ height c := by
    unfold selectedLabelColumn column
    exact snd_pair _ _
  exact (congrSnd read).eqTrans (sh.eqTrans (label_height_at D (entry P i) d j hj))

theorem marked_degree_eq (D P d count i : PTm k) (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] markingDegree (entry (diagramPolynomials D P d count) i) d ≐ diagramDegree D d := by
  unfold markingDegree diagramDegree
  refine sum_congr_bounded forwardHeightBody originalHeightBody _ _ _ (.allI (.impI ?_))
  let j : PTm (k+1) := var 0
  let Δ := lt j (Syn.shift d) :: Γ.map Fm.shift
  have eq := marked_column_height (Γ := Δ) (Syn.shift D) (Syn.shift P) (Syn.shift d)
    (Syn.shift count) (Syn.shift i) j (Order.shift_lt hi).wk Prf.hyp0
  simpa only [Δ,j,forwardHeightBody,originalHeightBody,inst2,subst_height,subst_entry,subst_sndT,
    subst_diagramPolynomials,Syn.shift,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using eq

theorem diagram_radix_positive (D d : PTm k) : Γ ⊢[PRAAx] lt one (diagramRadix D d) :=
  Order.lt_succ_of_le (Order.succ_le_succ (zero_le (diagramDegree D d)))

theorem marked_degree_lt_radix (D P d count i : PTm k) (hi : Γ ⊢[PRAAx] lt i count) :
    Γ ⊢[PRAAx] lt (markingDegree (entry (diagramPolynomials D P d count) i) d) (diagramRadix D d) :=
  lt_congr (marked_degree_eq D P d count i hi).eqSymm (.eqRefl _)
    (Order.lt_succ_of_le (le_succ_self (diagramDegree D d)))

#print axioms marked_column_height
#print axioms marked_degree_eq
#print axioms diagram_radix_positive
#print axioms marked_degree_lt_radix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramRadix
