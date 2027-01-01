import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramRows

/-! Validity of arbitrary lists of row selections in a filling diagram. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramGrid

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every marked filling uses rows from the fixed diagram. -/
def markedRowsValid (D P d count : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift count) ⟶
    diagramRowValid (Syn.shift D) (entry (Syn.shift P) (var 0)) (Syn.shift d))

ipra_subst markedRowsValid

theorem marked_rows_at (D P d count i : PTm n) (h : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (hi : Γ ⊢[PRAAx] lt i count) : Γ ⊢[PRAAx] diagramRowValid D (entry P i) d := by
  ipra_elim h at i with [hi] using [markedRowsValid,subst_diagramRowValid,subst_entry]

#print axioms subst_markedRowsValid
#print axioms marked_rows_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingDiagramGrid
