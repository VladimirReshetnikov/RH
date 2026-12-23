import IPRADerivations.Algebra.PolynomialWords.PowerGridFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridEstimate

/-! Natural representatives for the coefficient table and the lifted vector coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
export LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
  (kernel evaluated kernel_at evaluated_at column_term row_term evaluate_columns)
alias read_row := LeanProofs.IPRA.Fubini.row_pt
alias read_column := LeanProofs.IPRA.Fubini.col_pt

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open VectorJet (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_term_at (f : PTm 2) (i x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (monomial f) i (pairT z x) ≐ inst2 f i x * pw z i :=
  LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid.monomial_value f x z i

def naturalTable (p k : PTm 1) (A : PTm 3) : PTm 3 :=
  residue (pw (inst1 p (var 2)) (inst1 k (var 2))) A

def projection (B : PTm 3) (l : PTm 1) : PTm 3 :=
  entry B (inst1 l (var 2))

def scaled (c l : PTm 1) (V : PTm 2) : PTm 2 :=
  inst1 c (var 1) * entry V (inst1 l (var 1))

theorem natural_at (p k : PTm 1) (A : PTm 3) (i j x : PTm n) :
    inst3 (naturalTable p k A) i j x =
      residue (pw (inst1 p x) (inst1 k x)) (inst3 A i j x) := by
  simp only [naturalTable,inst3,subst_residue,pw,subst_ap2,subst_inst1,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem projection_at (B : PTm 3) (l : PTm 1) (i j x : PTm n) :
    inst3 (projection B l) i j x = entry (inst3 B i j x) (inst1 l x) := by
  simp only [projection,inst3,subst_entry,subst_inst1,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem scaled_at (c l : PTm 1) (V : PTm 2) (i x : PTm n) :
    inst2 (scaled c l V) i x = inst1 c x * entry (inst2 V i x) (inst1 l x) := by
  simp only [scaled,inst2,PTm.subst_mul,subst_entry,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

#print axioms natural_at
#print axioms projection_at
#print axioms scaled_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
