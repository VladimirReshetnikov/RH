import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceGram

/-! # Transport of the corrected determinant

It suffices to identify the two coefficient tables, the relation
and the scalar corrections. No invertibility or rank assumption is
needed to identify the multiplication matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalThetaRows (polynomials width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalCorrectedGram.Data

theorem matrix_eq (a b : TerminalCorrectedGram.Data n) (r : PTm n)
    (deg : a.degree = b.degree) (rows : a.rowCount = b.rowCount)
    (cols : a.columnCount = b.columnCount) (entries : a.entryDegree = b.entryDegree)
    (hf : Γ ⊢[PRAAx] a.modulus ≐ b.modulus)
    (hl : Γ ⊢[PRAAx] a.left ≐ b.left) (hr : Γ ⊢[PRAAx] a.right ≐ b.right)
    (hg : Γ ⊢[PRAAx] a.gamma ≐ b.gamma) (hv : Γ ⊢[PRAAx] a.volume ≐ b.volume) :
    Γ ⊢[PRAAx] a.A r ≐ b.A r := by
  unfold A H auxiliary D pairing F G Z
  rw [deg,rows,cols,entries]
  ipra_rw [hf,hl,hr,hg,hv]

theorem determinant_eq (a b : TerminalCorrectedGram.Data n) (r : PTm n)
    (deg : a.degree = b.degree) (mat : Γ ⊢[PRAAx] a.A r ≐ b.A r) :
    Γ ⊢[PRAAx] a.q r ≐ b.q r := by
  unfold q
  rw [deg]
  ipra_congr_app determinant [mat, .eqRefl b.degree]

#print axioms matrix_eq
#print axioms determinant_eq

end TerminalCorrectedGram.Data

namespace TerminalTraceGram.Data

variable (a : TerminalTraceGram.Data n)

def fixedColumns (P : PTm n) :=
  polynomials a.filling P (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support

theorem block_of_packets (R r P : PTm n) (e : Γ ⊢[PRAAx] a.packets R r ≐ P) :
    Γ ⊢[PRAAx] a.block R r ≐ a.fixedColumns P := by
  unfold block fixedColumns
  ipra_rw [e]

#print axioms block_of_packets

end TerminalTraceGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
