import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Test rectangular matrix equality on the standard columns -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k : PTm n}

def sameAction (A B m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    matEq (matMul (Syn.shift A) (stdCol (Syn.shift k) (var 0)) (Syn.shift m) (Syn.shift k) one)
      (matMul (Syn.shift B) (stdCol (Syn.shift k) (var 0)) (Syn.shift m) (Syn.shift k) one) (Syn.shift m) one)

ipra_subst sameAction [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_matMul,subst_stdCol]

theorem sameAction_cell {i j : PTm n} (act : Γ ⊢[PRAAx] sameAction A B m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) := by
  have eq : Γ ⊢[PRAAx] matEq (matMul A (stdCol k j) m k one)
      (matMul B (stdCol k j) m k one) m one := by
    ipra_elim act at j with [hj] using [sameAction,subst_matEq,subst_matMul,subst_stdCol]
  have cols := matEq_trans (matEq_symm (matMul_stdCol A m k j hj))
    (matEq_trans eq (matMul_stdCol B m k j hj))
  exact rationalEq_congr (colOfMat_at A j m i hi) (colOfMat_at B j m i hi)
    (matEq_at cols hi (le_refl one))

theorem matEq_of_action (act : Γ ⊢[PRAAx] sameAction A B m k) :
    Γ ⊢[PRAAx] matEq A B m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [act] using [subst_rationalEq,subst_cell,subst_sameAction]
  exact sameAction_cell act hi hj

#print axioms matEq_of_action

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
