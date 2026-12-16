import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarDualForms

/-! # Compatibility of dual scalar actions and balanced forms with matrix equality -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L A J u h : PTm n}

private theorem adjoint_pick_congr {j : PTm n} (J : PTm n)
    (e : Γ ⊢[PRAAx] matEq K L u (u*h)) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (scalarAt (adjointTable K J u h) u h (stdCol h j))
      (scalarAt (adjointTable L J u h) u h (stdCol h j)) u u :=
  matEq_trans (adjointTable_pick K J u hj)
    (matEq_trans (transpose_congr_matEq
      (matMul_congr_left (inject u h (matMul J (stdCol h j) h h one)) u (u*h) u e))
      (matEq_symm (adjointTable_pick L J u hj)))

theorem adjointTable_congr (J : PTm n) (e : Γ ⊢[PRAAx] matEq K L u (u*h)) :
    Γ ⊢[PRAAx] matEq (adjointTable K J u h) (adjointTable L J u h) u (u*h) := by
  apply of_picks
  unfold onPicks
  ipra_enter [hj] with [e] using [subst_matEq,subst_matMul,subst_pick,subst_adjointTable]
  exact adjoint_pick_congr (Syn.shift J) e hj

theorem balanced_change (ok : Γ ⊢[PRAAx] balanced K J A u h)
    (e : Γ ⊢[PRAAx] matEq K L u (u*h)) : Γ ⊢[PRAAx] balanced L J A u h :=
  respectsRect_change ok (adjointTable_congr J e) e

#print axioms adjointTable_congr
#print axioms balanced_change

end LeanProofs.IPRA.Analysis.RationalSplitColumn
