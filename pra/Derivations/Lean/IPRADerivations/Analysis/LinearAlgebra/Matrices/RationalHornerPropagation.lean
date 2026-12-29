import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowPropagation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTransport

/-! # Propagating row agreement through polynomial evaluation

If left multiplication can lose at most t rows of agreement, i
Horner steps lose at most i times t rows. The argument also works
on arbitrary right factors, so it can be applied again to an outer
polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1090000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat scaleMat_eq_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y m t d i k : PTm n}

private theorem apply_step (F : PTm 2) (A X m y : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] matEq (matMul (scalarHorner F A m d y (succ i)) X m m m)
      (matAdd (scaleMat (inst2 F i y) X m m)
        (matMul A (matMul (scalarHorner F A m d y i) X m m m) m m m) m m) m m := by
  have u := scalarHorner_intertwines F y (Order.lt_succ_of_le hi |> le_of_lt)
    (matEq_refl (Γ := Γ) (matMul A A m m m) m m)
  ipra_rw [scalarHorner_succ F A m y hi] using [subst_matMul,subst_matEq]
  exact matEq_trans (matMul_add_left _ _ _ _ _ _) (matAdd_congr_matEq
    (matEq_symm (scaleMat_eq_mul_left _ _ _ _))
    (matEq_trans (matMul_congr_left X m m m u) (matMul_assoc _ _ _ _ _ _ _)))

theorem horner_rows (F : PTm 2) (y : PTm n) (hi : Γ ⊢[PRAAx] le i (succ d))
    (loss : Γ ⊢[PRAAx] propagatesRows A B m t)
    (r : Γ ⊢[PRAAx] rowsFrom X Y m k) :
    Γ ⊢[PRAAx] rowsFrom (matMul (scalarHorner F A m d y i) X m m m)
      (matMul (scalarHorner F B m d y i) Y m m m) m (k+i*t) := by
  ipra_binduct_upto i using [subst_rowsFrom,subst_matMul,subst_scalarHorner]
  · apply rowsFrom.of_matEq
    ipra_mat_expr [scalarHorner_zero F A m d y,scalarHorner_zero F B m d y]
  ipra_step [ih,hj] with [hi,loss,r] using [subst_propagatesRows,subst_rowsFrom,subst_matMul,
    subst_scalarHorner]
  ipra_scope j _ _ shifting [A,B,X,Y,m,k,t,y]
  have h := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  have e := propagatesRows.apply loss ih
  have s := rowsFrom.scale (inst2 F j y') (rowsFrom.weaken r
    (le_trans (le_add_right k' (j*t')) (le_add_right _ t')))
  ipra_rw [succ_mul,← add_assoc] using [subst_rowsFrom]
  exact rowsFrom.congr (rowsFrom.add s e) (apply_step F A' X' m' y' h)
    (matEq_symm (apply_step F B' Y' m' y' h))

theorem horner_propagates (F : PTm 2) (d y : PTm n)
    (loss : Γ ⊢[PRAAx] propagatesRows A B m t) :
    Γ ⊢[PRAAx] propagatesRows (scalarHorner F A m d y (succ d))
      (scalarHorner F B m d y (succ d)) m (succ d*t) := by
  dsimp only [propagatesRows]
  ipra_enter [r] with [loss] using [subst_propagatesRows,subst_rowsFrom,subst_matMul,subst_scalarHorner]
  exact horner_rows F _ (le_refl _) loss r

#print axioms horner_rows
#print axioms horner_propagates

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
