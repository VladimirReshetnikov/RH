import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionRows
import IPRADerivations.Foundations.BoundedInduction

/-! # A commuting matrix is determined by its last row

The preceding row is obtained by multiplying the current row
on the right by the companion. This reconstructs all rows by
bounded induction, even for repeated characteristic roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {m x i j d k P Q : PTm n}

private theorem previous (hi : Γ ⊢[PRAAx] lt (succ i) m) (hj : Γ ⊢[PRAAx] lt j m)
    (p : Γ ⊢[PRAAx] matEq (matMul P (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) P m m m) m m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul P (hornerCompanion F m x) m m m) (succ i) j)
      (cell P i j) :=
  rationalEq_trans (matEq_at p hi hj) (hornerCompanion_mul F x P hi hj)

theorem companion_previous_row (hi : Γ ⊢[PRAAx] lt (succ i) m)
    (p : Γ ⊢[PRAAx] matEq (matMul P (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) P m m m) m m)
    (q : Γ ⊢[PRAAx] matEq (matMul Q (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) Q m m m) m m)
    (row : Γ ⊢[PRAAx] matEqRow P Q m (succ i)) :
    Γ ⊢[PRAAx] matEqRow P Q m i := by
  unfold matEqRow
  ipra_enter [hj] with [hi,p,q,row] using [subst_cell,subst_matEqRow,subst_matEq,subst_matMul,
    subst_rationalEq,subst_hornerCompanion]
  exact rationalEq_trans (rationalEq_symm (previous hi hj p))
    (rationalEq_trans (rationalEq_of_eq (matMul_matching_rows _ hi hi hj row)) (previous hi hj q))

private theorem earlier (hd : Γ ⊢[PRAAx] lt d m) (hk : Γ ⊢[PRAAx] le k d)
    (p : Γ ⊢[PRAAx] matEq (matMul P (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) P m m m) m m)
    (q : Γ ⊢[PRAAx] matEq (matMul Q (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) Q m m m) m m)
    (row : Γ ⊢[PRAAx] matEqRow P Q m d) :
    Γ ⊢[PRAAx] matEqRow P Q m (monus d k) := by
  ipra_binduct_upto k using [subst_matEqRow,PTm.subst_monus]
  · ipra_rw [monus_zero] using [subst_matEqRow]
    exact row
  ipra_step [ih,hi] with [p,q,hk,hd] using [subst_matEqRow,subst_matEq,subst_matMul,
    subst_hornerCompanion,PTm.subst_monus]
  ipra_scope i _ _ shifting [d]
  have e := Common.monus_succ_of_lt (lt_of_lt_of_le hi hk)
  have b := lt_of_le_of_lt (Common.monus_le_self d' i) hd
  ipra_rw [e] at ih using [subst_matEqRow]
  exact companion_previous_row (le_congr (congrSucc e) (.eqRefl _) b) p q ih

theorem companion_eq_of_last_row (hm : Γ ⊢[PRAAx] m ≐ succ d)
    (p : Γ ⊢[PRAAx] matEq (matMul P (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) P m m m) m m)
    (q : Γ ⊢[PRAAx] matEq (matMul Q (hornerCompanion F m x) m m m)
      (matMul (hornerCompanion F m x) Q m m m) m m)
    (row : Γ ⊢[PRAAx] matEqRow P Q m d) :
    Γ ⊢[PRAAx] matEq P Q m m := by
  have hd : Γ ⊢[PRAAx] lt d m := le_congr (.eqRefl _) hm.eqSymm (le_refl _)
  unfold matEq
  ipra_enter [hi] with [hd,hm,p,q,row] using [subst_matEqRow,subst_matEq,subst_matMul,subst_hornerCompanion]
  ipra_scope i _ _ shifting [d]
  have h := Order.le_of_lt_succ (le_congr (.eqRefl _) hm hi)
  have u := earlier hd (Common.monus_le_self d' i) p q row
  ipra_rw [Common.monus_monus_of_le h] at u using [subst_matEqRow]
  exact u

#print axioms companion_previous_row
#print axioms companion_eq_of_last_row

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
