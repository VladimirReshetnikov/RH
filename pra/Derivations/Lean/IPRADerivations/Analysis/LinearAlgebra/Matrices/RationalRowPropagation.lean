import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFinalRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionRows

/-! # How left multiplication propagates agreement of rows

If X and Y agree from row k onward, compare AX and BY starting
at row k + d. For two Horner companions one row suffices, even
when their first rows have unrelated entries. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18400

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalMatrixHorner (hornerCompanion subst_hornerCompanion hornerCompanion_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y m k d : PTm n}

def propagatesRows (A B m d : PTm n) :=
  let X := fstT (sndT (var 0))
  let Y := sndT (sndT (var 0))
  let t := Syn.shift m
  Fm.all (rowsFrom X Y t (fstT (var 0)) ⟶
    rowsFrom (matMul (Syn.shift A) X t t t) (matMul (Syn.shift B) Y t t t) t
      (fstT (var 0) + Syn.shift d))

ipra_subst propagatesRows [Syn.shift_subst,Syn.subst_shift,subst_rowsFrom,subst_matMul,
  subst_fstT,subst_sndT]

theorem propagatesRows.apply (h : Γ ⊢[PRAAx] propagatesRows A B m d)
    (r : Γ ⊢[PRAAx] rowsFrom X Y m k) :
    Γ ⊢[PRAAx] rowsFrom (matMul A X m m m) (matMul B Y m m m) m (k+d) := by
  have inst (z : PTm n) :
      let P := fstT (sndT z)
      let Q := sndT (sndT z)
      Γ ⊢[PRAAx] rowsFrom P Q m (fstT z) ⟶
        rowsFrom (matMul A P m m m) (matMul B Q m m m) m (fstT z + d) := by
    ipra_elim h at z using [propagatesRows,subst_rowsFrom,subst_matMul,subst_fstT,subst_sndT]
  have s := inst (pairT k (pairT X Y))
  ipra_rw* [fst_pair,snd_pair] at s using [subst_rowsFrom,subst_matMul,subst_fstT,subst_sndT]
  exact s.impE r

private theorem companion_shift (F G : PTm 2) (x y : PTm n)
    (r : Γ ⊢[PRAAx] rowsFrom X Y m k) :
    Γ ⊢[PRAAx] rowsFrom (matMul (hornerCompanion F m x) X m m m)
      (matMul (hornerCompanion G m y) Y m m m) m (k+one) := by
  unfold rowsFrom
  ipra_enter [hi,hk] with [r] using [subst_rowsFrom,subst_matEqRow,subst_matMul,
    subst_hornerCompanion]
  ipra_scope i _ _ shifting [k]
  have low := le_congr ((add_succ k' zero).eqTrans (congrSucc (add_zero k'))) (.eqRefl _) hk
  have e := Common.pos_of_one_le (le_trans (Common.one_le_succ k') low)
  have h := Order.le_of_lt_succ (le_congr (.eqRefl _) e low)
  ipra_rw [e] at hi using [subst_lt]
  ipra_rw [e] using [subst_matEqRow]
  unfold matEqRow
  ipra_enter [hj] with [hi,h,r] using [subst_rowsFrom,PTm.subst_pred,subst_cell,subst_rationalEq,
    subst_matMul,subst_hornerCompanion]
  exact rationalEq_trans (hornerCompanion_mul F _ _ hi hj)
    (rationalEq_trans (rowsFrom.entryAt r (le_of_lt hi) h hj)
      (rationalEq_symm (hornerCompanion_mul G _ _ hi hj)))

theorem propagatesRows.companions (F G : PTm 2) (m x y : PTm n) :
    Γ ⊢[PRAAx] propagatesRows (hornerCompanion F m x) (hornerCompanion G m y) m one := by
  dsimp only [propagatesRows]
  ipra_enter [r] using [subst_rowsFrom,subst_matMul,subst_hornerCompanion]
  exact companion_shift F G _ _ r

#print axioms propagatesRows.apply
#print axioms propagatesRows.companions

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
