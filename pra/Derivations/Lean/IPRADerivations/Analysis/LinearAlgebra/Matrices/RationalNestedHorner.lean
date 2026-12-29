import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerPropagation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionPolynomial

/-! # The last row of two successive polynomial evaluations

The last row of a sufficiently large companion gives the same
answer for every choice of its first row. An inner step can
lose one row of agreement. Each outer step can lose at most the
number of inner steps. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r : PTm n}

def nestedHorner (F G : PTm 2) (A m d y e z : PTm n) :=
  scalarHorner F (scalarHorner G A m e z (succ e)) m d y (succ d)

def nestingBound (d e : PTm n) := succ d * succ e

ipra_subst nestedHorner [subst_scalarHorner]
ipra_subst nestingBound

theorem nestedHorner_commutes (F G : PTm 2) (A m d y e z : PTm n) :
    let H := nestedHorner F G A m d y e z
    Γ ⊢[PRAAx] matEq (matMul H A m m m) (matMul A H m m m) m m :=
  scalarHorner_intertwines F y (le_refl (succ d)) (scalarHorner_commutes G A m e z)

theorem nestedHorner_rows (F G P Q : PTm 2) (d y e z u v m : PTm n) :
    let A := hornerCompanion P m u
    let B := hornerCompanion Q m v
    Γ ⊢[PRAAx] rowsFrom (nestedHorner F G A m d y e z)
      (nestedHorner F G B m d y e z) m (nestingBound d e) := by
  have g := horner_propagates G e z (propagatesRows.companions (Γ := Γ) P Q m u v)
  have f := horner_propagates F d y g
  have base := rowsFrom.of_matEq zero (matEq_refl (Γ := Γ) (identityMat m) m m)
  have h := propagatesRows.apply f base
  have eq : Γ ⊢[PRAAx] zero + succ d * (succ e * one) ≐ nestingBound d e :=
    (zero_add _).eqTrans (congrMul (.eqRefl _) (Common.mul_one_right _))
  have low := le_congr (.eqRefl _) eq (le_refl _)
  exact rowsFrom.congr (rowsFrom.weaken h low) (matEq_symm (matMul_id_right _ _ _)) (matMul_id_right _ _ _)

private theorem reproduce (P : PTm 2) (u : PTm n) {U V : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ succ r) (row : Γ ⊢[PRAAx] matEqRow U V m r) :
    Γ ⊢[PRAAx] matEqRow (scalarHorner companionCoefficients (hornerCompanion P m u) m r
      (pairT U m) (succ r)) V m r := by
  have hr : Γ ⊢[PRAAx] lt r m := le_congr (.eqRefl _) hm.eqSymm (le_refl _)
  have p := (congrPred hm).eqTrans (pred_succ r)
  unfold matEqRow
  ipra_enter [hj] with [hr,hm,p] using [subst_cell,subst_rationalEq,
    subst_scalarHorner,subst_hornerCompanion,subst_pairT,PTm.subst_pred]
  have low := Order.le_of_lt_succ (le_congr (.eqRefl _) hm hj)
  refine rationalEq_trans (hornerCompanion_read companionCoefficients P _ _ hr low) ?_
  exact rationalEq_trans (RationalDivision.rationalEq_of_eq ((companionCoefficients_at _ _ _).eqTrans
    (cell_congr (.eqRefl _) p (.eqRefl _)))) (row.allOpen.wk.impE hj)

theorem nestedHorner_of_companion (F G P Q : PTm 2) (d y e z u v : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ r) (h : Γ ⊢[PRAAx] le (nestingBound d e) r) :
    let A := hornerCompanion P m u
    let B := hornerCompanion Q m v
    Γ ⊢[PRAAx] matEq (scalarHorner companionCoefficients A m r
      (pairT (nestedHorner F G B m d y e z) m) (succ r)) (nestedHorner F G A m d y e z) m m := by
  dsimp only
  have hr : Γ ⊢[PRAAx] lt r m := le_congr (.eqRefl _) hm.eqSymm (le_refl _)
  have row := rowsFrom.row (nestedHorner_rows F G Q P d y e z v u m) hr h
  exact companion_eq_of_last_row hm
    (scalarHorner_commutes companionCoefficients (hornerCompanion P m u) m r
      (pairT (nestedHorner F G (hornerCompanion Q m v) m d y e z) m))
    (nestedHorner_commutes F G (hornerCompanion P m u) m d y e z) (reproduce P u hm row)

#print axioms nestedHorner_commutes
#print axioms nestedHorner_rows
#print axioms nestedHorner_of_companion

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
