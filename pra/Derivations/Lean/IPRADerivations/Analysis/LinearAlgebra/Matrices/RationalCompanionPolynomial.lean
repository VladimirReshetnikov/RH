import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionRead
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionUniqueness

/-! # Explicit polynomials for the commutant of a Horner companion

Take the coefficients in order from the last row of the commuting
matrix. Horner evaluation reproduces that row, and commutation
determines the rest. No division or search for coefficients occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m x P : PTm n} {G : PTm 2}

def companionCoefficients : PTm 2 :=
  cell (fstT (var 1)) (pred (sndT (var 1))) (var 0)

theorem companionCoefficients_at (P m j : PTm n) :
    Γ ⊢[PRAAx] inst2 companionCoefficients j (pairT P m) ≐ cell P (pred m) j := by
  ipra_eval! [companionCoefficients,subst_cell,PTm.subst_pred]

theorem scalarHorner_commutes (F : PTm 2) (A m d y : PTm n) :
    let H := scalarHorner F A m d y (succ d)
    Γ ⊢[PRAAx] matEq (matMul H A m m m) (matMul A H m m m) m m :=
  scalarHorner_intertwines F y (le_refl (succ d)) (matEq_refl (matMul A A m m m) m m)

theorem companion_polynomial (hm : Γ ⊢[PRAAx] le one m)
    (p : Γ ⊢[PRAAx] matEq (matMul P (hornerCompanion G m x) m m m)
      (matMul (hornerCompanion G m x) P m m m) m m) :
    Γ ⊢[PRAAx] matEq (scalarHorner companionCoefficients (hornerCompanion G m x) m
      (pred m) (pairT P m) (succ (pred m))) P m m := by
  have pos := Common.pos_of_one_le hm
  have hd := Common.pred_lt pos
  refine companion_eq_of_last_row pos (scalarHorner_commutes _ _ _ _ _) p ?_
  unfold matEqRow
  ipra_enter [hj] with [hd,pos] using [subst_cell,subst_rationalEq,subst_scalarHorner,
    subst_hornerCompanion,subst_pairT,PTm.subst_pred]
  have b := Order.le_of_lt_succ (le_congr (.eqRefl _) pos hj)
  exact rationalEq_trans (hornerCompanion_read _ _ _ _ hd b) (rationalEq_of_eq (companionCoefficients_at _ _ _))

#print axioms companionCoefficients_at
#print axioms scalarHorner_commutes
#print axioms companion_polynomial

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
