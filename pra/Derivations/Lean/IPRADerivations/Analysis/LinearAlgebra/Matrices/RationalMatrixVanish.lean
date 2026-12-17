import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit

/-! # Proving that all rows of a matrix family vanish

Matrix equality is stable under double negation, entry by entry.
Thus an argument that rules out nonzero contributions suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (left rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat matAdd_zero_left matAdd_congr_matEq)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B s m : PTm n}

private theorem entry {i j : PTm n} (h : Γ ⊢[PRAAx] neg (neg (matEq A B s m)))
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell B i j) := by
  ipra_rcases eq_or_ne (left (cell A i j) (cell B i j)) (left (cell B i j) (cell A i j))
    as ok | bad with [h,hi,hj]
  · exact ok
  exact .botE _ (h.impE (.impI (bad.wk.impE (matEq_at Prf.hyp0 hi.wk hj.wk))))

theorem RationalMatrixAlgebra.matEq_of_double_neg (h : Γ ⊢[PRAAx] neg (neg (matEq A B s m))) :
    Γ ⊢[PRAAx] matEq A B s m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [neg,subst_matEq,subst_rationalEq,subst_cell]
  exact entry h hi hj

namespace RationalMatrixFamilies

variable {F : PTm 2} {N x : PTm n}

def vanishes (F : PTm 2) (N x s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 F (var 0) (Syn.shift x)) (zeroMat (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

ipra_subst vanishes [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_zeroMat]

theorem vanishes_at {j : PTm n} (h : Γ ⊢[PRAAx] vanishes F N x s)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (inst2 F j x) (zeroMat s s) s s := by
  ipra_elim h at j with [hj] using [vanishes,subst_matEq,subst_zeroMat]

private theorem prefix_vanishes (h : Γ ⊢[PRAAx] vanishes F N x s) (k : PTm n) :
    Γ ⊢[PRAAx] le k N ⟶ matEq (matSum F k x s) (zeroMat s s) s s := by
  ipra_binduct k using [subst_matEq,subst_matSum,subst_zeroMat]
  · exact .impI (matSum_zero _ _ _)
  · ipra_step [ih] with [h] using [subst_vanishes,subst_matEq,subst_matSum,subst_zeroMat]
    ipra_enter [hj] with [ih,h]
    exact matEq_trans (matSum_succ _ _ _ _) (matEq_trans
      (matAdd_congr_matEq (ih.impE (le_of_lt hj)) (vanishes_at h hj)) (matAdd_zero_left _ _ _))

theorem sum_vanishes (h : Γ ⊢[PRAAx] vanishes F N x s) :
    Γ ⊢[PRAAx] matEq (matSum F N x s) (zeroMat s s) s s :=
  (prefix_vanishes h N).impE (le_refl _)

#print axioms matEq_of_double_neg
#print axioms sum_vanishes

end RationalMatrixFamilies
end LeanProofs.IPRA.Analysis
