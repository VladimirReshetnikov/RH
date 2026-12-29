import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePathMatrices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountShift
import IPRADerivations.Core.PredecessorBounds

/-! # The normalized product relation for a finite system of line charts

Every forward neighbor is in range. The chosen line through each vertex
returns there, and a forward step followed by a return agrees with the
line destinations under the explicit shear. These conditions imply the
matrix identity T S = I + (p^t−1)e. Here S divides the return matrix by
p^(t−2) and e averages over the nonzero vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalDivision (reciprocal subst_reciprocal)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g r h : PTm 2} {p t i m x y z j k : PTm n}

def routesTo (r : PTm 2) (N m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (inst2 r (var 0) (Syn.shift x)) (Syn.shift m))

def linePaths (g r h : PTm 2) (p t i m x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lineValue g (Syn.shift p) (Syn.shift t) (Syn.shift i) (pairT (var 0) (Syn.shift y)) (var 0) ⋏
    routesTo r (pw (Syn.shift p) (Syn.shift t)) (Syn.shift m) (pairT (var 0) (Syn.shift x)) ⋏
    pathChart g r h (Syn.shift p) (Syn.shift t) (Syn.shift i)
      (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)) (Syn.shift z))

def lineMean (g : PTm 2) (p t m y : PTm n) :=
  scaleMat (reciprocal (natCode (pred (pw p t)))) (chartMatrix g p t m y) m m

def lineReturn (h : PTm 2) (p t i m z : PTm n) :=
  scaleMat (reciprocal (natCode (pw p (monus t two)))) (returnMatrix h p t i m z) m m

ipra_subst routesTo [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst linePaths [Syn.shift_subst,Syn.subst_shift,subst_lineValue,subst_routesTo,subst_pathChart]
ipra_subst lineMean [subst_scaleMat,subst_reciprocal,subst_natCode,subst_chartMatrix]
ipra_subst lineReturn [subst_scaleMat,subst_reciprocal,subst_natCode,subst_returnMatrix]

theorem linePaths_at (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lineValue g p t i (pairT j y) j ⋏ routesTo r (pw p t) m (pairT j x) ⋏
      pathChart g r h p t i (pairT j x) (pairT j y) z := by
  ipra_elim paths at j with [hj] using [linePaths,subst_lineValue,subst_routesTo,subst_pathChart]

theorem path_product_cell (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (matMul (forwardMatrix r p t i m x) (returnMatrix h p t i m z) m m m) j k ≐
      natCode (pw p (monus t two) * (eqb j k + chartCount g p t (pairT j y) k)) := by
  have q := linePaths_at paths hj
  exact (matMul_natural_dot hj hk (forwardMatrix_row _ _ _ _ _ hj) (returnMatrix_column _ _ _ _ _ hk)).eqTrans
    (natCode_congr (path_count_of_chart _ hp ht hi q.andE₁ q.andE₂.andE₁ q.andE₂.andE₂))

theorem path_product (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z) :
    Γ ⊢[PRAAx] matEq (matMul (forwardMatrix r p t i m x) (returnMatrix h p t i m z) m m m)
      (scaleMat (natCode (pw p (monus t two))) (matAdd (identityMat m) (chartMatrix g p t m y) m m) m m) m m := by
  unfold matEq matEqRow
  ipra_enter [hj,hk] with [hp,ht,hi,paths] using [Fermat.subst_prime,subst_linePaths,
    subst_rationalEq,subst_cell,subst_matMul,subst_forwardMatrix,subst_returnMatrix,
    subst_scaleMat,subst_natCode,subst_matAdd,subst_identityMat,subst_chartMatrix]
  exact natural_shift_cell hj hk (chartMatrix_at _ _ _ _ hj hk) (path_product_cell hp ht hi paths hj hk)

theorem line_mass_pos (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t) :
    Γ ⊢[PRAAx] le one (pred (pw p t)) :=
  Common.one_le_pred (le_trans hp (le_base_pw (le_trans Common.one_le_two ht)))

theorem line_shift (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z) :
    Γ ⊢[PRAAx] matEq (matMul (forwardMatrix r p t i m x) (lineReturn h p t i m z) m m m)
      (matAdd (identityMat m) (scaleMat (natCode (pred (pw p t))) (lineMean g p t m y) m m) m m) m m :=
  normalize_count_shift (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    (line_mass_pos hp.andE₁ ht) (path_product hp ht hi paths)

#print axioms linePaths_at
#print axioms path_product_cell
#print axioms path_product
#print axioms line_mass_pos
#print axioms line_shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
