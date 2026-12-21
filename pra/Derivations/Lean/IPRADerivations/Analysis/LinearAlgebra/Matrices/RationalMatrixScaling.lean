import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Scaling a rational table

The parameter of the cell program pairs a scalar with a table.
Square dilation specializes rectangular scaling to equal dimensions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixScaling

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table)
open RationalArithmetic (multiply subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dilateBody : PTm 3 :=
  multiply (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

/-- Scale every cell `(i, j)` (`i < M`, `j < N`) of `A` by rational scalar `s`. -/
def scaleMat (s A M N : PTm n) : PTm n :=
  table dilateBody M N (pairT s A)

ipra_subst scaleMat [subst_table, subst_pairT]

theorem scaleMat_at (s A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (scaleMat s A M N) i j ≐ multiply s (cell A i j) := by
  ipra_table hi hj [dilateBody, subst_multiply, subst_cell]

def dilate (c U m : PTm n) := scaleMat c U m m
ipra_subst dilate [subst_scaleMat]

theorem dilate_entry (c U m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (dilate c U m) i j ≐ multiply c (cell U i j) :=
  scaleMat_at c U m m i j hi hj

#print axioms scaleMat_at

end LeanProofs.IPRA.Analysis.RationalMatrixScaling
