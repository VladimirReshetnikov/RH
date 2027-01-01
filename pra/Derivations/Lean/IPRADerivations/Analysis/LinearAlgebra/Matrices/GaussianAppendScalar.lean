import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFinalBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Foundations.IntervalBranch

/-! # Appending a scalar block to a square Gaussian matrix

The construction copies the old entries literally, including when their
codes are not canonical. It also works for the empty matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFinalBlock

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace (same row)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalHorner (qzero subst_qzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i j : PTm n}

private def appendBody : PTm 3 :=
  let m := fstT (var 2)
  let W := fstT (sndT (var 2))
  let s := sndT (sndT (var 2))
  below (var 0) m (below (var 1) m (cell W (var 0) (var 1)) qzero)
    (below (var 1) m qzero s)

def appendScalar (W s m : PTm n) := table appendBody (succ m) (succ m) (pairT m (pairT W s))

ipra_subst appendScalar [subst_table]

theorem appendScalar_at (W s : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m))
    (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (appendScalar W s m) i j ≐
      below i m (below j m (cell W i j) qzero) (below j m qzero s) := by
  ipra_table hi hj [appendBody,subst_below,subst_cell,subst_qzero]

theorem append_block (W s m : PTm n) :
    Γ ⊢[PRAAx] finalBlock (appendScalar W s m) W s m := by
  have last := Order.lt_succ_of_le (le_refl (Γ := Γ) m)
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact ipra_chain [appendScalar_at _ _ last last,of_le _ _ (le_refl _),of_le _ _ (le_refl _)]
  · ipra_enter [hj] with [last] using [subst_appendScalar,subst_cell,subst_qzero]
    exact ipra_chain [appendScalar_at _ _ last (Order.lt_succ_of_le (le_of_lt hj)),
      of_le _ _ (le_refl _),of_lt _ _ hj]
  · ipra_enter [hi] with [last] using [subst_appendScalar,subst_cell,subst_qzero]
    exact ipra_chain [appendScalar_at _ _ (Order.lt_succ_of_le (le_of_lt hi)) last,
      of_lt _ _ hi,of_le _ _ (le_refl _)]
  · unfold same row
    ipra_enter [hi,hj] using [subst_appendScalar,subst_cell]
    exact ipra_chain [appendScalar_at _ _ (Order.lt_succ_of_le (le_of_lt hi))
      (Order.lt_succ_of_le (le_of_lt hj)),of_lt _ _ hi,of_lt _ _ hj]

#print axioms subst_appendScalar
#print axioms appendScalar_at
#print axioms append_block

end LeanProofs.IPRA.Analysis.GaussianFinalBlock
