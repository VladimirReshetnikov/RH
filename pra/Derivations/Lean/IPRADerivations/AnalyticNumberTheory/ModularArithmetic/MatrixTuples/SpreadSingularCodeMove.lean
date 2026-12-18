import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselMultiply
import IPRADerivations.Combinatorics.WeightedTests.MatrixTuplePermutation

/-! # Transporting left multiplication through the change of enumeration

A left translation of a coded tuple and its inverse become the
two programs used in the Bessel estimates on the survivor list. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadSplit (parameters run)
open SpreadSplit.Bessel (multiplyLeft undoLeft multiply_program undo_left_program)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i j : PTm n}

theorem toGroup_multiply (h : Γ ⊢[PRAAx] field p d)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] toGroup p d f (Tuple.move false p d f i j) ≐
      inst2 multiplyLeft (toGroup p d f j) (pairT (toGroup p d f i) (parameters p d f)) := by
  have hp := h.andE₁
  have hd := h.andE₂.andE₁
  refine Prf.eqTrans ?_ (run _ _ _ _ _ _ _ _ (multiply_program _ _ _ _)).eqSymm
  refine rank_congr _ _ _ ((Tuple.code_move false hp hi hj).eqTrans
    ((code_product hp hd (Tuple.code_valid hi) (Tuple.code_valid hj)).eqTrans ?_))
  exact ((right_identity _ _ _ _ hp hd (product_lt _ _ _ _ _ hp hd)).eqTrans
    (product_congr _ _ _ (toGroup_read h hi).andE₂ (toGroup_read h hj).andE₂)).eqSymm

theorem toGroup_relative (h : Γ ⊢[PRAAx] field p d)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] toGroup p d f (Tuple.move true p d f i j) ≐
      inst2 undoLeft (toGroup p d f j) (pairT (toGroup p d f i) (parameters p d f)) := by
  have hp := h.andE₁
  have hd := h.andE₂.andE₁
  refine Prf.eqTrans ?_ (run _ _ _ _ _ _ _ _ (undo_left_program _ _ _ _)).eqSymm
  refine rank_congr _ _ _ ((Tuple.code_move true hp hi hj).eqTrans
    ((code_relative h (Tuple.code_valid hi) (Tuple.code_valid hj)).eqTrans ?_))
  refine Prf.eqSymm ((right_identity _ _ _ _ hp hd (product_lt _ _ _ _ _ hp hd)).eqTrans
    (product_congr _ _ _ ?_ (toGroup_read h hj).andE₂))
  ipra_rw [(toGroup_read h hi).andE₂] using [subst_reciprocal]

theorem toGroup_permutation (rev : Bool) (h : Γ ⊢[PRAAx] field p d)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    Γ ⊢[PRAAx] toGroup p d f (inst2 (Tuple.permutation rev) j (pairT i (Tuple.args p d f))) ≐
      inst2 (if rev then undoLeft else multiplyLeft) (toGroup p d f j)
        (pairT (toGroup p d f i) (parameters p d f)) := by
  ipra_rw [Tuple.permutation_at rev] using [subst_toGroup]
  cases rev
  · exact toGroup_multiply h hi hj
  · exact toGroup_relative h hi hj

#print axioms toGroup_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
