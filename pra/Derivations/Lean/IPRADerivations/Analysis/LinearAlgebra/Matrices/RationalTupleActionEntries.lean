import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction

/-! # Entries of a rectangular matrix after tuple translation

Multiplication by a regular action on the left reads one translated
row. Two successive actions undo the translations in row order. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 17700

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total args move move_lt permutation_at permutes_ranks)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (matMul subst_matMul cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i g h j k : PTm n}

theorem tuple_action_mul_at (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hj : Γ ⊢[PRAAx] lt j k) :
    let m := total p d f
    let G := inst2 tupleAction g (pairT m (args p d f))
    Γ ⊢[PRAAx] rationalEq (cell (matMul G X m m k) i j) (cell X (move true p d f g i) j) := by
  dsimp only
  ipra_rw [tuple_action_at] using [subst_rationalEq,subst_cell,subst_matMul]
  exact rationalEq_trans (RationalPermutationMatrix.mul_at X (permutes_ranks hp hg).andE₂.andE₁ hi hj)
    (rationalEq_of_eq (cell_congr (.eqRefl _) (permutation_at true _ _ _ _ _) (.eqRefl _)))

theorem tuple_actions_mul_at (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hh : Γ ⊢[PRAAx] lt h (total p d f))
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j k) :
    let m := total p d f
    let G := inst2 tupleAction g (pairT m (args p d f))
    let H := inst2 tupleAction h (pairT m (args p d f))
    Γ ⊢[PRAAx] rationalEq (cell (matMul G (matMul H X m m k) m m k) i j)
      (cell X (move true p d f h (move true p d f g i)) j) :=
  rationalEq_trans (tuple_action_mul_at _ hp hg hi hj)
    (tuple_action_mul_at X hp hh (move_lt true hp hg hi) hj)

#print axioms tuple_action_mul_at
#print axioms tuple_actions_mul_at

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
