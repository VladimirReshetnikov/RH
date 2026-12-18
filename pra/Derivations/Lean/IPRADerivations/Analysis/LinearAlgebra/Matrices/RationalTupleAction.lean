import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleTranslates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationComposition
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleRankProduct

/-! # Regular action on one tuple factor

Use the same regular matrices as the translate table, with one row
and one column for every retained rank. They commute with every table
of translates, even when its coefficient function is not central. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args permutation permutes_ranks permutation_compose relative_translate)
open GaussianRationalPermutationSum (range_at)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq_symm subst_matEq subst_matMul)
open RationalPermutationMatrix (matrix subst_matrix composes invariantRect invariantRectRow inverse_intertwines)
open RationalProjectedEnergy (leftAction subst_leftAt preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f g h : PTm n}

def tupleAction : PTm 2 :=
  matrix (permutation true) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

theorem tuple_action_at (m u g : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleAction g (pairT m u) ≐ matrix (permutation true) m (pairT g u) := by
  ipra_eval [tupleAction,subst_matrix]

theorem tuple_compose (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hh : Γ ⊢[PRAAx] lt h (total p d f)) :
    let u := args p d f
    let k := inst2 (permutation false) h (pairT g u)
    let inv := permutation true
    Γ ⊢[PRAAx] composes inv inv inv (total p d f) (pairT g u) (pairT h u) (pairT k u) := by
  dsimp only [composes]
  ipra_enter [hi] with [hp,hg,hh] using [subst_total,subst_args,subst_inst2,subst_pairT]
  exact permutation_compose hp hg hh hi

theorem tuple_action (d f : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let m := total p d f
    let u := args p d f
    Γ ⊢[PRAAx] leftAction tupleAction (permutation false) (permutation true) m m (pairT m u) u := by
  dsimp only [leftAction]
  ipra_enter [hg] with [hp] using [subst_leftAt,subst_total,subst_args,subst_pairT]
  refine .andI (permutes_ranks hp hg) ?_
  ipra_enter [hh] with [hp,hg] using [subst_matEq,subst_matMul,subst_inst2,
    subst_total,subst_args,subst_pairT]
  ipra_rw* [tuple_action_at] using [subst_matEq,subst_matMul]
  exact RationalPermutationMatrix.product (permutes_ranks hp hg).andE₂.andE₁ (tuple_compose hp hg hh)

theorem tuple_invariant (c : PTm 2) (v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) :
    let m := total p d f
    let u := pairT g (args p d f)
    let mul := permutation false
    Γ ⊢[PRAAx] invariantRect mul mul (tupleTable c p d f v) m m u u := by
  dsimp only [invariantRect,invariantRectRow]
  ipra_enter [hi,hj] with [hp,hg] using [subst_rationalEq,subst_cell,subst_tupleTable,
    subst_inst2,subst_pairT,subst_total,subst_args]
  have perm := (permutes_ranks hp hg).andE₁
  refine rationalEq_of_eq ((translates_at _ _ _ _ (range_at _ _ _ _ perm hi)
    (range_at _ _ _ _ perm hj)).eqTrans ?_)
  exact (congrInst2 c (relative_translate hp hg hi hj) (.eqRefl _)).eqTrans
    (translates_at _ _ _ _ hi hj).eqSymm

theorem tuple_preserves (c : PTm 2) (d f v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let m := total p d f
    Γ ⊢[PRAAx] preserves tupleAction (tupleTable c p d f v) m m (pairT m (args p d f)) := by
  dsimp only [preserves]
  ipra_enter [hg] with [hp] using [subst_matEq,subst_matMul,subst_inst2,subst_tupleTable,
    subst_total,subst_args,subst_pairT]
  ipra_rw [tuple_action_at] using [subst_matEq,subst_matMul]
  have perm := permutes_ranks hp hg
  exact matEq_symm (inverse_intertwines perm perm (tuple_invariant c _ hp hg))

#print axioms tuple_action
#print axioms tuple_preserves

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
