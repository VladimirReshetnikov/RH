import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleClassMotion

/-! # Two-sided translates of a rational function on tuple ranks

In block x, read the ordinary translation table at row i⁻¹ x.
The entry at row i and column (x,y) is then the function at x⁻¹ i y. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args permutation permutation_at move subst_move move_lt motion)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra (cell_congr)
open RationalPermutationMatrix (selectRows subst_selectRows select_at)
open RationalProjectedEnergy (horizontal subst_horizontal horizontal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i x y j : PTm n}

private def relativeRow : PTm 2 :=
  inst2 (permutation true) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private def orbitBlock : PTm 2 :=
  selectRows relativeRow (fstT (var 1)) (pairT (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

def tupleOrbit (c : PTm 2) (p d f z : PTm n) :=
  let m := total p d f
  horizontal orbitBlock m m m (pairT m (pairT (args p d f) (tupleTable c p d f z)))

ipra_subst tupleOrbit [subst_horizontal,subst_total,subst_args,subst_tupleTable]

private theorem block_at (m u S x : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitBlock x (pairT m (pairT u S)) ≐
      selectRows relativeRow m (pairT x u) S := by
  ipra_eval! [orbitBlock,subst_selectRows,subst_pairT]

private theorem relative_at (p d f i x : PTm n) :
    Γ ⊢[PRAAx] inst2 relativeRow i (pairT x (args p d f)) ≐ move true p d f i x := by
  ipra_eval! [relativeRow,permutation,args,subst_inst2,subst_move,subst_pairT]

theorem tupleOrbit_packed (c : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hx : Γ ⊢[PRAAx] lt x (total p d f))
    (hy : Γ ⊢[PRAAx] lt y (total p d f)) :
    Γ ⊢[PRAAx] cell (tupleOrbit c p d f z) i (x*total p d f+y) ≐ inst2 c (motion p d f i x y) z := by
  unfold tupleOrbit
  ipra_rw [horizontal_at _ _ hx hi hy,block_at,select_at _ _ _ _ hi,relative_at] using [subst_cell]
  exact (translates_at _ _ _ _ (move_lt true hp hi hx) hy).eqTrans
    (congrInst2 _ (permutation_at true _ _ _ _ _) (.eqRefl _))

theorem tupleOrbit_at (c : PTm 2) (z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f*total p d f)) :
    let m := total p d f
    Γ ⊢[PRAAx] cell (tupleOrbit c p d f z) i j ≐ inst2 c (motion p d f i (quo j m) (rem j m)) z := by
  intro m
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)
  have a := div_mod_at (x := j) pos
  have eq := a.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  exact (cell_congr (.eqRefl _) (.eqRefl _) eq).eqTrans
    (tupleOrbit_packed c z hp hi (Division.quo_lt_of_lt_mul pos hj) a.andE₂)

#print axioms tupleOrbit_packed
#print axioms tupleOrbit_at

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
