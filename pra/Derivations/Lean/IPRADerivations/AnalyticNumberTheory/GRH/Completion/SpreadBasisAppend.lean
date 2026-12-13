import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisPivots
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! Append an arbitrary family of auxiliary columns. Both blocks
are copied literally so bounds and integrality can be read from
the source columns, without estimating a change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup table_length table_row_length subst_table)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowElimination (shape)
open RationalArithmetic (select select_one select_zero subst_select)
open SpreadPivotPrefix (samePrefix sameRow subst_sameRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A B v m s : PTm n)

def appendBody : PTm 3 :=
  let p := var 2
  let m := fstT p
  select (Signum.sg (monus m (var 1)))
    (cell (sndT (sndT p)) (var 0) (monus (var 1) m))
    (cell (fstT (sndT p)) (var 0) (var 1))

def combined := table appendBody v (m+s) (pairT m (pairT A B))

ipra_subst combined [subst_table]

theorem combined_shape : Γ ⊢[PRAAx] shape (combined A B v m s) v (m+s) := by
  unfold combined
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hi] using [subst_table]
  exact table_row_length _ _ _ _ _ hi

theorem combined_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (m+s)) :
    Γ ⊢[PRAAx] cell (combined A B v m s) i j ≐
      select (Signum.sg (monus m j)) (cell B i (monus j m)) (cell A i j) := by
  refine (table_lookup appendBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [appendBody]

theorem first_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (combined A B v m s) i j ≐ cell A i j :=
  (combined_at A B v m s i j hi (lt_of_lt_of_le hj (le_add_right _ _))).eqTrans
    (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j m hj)))

theorem second_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (combined A B v m s) i (m+j) ≐ cell B i j := by
  refine (combined_at A B v m s i (m+j) hi (by ipra_le sl hj)).eqTrans ?_
  refine (select_zero _ _ _ ((Common.congrSg (monus_add m j)).eqTrans Signum.sg_zero)).eqTrans ?_
  ipra_rw [add_monus' j m] using [subst_cell]

theorem first_block : Γ ⊢[PRAAx] samePrefix A (combined A B v m s) v m := by
  unfold samePrefix sameRow
  ipra_enter [hi,hj] using [subst_combined,subst_cell]
  exact (first_at _ _ _ _ _ _ _ hi hj).eqSymm

#print axioms combined_shape
#print axioms combined_at
#print axioms first_at
#print axioms second_at
#print axioms first_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
