import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWalkSteps

/-! Generate both Krylov recurrences. For the reverse rows
transpose the order of the dot product and count the steps
from the last row. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (args read_word columns reverseRows starts lastDual subst_starts subst_lastDual
  subst_columns subst_reverseRows subst_firstWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def forward (X : PTm 3) (B : PTm 1) := path (rowB X) B false
def backward (X : PTm 3) (B : PTm 1) := path (colB X) B true

theorem dot_swap (a b : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] dot a b N x y ≐ dot b a N y x := by
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi]
  ipra_rw [mixed_at,mixed_at]
  exact mul_comm _ _

theorem forward_columns (X : PTm 3) (B : PTm 1) (p N L x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] columns X (forward X B) p N L (args p N L x) := by
  unfold columns SpreadKrylov.rightStep
  ipra_enter [_ht,hi] with [hp] using [subst_args,subst_dot]
  exact path_step (rowB X) B false _ _ _ _ _ _ _ hp hi (.eqRefl _)

theorem backward_rows (X : PTm 3) (B : PTm 1) (p N L x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] reverseRows X (backward X B) p N L (args p N L x) := by
  unfold reverseRows SpreadKrylov.leftStep
  ipra_enter [ht,hi] with [hp] using [subst_args,subst_dot]
  ipra_rw [dot_swap]
  exact path_step (colB X) B true _ _ _ _ _ _ _ hp hi (Common.monus_succ_of_lt ht)

theorem forward_at (X : PTm 3) (B : PTm 1) (p N L x i : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] inst2 (forward X B) i (pairT zero z) ≐ digit p (inst1 B z) i := by
  intro z
  refine (path_at (rowB X) B false p N L x zero i).eqTrans ?_
  simp only [index,Bool.false_eq_true,ite_false]
  ipra_rw [walk_zero] using [subst_digit]

theorem backward_at (X : PTm 3) (B : PTm 1) (p N L x i : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] inst2 (backward X B) i (pairT L z) ≐ digit p (inst1 B z) i := by
  intro z
  refine (path_at (colB X) B true p N L x L i).eqTrans ?_
  simp only [index,ite_true]
  ipra_rw [monus_self,walk_zero] using [subst_digit,subst_walk]

#print axioms forward_columns
#print axioms backward_rows
#print axioms forward_at
#print axioms backward_at

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
