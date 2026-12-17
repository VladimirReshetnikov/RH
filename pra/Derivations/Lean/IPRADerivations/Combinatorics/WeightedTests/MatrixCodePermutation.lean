import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeRanks
import IPRADerivations.Combinatorics.WeightedTests.MatrixRegularAction

/-! # Matrix translation satisfies the orbit permutation tests

Forward multiplication and the relative index act on exactly the
same interval of ranks, with the matrix parameters as payload. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b v i j g h : PTm n}

open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange inverseLaw subst_boundedRange)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes)

theorem permutation_range (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] boundedRange (permutation rev) (total q p d f) (pairT g (args q p d f)) := by
  unfold boundedRange
  ipra_enter [hh] with [hq,hp,hg] using [subst_total,subst_args,subst_inst2,subst_pairT]
  exact lt_congr (permutation_at _ _ _ _ _ _ _).eqSymm (.eqRefl _) (move_lt rev hq hp hg hh)

theorem permutation_inverse (rev : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] inverseLaw (permutation rev) (permutation (!rev)) (total q p d f)
      (pairT g (args q p d f)) := by
  unfold inverseLaw
  ipra_enter [hh] with [hq,hp,hg] using [subst_total,subst_args,subst_inst2,subst_pairT]
  refine (congrInst2 _ (permutation_at rev _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (permutation_at (!rev) _ _ _ _ _ _).eqTrans (undo_move rev hq hp hg hh)

theorem permutes_ranks (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] permutes (permutation false) (permutation true) (total q p d f)
      (pairT g (args q p d f)) :=
  .andI (permutation_range false hq hp hg) (.andI (permutation_range true hq hp hg)
    (.andI (permutation_inverse false hq hp hg) (permutation_inverse true hq hp hg)))

theorem relative_range (d f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Slots.relativeRange (permutation true) (total q p d f) (args q p d f) := by
  unfold Slots.relativeRange
  ipra_enter [hg] with [hq,hp] using [subst_boundedRange,subst_total,subst_args,subst_pairT]
  exact permutation_range true hq hp hg

#print axioms permutes_ranks
#print axioms relative_range

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
