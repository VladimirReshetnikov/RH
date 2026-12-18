import IPRADerivations.Combinatorics.WeightedTests.MatrixSampleCoordinates
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSubgroup
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport

/-! # Uniform cosets from two transitive patterns of fixed positions

Relative multiplication closes each factor separately. Applying it
to two right differences with a common origin gives the remaining
right difference, hence the equivalence laws for the coset test. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses (laws row common uniform)
open Tuple.Fixed (pattern subst_pattern filter params subst_params filter_zero filter_relative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y i j k : PTm n} {M : PTm 3}

theorem fixed_self (M : PTm 3) (x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] inst3 (relation (filter M)) i i
      (data q p d f (params q d f x) (params p d f y)) ≐ zero := by
  apply relate
  ipra_rw [rightDifference_self hq hp hi] using [subst_both]
  unfold both
  have u := ranks_zero d f hq hp
  ipra_rw [u.andE₁,u.andE₂] using [subst_inst2]
  exact .andI (filter_zero M _ _ _ hq) (filter_zero M _ _ _ hp)

theorem fixed_join (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] pattern M d x) (b : Γ ⊢[PRAAx] pattern M d y)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (hk : Γ ⊢[PRAAx] lt k (total q p d f))
    (l : Γ ⊢[PRAAx] inst3 (relation (filter M)) i k
      (data q p d f (params q d f x) (params p d f y)) ≐ zero)
    (r : Γ ⊢[PRAAx] inst3 (relation (filter M)) j k
      (data q p d f (params q d f x) (params p d f y)) ≐ zero) :
    Γ ⊢[PRAAx] inst3 (relation (filter M)) i j
      (data q p d f (params q d f x) (params p d f y)) ≐ zero := by
  have e := both_of_relation l
  have g := both_of_relation r
  have u := rightDifference_lt hq hp hj hk
  have v := rightDifference_lt hq hp hi hk
  apply relate
  ipra_rw [common_difference hq hp hi hj hk] using [subst_both]
  have lq := filter_relative hq (leftRank_lt hq u) (leftRank_lt hq v) a g.andE₁ e.andE₁
  have rp := filter_relative hp (rightRank_lt hp u) (rightRank_lt hp v) b g.andE₂ e.andE₂
  exact .andI (.impI (lq.wk.impE ((congrInst2 _ (factor_move false true hq hp u v)
    (.eqRefl _)).eqSymm.wk.eqTrans Prf.hyp0)))
    (.impI (rp.wk.impE ((congrInst2 _ (factor_move true true hq hp u v)
      (.eqRefl _)).eqSymm.wk.eqTrans Prf.hyp0)))

theorem fixed_uniform (f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] pattern M d x) (b : Γ ⊢[PRAAx] pattern M d y) :
    let K := filter M
    let s := params q d f x
    let t := params p d f y
    Γ ⊢[PRAAx] uniform (relation K) (place K) (slot K) (total q p d f)
      (length K q p d f s t) (data q p d f s t) := by
  dsimp only
  apply coset_uniform hq hp (size_pos d f hp (filter_zero _ _ _ _ hp))
  unfold laws row common
  ipra_enter [hi] with [hq,hp,a,b] using [subst_total,subst_pattern,subst_data,subst_params,subst_inst3]
  refine .andI (fixed_self _ _ _ hq hp hi) ?_
  ipra_enter [hj,hk,l,r] with [hq,hp,a,b,hi] using [subst_total,subst_pattern,subst_data,subst_params,subst_inst3]
  exact fixed_join hq hp a b hi hj hk l r

#print axioms fixed_self
#print axioms fixed_join
#print axioms fixed_uniform

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples
