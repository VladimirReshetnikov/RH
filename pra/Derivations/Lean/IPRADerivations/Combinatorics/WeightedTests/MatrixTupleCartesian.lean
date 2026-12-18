import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation

/-! # The simultaneous action in product coordinates

The rank permutation intertwines every simultaneous translation
with the Cartesian product of its two translations. The formula
also applies to left division, as needed for regular kernels. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (cartesian cartesianData cartesian_block)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j a b g h : PTm n}

theorem leftRank_permutation (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let L := leftRank q p d f
    Γ ⊢[PRAAx] L (inst2 (permutation rev) h (pairT g (args q p d f))) ≐
      inst2 (Tuple.permutation rev) (L h) (pairT (L g) (Tuple.args q d f)) :=
  factor_permutation false rev hq hp hg hh

theorem rightRank_permutation (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let R := rightRank q p d f
    Γ ⊢[PRAAx] R (inst2 (permutation rev) h (pairT g (args q p d f))) ≐
      inst2 (Tuple.permutation rev) (R h) (pairT (R g) (Tuple.args p d f)) :=
  factor_permutation true rev hq hp hg hh

theorem permutation_pair (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (Tuple.total q d f)) (hb : Γ ⊢[PRAAx] lt b (Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p d f)) :
    let pair := pairRank q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 (permutation rev) (pair i j) (pairT (pair a b) u) ≐
      pair (inst2 (Tuple.permutation rev) i (pairT a (Tuple.args q d f)))
        (inst2 (Tuple.permutation rev) j (pairT b (Tuple.args p d f))) := by
  have hg := pairRank_lt hq hp ha hb
  have hh := pairRank_lt hq hp hi hj
  have lo := ranks_pair hq hp ha hb
  have hi' := ranks_pair hq hp hi hj
  have bound := range_at _ _ _ _ (permutation_range rev hq hp hg) hh
  refine (pair_ranks hq hp bound).eqSymm.eqTrans ?_
  ipra_rw [leftRank_permutation rev hq hp hg hh,rightRank_permutation rev hq hp hg hh,
    lo.andE₁,lo.andE₂,hi'.andE₁,hi'.andE₂] using [subst_pairRank,subst_inst2]

theorem toProduct_permutation (rev : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f))
    (hh : Γ ⊢[PRAAx] lt h (total q p d f)) :
    let u := args q p d f
    let T := Tuple.permutation rev
    let x := pairT (leftRank q p d f g) (Tuple.args q d f)
    let y := pairT (rightRank q p d f g) (Tuple.args p d f)
    Γ ⊢[PRAAx] inst2 toProduct (inst2 (permutation rev) h (pairT g u)) u ≐
      inst2 (cartesian T T) (inst2 toProduct h u) (cartesianData (Tuple.total p d f) x y) := by
  intro u T x y
  refine (toProduct_at _ _ _ _ _).eqTrans ?_
  refine (congrAdd (congrMul (leftRank_permutation rev hq hp hg hh) (.eqRefl _))
    (rightRank_permutation rev hq hp hg hh)).eqTrans ?_
  exact ((congrInst2 _ (toProduct_at _ _ _ _ _) (.eqRefl _)).eqTrans
    (cartesian_block T T _ x y (Tuple.total_pos d f hp) (rightRank_lt hp hh))).eqSymm

#print axioms permutation_pair
#print axioms toProduct_permutation

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
