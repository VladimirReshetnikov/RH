import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationFibers
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankRightTranslation

/-! # Uniform fibers on simultaneous matrix ranks

When equality of labels survives every right multiplication, all
attained labels occur equally often. To compare i and j, translate
by i⁻¹j and apply the same hypothesis to the inverse translation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.RationalPermutationSum (respectsFibers count_fiber_image)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count subst_count)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {z : M.V} {F : PTm 2} {q p d f y i j : PTm 1}

theorem count_uniform_right (hq : le two q ∈ theory M z) (hp : le two p ∈ theory M z)
    (law : ∀ a b k, lt a (total q p d f) ∈ theory M z → lt b (total q p d f) ∈ theory M z →
      lt k (total q p d f) ∈ theory M z → (inst2 F a y ≐ inst2 F b y) ∈ theory M z →
      (inst2 F (move false q p d f a k) y ≐ inst2 F (move false q p d f b k) y) ∈ theory M z)
    (hi : lt i (total q p d f) ∈ theory M z) (hj : lt j (total q p d f) ∈ theory M z) :
    (count F (total q p d f) y (inst2 F i y) ≐
      count F (total q p d f) y (inst2 F j y)) ∈ theory M z := by
  let k := move true q p d f i j
  have hk := ipra_fact [hq,hp,hi,hj] => move_lt true hq hp hi hj
  have perm := ipra_fact [hq,hp,hk] => permutes_right hq hp hk
  have fwd : respectsFibers M z F (rightIndex false) (total q p d f) y
      (pairT k (args q p d f)) := by
    intro a b ha hb e
    ipra_derive [h := law a b k ha hb hk e]
    exact (congrInst2 F (rightIndex_at q p d f a k) (.eqRefl y)).eqTrans
      (h.eqTrans (congrInst2 F (rightIndex_at q p d f b k) (.eqRefl y)).eqSymm)
  have back : respectsFibers M z F (rightIndex true) (total q p d f) y
      (pairT k (args q p d f)) := by
    intro a b ha hb e
    have inv := ipra_fact [hq,hp,hk] => move_lt true hq hp hk (total_pos d f hq hp)
    ipra_derive [h := law a b _ ha hb inv e]
    exact (congrInst2 F (rightIndex_back q p d f a k) (.eqRefl y)).eqTrans
      (h.eqTrans (congrInst2 F (rightIndex_back q p d f b k) (.eqRefl y)).eqSymm)
  ipra_derive [hq,hp,hi,hj,c := count_fiber_image perm fwd back hi]
  have e := (rightIndex_at q p d f i k).eqTrans (undo_move true hq hp hi hj)
  ipra_rw [e] at c using [subst_count,subst_inst2]
  exact c

#print axioms count_uniform_right

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
