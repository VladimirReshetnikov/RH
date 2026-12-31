import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationModel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationWeights
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifferenceChain
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # A shared label determines all multiplicities

If two rows agree at i and j and agreement survives right multiplication,
then k ↦ F(i k) and k ↦ G(j k) are the same list. Left multiplication
by i and by j each permutes the full interval of simultaneous ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes reindexes reindexes_model count_reindexed)
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {z : M.V} {F G : PTm 2} {q p d f y i j : PTm 1}

def orbitShift {n : ℕ} (i j u : PTm n) :=
  pairT (rightDifference i j u) u

theorem orbit_reindex (hq : le two q ∈ theory M z) (hp : le two p ∈ theory M z)
    (hi : lt i (total q p d f) ∈ theory M z) (hj : lt j (total q p d f) ∈ theory M z)
    (agree : ∀ k, lt k (total q p d f) ∈ theory M z →
      (inst2 F (move false q p d f i k) y ≐ inst2 G (move false q p d f j k) y) ∈ theory M z) :
    let N := total q p d f
    let w := orbitShift i j (args q p d f)
    (permutes (permutation true) (permutation false) N w ⋏
      reindexes F G (permutation true) N y y w) ∈ theory M z := by
  let u := args q p d f
  let w := orbitShift i j u
  have ha := ipra_fact [hq,hp,hi,hj] => rightDifference_lt hq hp hi hj
  have r : reindexes F G (permutation true) (total q p d f) y y w ∈ theory M z := by
    apply reindexes_model
    intro t ht
    let k := move true q p d f j t
    have hk := ipra_fact [hq,hp,hj,ht] => move_lt true hq hp hj ht
    ipra_derive [hq,hp,hi,hj,ht,ha,hk,e := agree k hk]
    have back := undo_move true hq hp hj ht
    have mul := (permutation_at false q p d f j k).eqTrans back
    have left : _ ⊢[PRAAx] inst2 (permutation true) t w ≐ move false q p d f i k :=
      (congrInst2 _ mul.eqSymm (.eqRefl w)).eqTrans ((permutation_mixed hq hp ha hj hk).eqTrans
        ((congrInst2 _ (.eqRefl k) (Common.congrPairT (rightDifference_read hq hp hi hj)
          (.eqRefl u))).eqTrans (permutation_at false q p d f i k)))
    exact (congrInst2 F left (.eqRefl y)).eqTrans (e.eqTrans (congrInst2 G back (.eqRefl y)))
  ipra_derive [hq,hp,ha,r]
  have p := permutes_ranks hq hp ha
  exact .andI (.andI p.andE₂.andE₁ (.andI p.andE₁
    (.andI p.andE₂.andE₂.andE₂ p.andE₂.andE₂.andE₁))) r

theorem orbit_counts_eq (hq : le two q ∈ theory M z) (hp : le two p ∈ theory M z)
    (law : ∀ a b k, lt a (total q p d f) ∈ theory M z → lt b (total q p d f) ∈ theory M z →
      lt k (total q p d f) ∈ theory M z → (inst2 F a y ≐ inst2 G b y) ∈ theory M z →
      (inst2 F (move false q p d f a k) y ≐ inst2 G (move false q p d f b k) y) ∈ theory M z)
    (hi : lt i (total q p d f) ∈ theory M z) (hj : lt j (total q p d f) ∈ theory M z)
    (hit : (inst2 F i y ≐ inst2 G j y) ∈ theory M z) (c : PTm 1) :
    (count F (total q p d f) y c ≐ count G (total q p d f) y c) ∈ theory M z := by
  have r := orbit_reindex (F := F) (G := G) (y := y) hq hp hi hj
    (fun k hk => law i j k hi hj hk hit)
  dsimp only at r
  ipra_derive [r]
  exact count_reindexed c r.andE₁ r.andE₂

#print axioms orbit_reindex
#print axioms orbit_counts_eq

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
