import IPRADerivations.Combinatorics.WeightedTests.MatrixRankRightDifference
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # Composition and reversal of right differences -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j k : PTm n}

theorem rightDifference_read (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 (permutation true) j (pairT (rightDifference i j u) u) ≐ i := by
  intro u
  exact (relativeIndex_at _ _ _).eqSymm.eqTrans
    (inverse_at _ _ _ _ _ (permutes_relative hq hp hj).andE₂.andE₂.andE₂ hi)

theorem rightDifference_chain (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (hk : Γ ⊢[PRAAx] lt k (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 (permutation false) (rightDifference i j u) (pairT (rightDifference j k u) u) ≐
      rightDifference i k u := by
  intro u
  have x := rightDifference_lt hq hp hj hk
  have y := rightDifference_lt hq hp hi hj
  have prod := range_at _ _ _ _ (permutes_ranks hq hp x).andE₁ y
  have e := (permutation_compose hq hp x y hk).eqTrans
    ((congrInst2 _ (rightDifference_read hq hp hj hk) (.eqRefl _)).eqTrans
      (rightDifference_read hq hp hi hj))
  exact (rightDifference_recover hq hp prod hk).eqSymm.eqTrans (congrInst2 _ e (.eqRefl _))

theorem rightDifference_self (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] rightDifference i i (args q p d f) ≐ zero := by
  have origin := total_pos d f hq hp
  have e := (congrInst2 (permutation true) (zero_product hq hp hi).eqSymm
    (.eqRefl (pairT zero (args q p d f)))).eqTrans
      (inverse_at _ _ _ _ _ (permutes_ranks hq hp origin).andE₂.andE₂.andE₁ hi)
  exact (congrInst2 _ e.eqSymm (.eqRefl _)).eqTrans (rightDifference_recover hq hp origin hi)

theorem rightDifference_inverse (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 (permutation false) (rightDifference j i u) (pairT (rightDifference i j u) u) ≐ zero :=
  (rightDifference_chain hq hp hj hi hj).eqTrans (rightDifference_self hq hp hj)

#print axioms rightDifference_chain
#print axioms rightDifference_inverse

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
