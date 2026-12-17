import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDivision

/-! # Detecting the identity in products and relative ranks -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j : PTm n}

theorem relative_self (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] inst2 (permutation true) i (pairT i (args q p d f)) ≐ zero :=
  (congrInst2 _ (permutation_zero hq hp hi).eqSymm (.eqRefl _)).eqTrans
    (inverse_at _ _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₂.andE₁ (total_pos d f hq hp))

theorem eq_of_relative_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (h : Γ ⊢[PRAAx] inst2 (permutation true) j (pairT i (args q p d f)) ≐ zero) :
    Γ ⊢[PRAAx] i ≐ j :=
  (permutation_zero hq hp hi).eqSymm.eqTrans
    ((congrInst2 _ h.eqSymm (.eqRefl _)).eqTrans
      (inverse_at _ _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₂.andE₂ hj))

theorem zero_product (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] inst2 (permutation false) i (pairT zero (args q p d f)) ≐ i :=
  (congrInst2 _ (.eqRefl _) (Common.congrPairT (relative_self hq hp hi).eqSymm (.eqRefl _))).eqTrans
    ((permutation_mixed hq hp hi hi hi).eqSymm.eqTrans
      (inverse_at _ _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₂.andE₁ hi))

theorem cyclic_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (h : Γ ⊢[PRAAx] inst2 (permutation false) j (pairT i (args q p d f)) ≐ zero) :
    Γ ⊢[PRAAx] inst2 (permutation false) i (pairT j (args q p d f)) ≐ zero := by
  let u := args q p d f
  have e : Γ ⊢[PRAAx] j ≐ inst2 (permutation true) zero (pairT i u) :=
    (inverse_at _ _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₂.andE₁ hj).eqSymm.eqTrans
      (congrInst2 _ h (.eqRefl _))
  refine (congrInst2 _ (.eqRefl _) (Common.congrPairT e (.eqRefl _))).eqTrans ?_
  refine (permutation_mixed hq hp hi (total_pos d f hq hp) hi).eqSymm.eqTrans ?_
  exact (congrInst2 _ (zero_product hq hp hi) (.eqRefl _)).eqTrans (relative_self hq hp hi)

#print axioms relative_self
#print axioms eq_of_relative_zero
#print axioms zero_product
#print axioms cyclic_zero

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
