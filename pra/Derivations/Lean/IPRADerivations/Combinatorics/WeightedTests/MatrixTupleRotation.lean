import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleTransport

/-! # Cyclic rotation of products written as permutations of ranks -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f g h t v : PTm n} {c : PTm 2}

theorem permutation_assoc (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hh : Γ ⊢[PRAAx] lt h (total p d f))
    (ht : Γ ⊢[PRAAx] lt t (total p d f)) :
    let mul := fun a b => inst2 (permutation false) b (pairT a (args p d f))
    Γ ⊢[PRAAx] mul (mul g h) t ≐ mul g (mul h t) := by
  dsimp only
  ipra_rw* [permutation_at] using [subst_move,subst_inst2,subst_pairT]
  exact move_assoc hp hg hh ht

theorem rotate_product (hp : Γ ⊢[PRAAx] le two p)
    (rot : ∀ {i j : PTm n}, (Γ ⊢[PRAAx] lt i (total p d f)) → (Γ ⊢[PRAAx] lt j (total p d f)) →
      let mul := fun a b => inst2 (permutation false) b (pairT a (args p d f))
      Γ ⊢[PRAAx] inst2 c (mul i j) v ≐ inst2 c (mul j i) v)
    (hg : Γ ⊢[PRAAx] lt g (total p d f)) (hh : Γ ⊢[PRAAx] lt h (total p d f))
    (ht : Γ ⊢[PRAAx] lt t (total p d f)) :
    let mul := fun a b => inst2 (permutation false) b (pairT a (args p d f))
    Γ ⊢[PRAAx] inst2 c (mul g (mul h t)) v ≐ inst2 c (mul (mul t g) h) v := by
  have gh := range_at _ _ _ _ (permutes_ranks hp hg).andE₁ hh
  exact (congrInst2 c (permutation_assoc hp hg hh ht).eqSymm (.eqRefl v)).eqTrans
    ((rot gh ht).eqTrans (congrInst2 c (permutation_assoc hp ht hg hh).eqSymm (.eqRefl v)))

#print axioms permutation_assoc
#print axioms rotate_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
