import IPRADerivations.Core.InductTactics

/-! # Factoring bounded products with independent parameters

Pointwise factorizations can hold on the entire range or just on
an initial segment. Both rules allow zero entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply a pointwise factorization below `N` with three independent
parameters. None of the factors has to be positive. -/
theorem prod_mul_of {f g h : PTm 2} {x y z N : PTm n}
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y) * inst2 h (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ ap2 (prodF g) N y * ap2 (prodF h) N z := by
  ipra_induct_upto N
  · exact (prod_zero f x).eqTrans
      ((congrMul (prod_zero g y) (prod_zero h z)).eqTrans (one_mul _)).eqSymm
  · ipra_step [ih,hi]
    refine (prod_succ' f _ _).eqTrans ((congrMul ih (hp.allOpen.wk.wk.impE hi)).eqTrans
      (.eqTrans ?_ (congrMul (prod_succ' g _ _).eqSymm (prod_succ' h _ _).eqSymm)))
    simp only [Syn.shift]
    ipra_ring

/-- If the first `K` entries of a table acquire extra factors, the full
product acquires their product. The two tables agree from `K` onwards. -/
theorem prod_mul_prefix (f g b : PTm 2) (x y z K N : PTm n) (hk : Γ ⊢[PRAAx] le K N)
    (first : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y) * inst2 b (var 0) (Syn.shift z)))
    (rest : Γ ⊢[PRAAx] Fm.all
      (inst2 f (Syn.shift K + var 0) (Syn.shift x) ≐ inst2 g (Syn.shift K + var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (prodF f) N x ≐ ap2 (prodF g) N y * ap2 (prodF b) K z := by
  have front : Γ ⊢[PRAAx] ap2 (prodF f) K x ≐ ap2 (prodF g) K y * ap2 (prodF b) K z :=
    prod_mul_of first
  have back : Γ ⊢[PRAAx] ap2 (prodF (offB f)) (monus N K) (pairT K x) ≐
      ap2 (prodF (offB g)) (monus N K) (pairT K y) := by
    ipra_prod_congr [_hi] using [subst_pairT]
    exact (inst2_offB_pair f _ _ _).eqTrans
      (rest.allOpen.wk.eqTrans (inst2_offB_pair g _ _ _).eqSymm)
  refine (prod_split_of_le f hk).eqTrans ((congrMul front back).eqTrans
    (.eqTrans ?_ (congrMul (prod_split_of_le g hk).eqSymm (.eqRefl _))))
  ipra_ring

#print axioms prod_mul_of
#print axioms prod_mul_prefix

end LeanProofs.IPRA
