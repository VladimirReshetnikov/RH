import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeSimultaneous

/-! # Associativity of simultaneous multiplication

Recover the product at each slot and invoke matrix associativity,
first for tuples over one modulus and then for the pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a b c : PTm n}

namespace Tuple

theorem product_assoc (hq : Γ ⊢[PRAAx] le two q)
    (ha : Γ ⊢[PRAAx] valid q d f a) (hb : Γ ⊢[PRAAx] valid q d f b)
    (hc : Γ ⊢[PRAAx] valid q d f c) :
    Γ ⊢[PRAAx] translate false q d f (translate false q d f a b) c ≐
      translate false q d f a (translate false q d f b c) := by
  have pos := le_trans Common.one_le_two hq
  have l := translate_valid false hq (translate_valid false hq ha hb) hc
  have r := translate_valid false hq ha (translate_valid false hq hb hc)
  refine digit_ext (size_pos d pos) l.andE₁ r.andE₁ ?_
  ipra_enter [hj] with [hq,pos] using [subst_digit,subst_translate,subst_size]
  refine (translate_get false _ _ _ pos hj).eqTrans
    (Prf.eqTrans ?_ (translate_get false _ _ _ pos hj).eqSymm)
  refine (mul_congr _ _ (translate_get false _ _ _ pos hj) (.eqRefl _)).eqTrans ?_
  exact (mul_assoc _ _ _ _ hq).eqTrans
    (mul_congr _ _ (.eqRefl _) (translate_get false _ _ _ pos hj).eqSymm)

theorem product_congr (q d f : PTm n) {x y : PTm n}
    (hx : Γ ⊢[PRAAx] a ≐ x) (hy : Γ ⊢[PRAAx] b ≐ y) :
    Γ ⊢[PRAAx] translate false q d f a b ≐ translate false q d f x y := by
  ipra_rw [hx,hy] using [subst_translate]

end Tuple

namespace Simultaneous

theorem product_assoc (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) (hb : Γ ⊢[PRAAx] valid q p d f b)
    (hc : Γ ⊢[PRAAx] valid q p d f c) :
    Γ ⊢[PRAAx] translate false q p d f (translate false q p d f a b) c ≐
      translate false q p d f a (translate false q p d f b c) := by
  have l := translate_read false hp ha hb
  have r := translate_read false hp hb hc
  refine congrAdd (congrMul ?_ (.eqRefl _)) ?_
  · refine (Tuple.product_congr _ _ _ l.andE₁ (.eqRefl _)).eqTrans ?_
    exact (Tuple.product_assoc hq ha.andE₁ hb.andE₁ hc.andE₁).eqTrans
      (Tuple.product_congr _ _ _ (.eqRefl _) r.andE₁.eqSymm)
  · refine (Tuple.product_congr _ _ _ l.andE₂ (.eqRefl _)).eqTrans ?_
    exact (Tuple.product_assoc hp ha.andE₂ hb.andE₂ hc.andE₂).eqTrans
      (Tuple.product_congr _ _ _ (.eqRefl _) r.andE₂.eqSymm)

#print axioms product_assoc

end Simultaneous
end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
