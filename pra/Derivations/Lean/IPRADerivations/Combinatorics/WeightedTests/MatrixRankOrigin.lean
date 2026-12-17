import IPRADerivations.Combinatorics.WeightedTests.MatrixRankAssociativity

/-! # Translation takes the origin to the translating rank

The identity tuple is first in the filtered enumeration. Multiplying
it on the left by any retained rank recovers that rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f a g : PTm n}

namespace Tuple

theorem product_origin (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] valid q d f a) :
    Γ ⊢[PRAAx] translate false q d f a (origin q d f) ≐ a := by
  have pos := le_trans Common.one_le_two hq
  have prod := translate_valid false hq ha (origin_valid d f hq)
  refine digit_ext (size_pos d pos) prod.andE₁ ha.andE₁ ?_
  ipra_enter [hj] with [hq,pos,ha] using [subst_digit,subst_translate,subst_size,subst_origin,subst_valid]
  refine (translate_get false _ _ _ pos hj).eqTrans ?_
  exact (mul_congr _ _ (.eqRefl _) (origin_get _ hq hj)).eqTrans
    (mul_identity hq (get_unit ha hj).andE₁)

end Tuple

namespace Simultaneous

theorem product_origin (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] valid q p d f a) :
    Γ ⊢[PRAAx] translate false q p d f a (origin q p d f) ≐ a := by
  have pos := le_trans Common.one_le_two hp
  have pair := read_join (Tuple.origin q d f) pos (Tuple.origin_valid d f hp).andE₁
  refine Prf.eqTrans ?_ (join_read d f a pos)
  refine congrAdd (congrMul ?_ (.eqRefl _)) ?_
  · exact (Tuple.product_congr _ _ _ (.eqRefl _) pair.andE₁).eqTrans
      (Tuple.product_origin hq ha.andE₁)
  · exact (Tuple.product_congr _ _ _ (.eqRefl _) pair.andE₂).eqTrans
      (Tuple.product_origin hp ha.andE₂)

theorem move_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] move false q p d f g zero ≐ g := by
  unfold move
  ipra_rw [code_zero d f hq hp,product_origin hq hp (code_valid hg)] using [subst_translate,subst_index]
  exact index_code hg

theorem permutation_zero (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] inst2 (permutation false) zero (pairT g (args q p d f)) ≐ g :=
  (permutation_at _ _ _ _ _ _ _).eqTrans (move_zero hq hp hg)

#print axioms product_origin
#print axioms move_zero
#print axioms permutation_zero

end Simultaneous
end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
