import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularUnpack

/-! Tag the tuple by a place index. The remainder in the
tag keeps even out-of-list indices in range. At a valid
position it reads the actual place. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tagged (A : PTm 3) (v : PTm 2) (p m s x l t a : PTm n) :=
  tuple A v p m s x l t a * s + rem l s

ipra_subst tagged

theorem tagged_lt (A : PTm 3) (v : PTm 2) (p m s x l t a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] lt (tagged A v p m s x l t a) (volume p (succ m) s*s) :=
  Order.mul_add_lt_mul (tuple_lt _ _ _ _ _ _ _ _ _ hp) (div_mod_at (Common.pos_of_one_le hs)).andE₂

theorem read_tag (A : PTm 3) (v : PTm 2) (p m s x l t a : PTm n) (hl : Γ ⊢[PRAAx] lt l s) :
    let w := tagged A v p m s x l t a
    Γ ⊢[PRAAx] quo w s ≐ tuple A v p m s x l t a ⋏ rem w s ≐ l := by
  intro w
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hl)
  exact div_mod_unique_at pos (congrAdd (mul_comm _ _) (Division.div_mod_of_lt pos hl).andE₂) hl

theorem untag (A : PTm 3) (v : PTm 2) (p m s x y l j t u a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j s)
    (ha : Γ ⊢[PRAAx] lt a (pred p)) (hb : Γ ⊢[PRAAx] lt b (pred p))
    (hx : Γ ⊢[PRAAx] witness A v p (succ m) (pairT l x) t)
    (hy : Γ ⊢[PRAAx] witness A v p (succ m) (pairT j y) u)
    (e : Γ ⊢[PRAAx] tagged A v p m s x l t a ≐ tagged A v p m s y j u b) :
    Γ ⊢[PRAAx] a ≐ b ⋏ sameTuple A p (succ m) s x y := by
  have left := read_tag A v p m s x l t a hl
  have right := read_tag A v p m s y j u b hj
  have slot := left.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans right.andE₂)
  have same := left.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans right.andE₁)
  ipra_rw [← slot] at same using [subst_tuple]
  ipra_rw [← slot] at hy using [subst_witness]
  exact unpack_tuple _ _ _ _ _ _ _ _ _ _ _ _ hp hl ha hb hx hy same

#print axioms tagged_lt
#print axioms untag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
