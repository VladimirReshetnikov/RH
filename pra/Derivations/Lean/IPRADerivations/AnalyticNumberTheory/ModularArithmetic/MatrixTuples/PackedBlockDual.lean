import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockSwap

/-! # The dual of a block shear after interchanging the summands -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N M m t k l A B C D X : PTm n}

theorem vertical_horizontal (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hm : Γ ⊢[PRAAx] M ≐ k+l)
    (ha : Γ ⊢[PRAAx] lt A (size p m k)) (hb : Γ ⊢[PRAAx] lt B (size p m l))
    (hc : Γ ⊢[PRAAx] lt C (size p t k)) (hd : Γ ⊢[PRAAx] lt D (size p t l)) :
    Γ ⊢[PRAAx] vertical p m t M (horizontal p m k A B) (horizontal p t k C D) ≐
      horizontal p N k (vertical p m t k A C) (vertical p m t l B D) := by
  have u := le_trans Common.one_le_two hp
  refine (horizontal_eta hp hm (vertical_lt _ _ _ u hn)).eqSymm.eqTrans ?_
  exact horizontal_eq _ _ _
    ((vertical_mul_right _ _ _ _ _ u hn).eqTrans (vertical_eq _ _ _ _
      (horizontal_first _ hp hm ha) (horizontal_first _ hp hm hc)))
    ((vertical_mul_right _ _ _ _ _ u hn).eqTrans (vertical_eq _ _ _ _
      (horizontal_last hp hm ha hb) (horizontal_last hp hm hc hd)))

def blockDual (p N m t A : PTm n) :=
  conjugate p N (blockSwap p N m t) (blockSwap p N t m) (transpose p N N A)

ipra_subst blockDual [subst_conjugate,subst_blockSwap,subst_transpose]

theorem transpose_blockShear (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] transpose p N N (blockShear p N m t X) ≐
      vertical p m t N (horizontal p m m (unit p m) zero)
        (horizontal p t m (transpose p m t X) (unit p t)) := by
  have u := le_trans Common.one_le_two hp
  refine (transpose_horizontal _ u hn (vertical_lt _ _ _ u hn)).eqTrans ?_
  exact vertical_eq _ _ _ _
    ((transpose_vertical u hn (unit_lt _ u) (zero_lt _ _ u)).eqTrans
      (horizontal_eq _ _ _ (transpose_unit _ hp) (transpose_zero _ _ u)))
    ((transpose_vertical u hn hx (unit_lt _ u)).eqTrans
      (horizontal_eq _ _ _ (.eqRefl _) (transpose_unit _ hp)))

theorem blockDual_shear (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] blockDual p N m t (blockShear p N m t X) ≐
      blockShear p N t m (transpose p m t X) := by
  have u := le_trans Common.one_le_two hp
  have a := hn.eqTrans (IPRA.add_comm _ _)
  have e := (mul_eq _ _ _ _ (.eqRefl (blockSwap p N m t)) (transpose_blockShear hp hn hx)).eqTrans
    (blockSwap_vertical hp hn (horizontal_lt hn (unit_lt _ u) (zero_lt _ _ u))
      (horizontal_lt hn (transpose_lt _ _ _ u) (unit_lt _ u)))
  refine (mul_eq _ _ _ _ e (.eqRefl _)).eqTrans ((vertical_mul_right _ _ _ _ _ u a).eqTrans ?_)
  exact (vertical_eq _ _ _ _
    (horizontal_blockSwap hp hn (transpose_lt _ _ _ u) (unit_lt _ u))
    (horizontal_blockSwap hp hn (unit_lt _ u) (zero_lt _ _ u))).eqTrans
      (vertical_horizontal hp a a (unit_lt _ u) (transpose_lt _ _ _ u) (zero_lt _ _ u) (unit_lt _ u))

#print axioms vertical_horizontal
#print axioms transpose_blockShear
#print axioms blockDual_shear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
