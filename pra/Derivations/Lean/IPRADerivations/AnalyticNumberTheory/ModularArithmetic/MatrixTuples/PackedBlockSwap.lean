import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockShear

/-! # Swapping the two coordinate summands -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d F V : PTm n}

def blockSwap (p N m t : PTm n) :=
  horizontal p N m (vertical p t m m zero (unit p m)) (vertical p t m t (unit p t) zero)

ipra_subst blockSwap [subst_horizontal,subst_vertical,subst_unit]

theorem blockSwap_lt (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] lt (blockSwap p N m t) (size p N N) := by
  have a := hn.eqTrans (IPRA.add_comm _ _)
  exact horizontal_lt hn (vertical_lt _ _ _ hp a) (vertical_lt _ _ _ hp a)

theorem horizontal_blockSwap (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hf : Γ ⊢[PRAAx] lt F (size p d m)) (hv : Γ ⊢[PRAAx] lt V (size p d t)) :
    Γ ⊢[PRAAx] mul p d N N (horizontal p d m F V) (blockSwap p N t m) ≐ horizontal p d t V F := by
  have u := le_trans Common.one_le_two hp
  exact (mul_horizontal _ _ hp (hn.eqTrans (IPRA.add_comm _ _))
    (vertical_lt _ _ _ u hn) (vertical_lt _ _ _ u hn)).eqTrans
    (horizontal_eq _ _ _ (horizontal_last hp hn hf hv) (horizontal_first _ hp hn hf))

theorem blockSwap_basis (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] basisChange p N (blockSwap p N m t) (blockSwap p N t m) := by
  have u := le_trans Common.one_le_two hp
  have a := hn.eqTrans (IPRA.add_comm _ _)
  exact .andI (blockSwap_lt u hn) (.andI (blockSwap_lt u a)
    ((horizontal_blockSwap hp a (vertical_lt _ _ _ u hn) (vertical_lt _ _ _ u hn)).eqTrans
      (triangular_identity hp hn)))

theorem blockSwap_vertical (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] mul p N N d (blockSwap p N m t) (vertical p m t d F V) ≐ vertical p t m d V F := by
  have u := le_trans Common.one_le_two hp
  have a := hn.eqTrans (IPRA.add_comm _ _)
  refine (mul_horizontal_vertical _ _ _ _ u hn (vertical_lt _ _ _ u a)).eqTrans ?_
  refine (add_eq _ _ _ (vertical_mul_right _ _ _ _ _ u a)
    (vertical_mul_right _ _ _ _ _ u a)).eqTrans ((vertical_add _ _ _ _ _ u a).eqTrans ?_)
  exact vertical_eq _ _ _ _
    ((add_comm _ _ _ _ u).eqTrans ((add_eq _ _ _ (unit_mul hp hv)
      (zero_mul_matrix _ _ _ _ u)).eqTrans (add_zero u hv)))
    ((add_eq _ _ _ (unit_mul hp hf) (zero_mul_matrix _ _ _ _ u)).eqTrans (add_zero u hf))

#print axioms horizontal_blockSwap
#print axioms blockSwap_basis
#print axioms blockSwap_vertical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
