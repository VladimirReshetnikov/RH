import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomZero

/-! # The Sylvester operator on a rectangular residue matrix

Write the equation as W X + Y = X T. Two solutions for the same Y
differ by an intertwiner, so a trivial intertwiner space gives uniqueness. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d W T X Y Z A : PTm n}

def sylvester (p m d W T X : PTm n) := sub p m d (mul p m d d X T) (mul p m m d W X)

ipra_subst sylvester [subst_sub,subst_mul]

theorem sylvester_lt (m d W T X : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (sylvester p m d W T X) (size p m d) := sub_lt _ _ _ _ hp

theorem sylvester_equation (m d W T X : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] add p m d (mul p m m d W X) (sylvester p m d W T X) ≐ mul p m d d X T :=
  add_sub_left _ hp (mul_lt _ _ _ _ _ hp)

theorem sylvester_of_equation (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p m d))
    (h : Γ ⊢[PRAAx] add p m d (mul p m m d W X) A ≐ mul p m d d X T) :
    Γ ⊢[PRAAx] sylvester p m d W T X ≐ A := by
  unfold sylvester
  ipra_rw [h.eqSymm] using [subst_sub]
  exact sub_add_left _ hp ha

theorem sylvester_zero (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] mul p m m d W X ≐ mul p m d d X T) :
    Γ ⊢[PRAAx] sylvester p m d W T X ≐ zero :=
  sylvester_of_equation hp (zero_lt _ _ hp) ((add_zero hp (mul_lt _ _ _ _ _ hp)).eqTrans h)

theorem sylvester_difference (hp : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] add p m d Z X ≐ Y)
    (e : Γ ⊢[PRAAx] sylvester p m d W T X ≐ sylvester p m d W T Y) :
    Γ ⊢[PRAAx] mul p m m d W Z ≐ mul p m d d Z T := by
  refine add_cancel (C := mul p m d d X T) hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  refine (add_eq _ _ _ (.eqRefl _) (sylvester_equation _ _ W _ _ hp).eqSymm).eqTrans ?_
  refine (add_assoc _ _ _ _ _ hp).eqSymm.eqTrans ?_
  have b := (mul_add m m d W Z X hp).eqSymm.eqTrans (mul_eq _ _ _ _ (.eqRefl _) a)
  exact (add_eq _ _ _ b e).eqTrans ((sylvester_equation _ _ _ _ _ hp).eqTrans
    ((mul_eq _ _ _ _ a.eqSymm (.eqRefl _)).eqTrans (add_mul _ _ _ _ _ _ hp)))

theorem sylvester_injective (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCount p m d W T ≐ one)
    (hx : Γ ⊢[PRAAx] lt X (size p m d)) (hy : Γ ⊢[PRAAx] lt Y (size p m d))
    (e : Γ ⊢[PRAAx] sylvester p m d W T X ≐ sylvester p m d W T Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have a := add_sub_left X hp hy
  have b := (add_comm _ _ _ _ hp).eqTrans a
  have z := zero_of_trivial hp h (sub_lt _ _ _ _ hp) (sylvester_difference hp b e)
  exact (add_zero hp hx).eqSymm.eqTrans ((add_eq _ _ _ (.eqRefl _) z.eqSymm).eqTrans a)

#print axioms sylvester_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
