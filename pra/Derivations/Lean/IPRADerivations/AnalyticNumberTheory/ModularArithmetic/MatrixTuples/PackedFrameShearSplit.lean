import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrefixNormalizer

/-! # Splitting a shear along a concatenation of frames -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b k l d t A E J P R S T X : PTm n}

theorem vertical_zeros (d : PTm n) (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] l ≐ b+k) :
    Γ ⊢[PRAAx] vertical p b k d zero zero ≐ zero :=
  (vertical_eq _ _ _ _ (mul_zero b one d zero hp).eqSymm (mul_zero k one d zero hp).eqSymm).eqTrans
    ((vertical_mul_right _ _ _ _ _ hp h).eqSymm.eqTrans (mul_zero _ _ _ _ hp))

theorem vertical_kills (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] l ≐ b+k)
    (e : Γ ⊢[PRAAx] mul p l N d (vertical p b k N S T) P ≐ zero) :
    Γ ⊢[PRAAx] mul p b N d S P ≐ zero ⋏ mul p k N d T P ≐ zero :=
  vertical_components hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) (zero_lt _ _ hp) (zero_lt _ _ hp)
    ((vertical_mul_right _ _ _ _ _ hp h).eqSymm.eqTrans (e.eqTrans (vertical_zeros d hp h).eqSymm))

theorem shear_parts (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] l ≐ b+k)
    (he : Γ ⊢[PRAAx] lt E (size p N b)) (hj : Γ ⊢[PRAAx] lt J (size p N k))
    (hr : Γ ⊢[PRAAx] lt R (size p l N))
    (e : Γ ⊢[PRAAx] mul p l N l R (horizontal p N b E J) ≐ zero) :
    let S := upperPart p b k N R
    let T := lowerPart p b k N R
    Γ ⊢[PRAAx] mul p b N b S E ≐ zero ⋏ mul p k N b T E ≐ zero ⋏ mul p k N k T J ≐ zero := by
  have u := le_trans Common.one_le_two hp
  have a := horizontal_components hp (mul_lt _ _ _ _ _ u) (mul_lt _ _ _ _ _ u) (zero_lt _ _ u) (zero_lt _ _ u)
    ((mul_horizontal _ _ hp h he hj).eqSymm.eqTrans (e.eqTrans (horizontal_zero _ _ _).eqSymm))
  have r := vertical_parts u h hr
  have b := vertical_kills u h ((mul_eq _ _ _ _ r (.eqRefl _)).eqTrans a.andE₁)
  have c := vertical_kills u h ((mul_eq _ _ _ _ r (.eqRefl _)).eqTrans a.andE₂)
  exact .andI b.andE₁ (.andI b.andE₂ c.andE₂)

theorem frameShear_split (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] l ≐ b+k)
    (he : Γ ⊢[PRAAx] lt E (size p N b)) (hj : Γ ⊢[PRAAx] lt J (size p N k))
    (hr : Γ ⊢[PRAAx] lt R (size p l N))
    (e : Γ ⊢[PRAAx] mul p l N l R (horizontal p N b E J) ≐ zero) :
    let S := upperPart p b k N R
    let T := lowerPart p b k N R
    Γ ⊢[PRAAx] frameShear p N l (horizontal p N b E J) R ≐
      mul p N N N (frameShear p N k J T) (frameShear p N b E S) := by
  have u := le_trans Common.one_le_two hp
  have f := frameShear_fixed J hp he (shear_parts hp h he hj hr e).andE₂.andE₁
  refine Prf.eqSymm ((mul_frameShear _ _ _ hp (frameShear_lt _ _ _ _ u)).eqTrans ?_)
  refine (add_eq _ _ _ (.eqRefl _) (mul_eq _ _ _ _ f (.eqRefl _))).eqTrans
    ((add_assoc _ _ _ _ _ u).eqTrans (add_eq _ _ _ (.eqRefl _) ?_))
  exact (add_comm _ _ _ _ u).eqTrans ((mul_horizontal_vertical _ _ _ _ u h he).eqSymm.eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) (vertical_parts u h hr)))

theorem frameShear_head (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hr : Γ ⊢[PRAAx] lt R (size p b N))
    (e : Γ ⊢[PRAAx] mul p b N b R (headIn p b t) ≐ zero) :
    Γ ⊢[PRAAx] frameShear p N b (headIn p b t) R ≐
      blockShear p N b t (mul p b N t R (tailIn p b t)) := by
  have u := le_trans Common.one_le_two hp
  refine Prf.eqTrans (add_eq _ _ _ (.eqRefl _) ?_) (blockShear_add hp h (mul_lt _ _ _ _ _ u)).eqSymm
  exact (mul_eq _ _ _ _ (.eqRefl _) (kills_head hp h hr e)).eqTrans (mul_assoc _ _ _ _ _ _ _ u).eqSymm

theorem frameShear_push (k P R : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] mul p N N N (frameShear p N k (mul p N N k A P) R) A ≐
      mul p N N N A (frameShear p N k P (mul p k N N R A)) :=
  (frameShear_mul _ _ _ hp ha).eqTrans (mul_frameShear _ _ _ hp ha).eqSymm

#print axioms frameShear_head
#print axioms frameShear_push
#print axioms vertical_zeros
#print axioms shear_parts
#print axioms frameShear_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
