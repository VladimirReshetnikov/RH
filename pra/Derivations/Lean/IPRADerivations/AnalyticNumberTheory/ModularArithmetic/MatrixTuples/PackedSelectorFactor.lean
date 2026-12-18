import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSelectors

/-! # Factoring through the inclusion and projection of a coordinate summand -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b t k s A D J : PTm n}

theorem headIn_frame (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t) :
    Γ ⊢[PRAAx] frameTest p N b (headIn p b t) ≐ one := by
  have u := le_trans Common.one_le_two hp
  exact frameTest_of (horizontal_lt h (unit_lt _ u) (zero_lt _ _ u)) (horizontal_first _ hp h (unit_lt _ u))

theorem tailOut_mul (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hj : Γ ⊢[PRAAx] lt J (size p N k)) :
    Γ ⊢[PRAAx] mul p t N k (tailOut p b t) J ≐ lowerPart p b t k J := by
  have u := le_trans Common.one_le_two hp
  refine (mul_eq _ _ _ _ (.eqRefl _) (vertical_parts u h hj).eqSymm).eqTrans
    ((mul_horizontal_vertical _ _ _ _ u h (zero_lt _ _ u)).eqTrans ?_)
  exact (add_comm _ _ _ _ u).eqTrans ((add_eq _ _ _ (unit_mul hp (lowerPart_lt _ _ _ _ u))
    (zero_mul_matrix _ _ _ _ u)).eqTrans (add_zero u (lowerPart_lt _ _ _ _ u)))

theorem headIn_upper (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hj : Γ ⊢[PRAAx] lt J (size p N k)) (e : Γ ⊢[PRAAx] mul p t N k (tailOut p b t) J ≐ zero) :
    Γ ⊢[PRAAx] mul p N b k (headIn p b t) (upperPart p b t k J) ≐ J := by
  have u := le_trans Common.one_le_two hp
  exact (vertical_mul_right _ _ _ _ _ u h).eqTrans ((vertical_eq _ _ _ _
    (unit_mul hp (upperPart_lt _ _ _ _ u))
    ((zero_mul_matrix _ _ _ _ u).eqTrans (e.eqSymm.eqTrans (tailOut_mul hp h hj)))).eqTrans
      (vertical_parts u h hj))

def tailDiff (p N b t s D A : PTm n) :=
  sub p s t (mul p s N t D (tailIn p b t)) (mul p s N t A (tailIn p b t))

ipra_subst tailDiff [subst_sub,subst_mul,subst_tailIn]

theorem tail_factor (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hd : Γ ⊢[PRAAx] lt D (size p s N))
    (e : Γ ⊢[PRAAx] mul p s N b A (headIn p b t) ≐ mul p s N b D (headIn p b t)) :
    Γ ⊢[PRAAx] D ≐ add p s N A (mul p s t N (tailDiff p N b t s D A) (tailOut p b t)) := by
  have u := le_trans Common.one_le_two hp
  refine Prf.eqSymm (horizontal_ext hp h (add_lt _ _ _ _ u) hd ?_ ?_)
  · refine (add_mul _ _ _ _ _ _ u).eqTrans ?_
    exact (add_eq _ _ _ e ((mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_headIn hp h)).eqTrans (mul_zero _ _ _ _ u)))).eqTrans
        (add_zero u (mul_lt _ _ _ _ _ u))
  · refine (add_mul _ _ _ _ _ _ u).eqTrans ?_
    exact (add_eq _ _ _ (.eqRefl _) ((mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_tailIn hp h)).eqTrans (mul_unit hp (sub_lt _ _ _ _ u))))).eqTrans
        (add_sub_left _ u (mul_lt _ _ _ _ _ u))

#print axioms headIn_frame
#print axioms tailOut_mul
#print axioms headIn_upper
#print axioms tail_factor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
