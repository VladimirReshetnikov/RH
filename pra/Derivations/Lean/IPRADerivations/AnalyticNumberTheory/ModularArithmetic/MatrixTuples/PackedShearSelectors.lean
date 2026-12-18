import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockShear

/-! # A block shear as the identity plus a rectangular perturbation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b t X : PTm n}

def headIn (p b t : PTm n) := vertical p b t b (unit p b) zero
def tailIn (p b t : PTm n) := vertical p b t t zero (unit p t)
def tailOut (p b t : PTm n) := horizontal p t b zero (unit p t)

ipra_subst headIn [subst_vertical,subst_unit]
ipra_subst tailIn [subst_vertical,subst_unit]
ipra_subst tailOut [subst_horizontal,subst_unit]

theorem headIn_lt (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] N ≐ b+t) :
    Γ ⊢[PRAAx] lt (headIn p b t) (size p N b) := vertical_lt _ _ _ hp h

theorem tailIn_lt (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] N ≐ b+t) :
    Γ ⊢[PRAAx] lt (tailIn p b t) (size p N t) := vertical_lt _ _ _ hp h

theorem tailOut_headIn (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t) :
    Γ ⊢[PRAAx] mul p t N b (tailOut p b t) (headIn p b t) ≐ zero :=
  horizontal_first _ hp h (zero_lt _ _ (le_trans Common.one_le_two hp))

theorem tailOut_tailIn (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t) :
    Γ ⊢[PRAAx] mul p t N t (tailOut p b t) (tailIn p b t) ≐ unit p t := by
  have u := le_trans Common.one_le_two hp
  exact horizontal_last hp h (zero_lt _ _ u) (unit_lt _ u)

theorem blockShear_headIn (X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t) :
    Γ ⊢[PRAAx] mul p N N b (blockShear p N b t X) (headIn p b t) ≐ headIn p b t :=
  horizontal_first _ hp h (headIn_lt (le_trans Common.one_le_two hp) h)

theorem blockShear_tailIn (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hx : Γ ⊢[PRAAx] lt X (size p b t)) :
    Γ ⊢[PRAAx] mul p N N t (blockShear p N b t X) (tailIn p b t) ≐
      add p N t (tailIn p b t) (mul p N b t (headIn p b t) X) := by
  have u := le_trans Common.one_le_two hp
  refine (horizontal_last hp h (headIn_lt u h) (vertical_lt _ _ _ u h)).eqTrans (Prf.eqSymm ?_)
  refine (add_eq _ _ _ (.eqRefl _) (vertical_mul_right _ _ _ _ _ u h)).eqTrans
    ((vertical_add _ _ _ _ _ u h).eqTrans ?_)
  exact vertical_eq _ _ _ _
    ((add_comm _ _ _ _ u).eqTrans ((add_eq _ _ _ (unit_mul hp hx) (.eqRefl _)).eqTrans (add_zero u hx)))
    ((add_eq _ _ _ (.eqRefl _) (zero_mul_matrix _ _ _ _ u)).eqTrans (add_zero u (unit_lt _ u)))

theorem blockShear_add (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] N ≐ b+t)
    (hx : Γ ⊢[PRAAx] lt X (size p b t)) :
    Γ ⊢[PRAAx] blockShear p N b t X ≐ add p N N (unit p N)
      (mul p N t N (mul p N b t (headIn p b t) X) (tailOut p b t)) := by
  have u := le_trans Common.one_le_two hp
  refine horizontal_ext hp h (blockShear_lt _ u h) (add_lt _ _ _ _ u) ?_ ?_
  · refine (blockShear_headIn _ hp h).eqTrans (Prf.eqSymm ((add_mul _ _ _ _ _ _ u).eqTrans ?_))
    exact (add_eq _ _ _ (unit_mul hp (headIn_lt u h)) ((mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_headIn hp h)).eqTrans (mul_zero _ _ _ _ u)))).eqTrans
        (add_zero u (headIn_lt u h))
  · refine (blockShear_tailIn hp h hx).eqTrans (Prf.eqSymm ((add_mul _ _ _ _ _ _ u).eqTrans ?_))
    exact add_eq _ _ _ (unit_mul hp (tailIn_lt u h)) ((mul_assoc _ _ _ _ _ _ _ u).eqTrans
      ((mul_eq _ _ _ _ (.eqRefl _) (tailOut_tailIn hp h)).eqTrans (mul_unit hp (mul_lt _ _ _ _ _ u))))

#print axioms tailOut_headIn
#print axioms tailOut_tailIn
#print axioms blockShear_headIn
#print axioms blockShear_add

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
