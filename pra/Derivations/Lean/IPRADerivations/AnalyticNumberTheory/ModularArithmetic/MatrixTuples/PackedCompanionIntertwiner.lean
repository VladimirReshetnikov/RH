import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanion

/-! # Recovering an intertwiner from its first row

The left companion can vary between the two equations. Its last
row is irrelevant for the recurrence reconstructing all rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d B D E A C i : PTm n}

theorem intertwiner_next (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p d B)
    (a : Γ ⊢[PRAAx] mul p d d d B A ≐ mul p d d d A E)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d A (succ i) ≐ mul p d d one (transpose p d d E) (row p d d A i) :=
  (companion_shift _ hp h hi).eqSymm.eqTrans ((row_eq _ _ _ _ a).eqTrans (row_mul _ _ _ _ hp (le_of_lt hi)))

theorem intertwiner_row (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p d B) (g : Γ ⊢[PRAAx] companion p d D)
    (a : Γ ⊢[PRAAx] mul p d d d B A ≐ mul p d d d A E)
    (c : Γ ⊢[PRAAx] mul p d d d D C ≐ mul p d d d C E)
    (e : Γ ⊢[PRAAx] row p d d A zero ≐ row p d d C zero)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d d A i ≐ row p d d C i := by
  ipra_induct_upto i using [subst_row]
  · exact e
  ipra_step [ih,hj] with [hp,h,g,a,c,hi] using [subst_row,subst_companion,subst_mul]
  have k := lt_of_le_of_lt hj hi
  exact (intertwiner_next hp h a k).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans (intertwiner_next hp g c k).eqSymm)

theorem intertwiner_unique (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] companion p d B) (g : Γ ⊢[PRAAx] companion p d D)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (a : Γ ⊢[PRAAx] mul p d d d B A ≐ mul p d d d A E)
    (c : Γ ⊢[PRAAx] mul p d d d D C ≐ mul p d d d C E)
    (e : Γ ⊢[PRAAx] row p d d A zero ≐ row p d d C zero) :
    Γ ⊢[PRAAx] A ≐ C := by
  refine ext_rows hp ha hc ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,h,g,a,c,e] using [subst_row,subst_companion,subst_mul]
  exact intertwiner_row hp h g a c e hi

#print axioms intertwiner_unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
