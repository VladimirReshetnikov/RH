import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionCorners

/-! # Reading the constant coefficient from the lower left entry -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N d r y A B C a z : PTm n}

variable {S D : PTm 2}

def coefficient (p N A : PTm n) := rem (monus p (corner p N A)) p

ipra_subst coefficient [subst_corner]

theorem coefficient_lt (N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (coefficient p N A) p := (div_mod_at (Common.pos_of_one_le hp)).andE₂

theorem coefficient_cancel (N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (corner p N A+coefficient p N A) p ≐ zero := by
  have u := Common.pos_of_one_le hp
  have e : Γ ⊢[PRAAx] le (corner p N A) p := le_of_lt (entry_lt _ _ _ _ hp)
  have m : Γ ⊢[PRAAx] p ≐ p*one+zero :=
    (Common.mul_one_right _).eqSymm.eqTrans (IPRA.add_zero _).eqSymm
  exact (GRH.rem_add_congr u (.eqRefl _) (GRH.rem_rem' _ u)).eqTrans
    ((congrAp2 remF (eq_add_of_le e).eqSymm (.eqRefl _)).eqTrans
      (div_mod_unique_at u m hp).andE₂)

theorem coefficient_read (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] rem (corner p N A+y) p ≐ zero) :
    Γ ⊢[PRAAx] coefficient p N A ≐ rem y p := by
  have u := Common.pos_of_one_le hp
  refine rem_add_cancel_right (z := corner p N A) u (coefficient_lt _ _ hp) (div_mod_at u).andE₂ ?_
  refine (congrAp2 remF (IPRA.add_comm _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (IPRA.add_comm _ _) (.eqRefl _)))
  exact (coefficient_cancel _ _ hp).eqTrans
    ((GRH.rem_add_congr u (.eqRefl _) (GRH.rem_rem' _ u)).eqTrans e).eqSymm

theorem corner_of_coefficient_eq (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] coefficient p N A ≐ coefficient p N B) :
    Γ ⊢[PRAAx] corner p N A ≐ corner p N B := by
  refine rem_add_cancel_right (z := coefficient p N A) (Common.pos_of_one_le hp)
    (entry_lt _ _ _ _ hp) (entry_lt _ _ _ _ hp) ((coefficient_cancel _ _ hp).eqTrans ?_)
  ipra_rw [e]
  exact (coefficient_cancel _ _ hp).eqSymm

theorem chosen_coefficient (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r)
    (hn : Γ ⊢[PRAAx] N ≐ d*r) (hm : Γ ⊢[PRAAx] le N M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] rem (corner p d C+a) p ≐ zero) :
    Γ ⊢[PRAAx] coefficient p N (chosenCompanion p M N d C) ≐ rem (pw a r) p := by
  have e := hn.eqTrans (congrMul (.eqRefl _) (Common.pos_of_one_le hr))
  have w := chosen_corner_succ hp hd (le_congr e (.eqRefl _) hm) hc chart units ha h
  ipra_rw [Common.pos_of_one_le hr,e] using [subst_coefficient,subst_chosenCompanion]
  exact coefficient_read (le_trans Common.one_le_two hp) w

#print axioms chosen_coefficient
#print axioms corner_of_coefficient_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
