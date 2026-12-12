import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDigits

/-! Equal tags recover the entire normalized row, even when rows
are evaluated by different programs. For an order-p functional the
row is the divided row over F_p. For a primitive functional both
digits are needed off the pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProfile

open_ipra
open SpreadNeighborDigits
open SpreadNeighborLabels
open SpreadMassNeighbors (localCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def simple (v : PTm 2) (p j x : PTm n) := torsion p j (low v p j x)

def lifted (v : PTm 2) (p i j x : PTm n) := primitive p i j (low v p j x) (high v p i j x)

ipra_subst simple [subst_torsion,subst_low]
ipra_subst lifted [subst_primitive,subst_low,subst_high]

theorem simple_lt (v : PTm 2) (p i j x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p p i j x) :
    Γ ⊢[PRAAx] lt (simple v p j x) (localCount p i) :=
  torsion_lt _ _ _ _ hp (.andI h.andE₁ (low_lt v p j x hp))

theorem lifted_lt (v : PTm 2) (p i j x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) :
    Γ ⊢[PRAAx] lt (lifted v p i j x) (localCount p i) :=
  primitive_lt _ _ _ _ _ hp (.andI h.andE₁ (low_lt v p j x hp)) (high_lt v p i j x hp h)

private theorem pivot (v w : PTm 2) (p B i j x y t : PTm n)
    (h : Γ ⊢[PRAAx] shape v p B i j x) (g : Γ ⊢[PRAAx] shape w p B i j y)
    (e : Γ ⊢[PRAAx] t ≐ j) : Γ ⊢[PRAAx] inst2 v t x ≐ inst2 w t y := by
  ipra_rw [e,h.andE₂.andE₁,g.andE₂.andE₁]

theorem same_rem (v w : PTm 2) (p B i j x y t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p B i j x) (g : Γ ⊢[PRAAx] shape w p B i j y)
    (e : Γ ⊢[PRAAx] low v p j x ≐ low w p j y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ rem (inst2 w t y) p := by
  ipra_rcases lt_or_le t j as before | after with [hp,h,g,e,ht]
  · exact (low_read v _ _ _ _ hp before).eqSymm.eqTrans
      ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans
        (low_read w _ _ _ _ hp before))
  ipra_rcases lt_or_le j t as later | same with [h,g,ht,after]
  · exact ((entry v _ _ _ _ _ _ h ht).andE₂.impE later).eqTrans
      ((entry w _ _ _ _ _ _ g ht).andE₂.impE later).eqSymm
  exact congrAp2 remF (pivot v w _ _ _ _ _ _ _ h g (le_antisymm same after)) (.eqRefl _)

private theorem at_skip (v w : PTm 2) (p i j x y t u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) (g : Γ ⊢[PRAAx] shape w p (p*p) i j y)
    (e : Γ ⊢[PRAAx] high v p i j x ≐ high w p i j y)
    (hu : Γ ⊢[PRAAx] lt u i) (pos : Γ ⊢[PRAAx] skip j u ≐ t) :
    Γ ⊢[PRAAx] quo (inst2 v t x) p ≐ quo (inst2 w t y) p := by
  ipra_rw [pos.eqSymm]
  exact (high_read v _ _ _ _ _ hp h hu).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans
      (high_read w _ _ _ _ _ hp g hu))

theorem same_quo (v w : PTm 2) (p i j x y t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) (g : Γ ⊢[PRAAx] shape w p (p*p) i j y)
    (e : Γ ⊢[PRAAx] high v p i j x ≐ high w p i j y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] quo (inst2 v t x) p ≐ quo (inst2 w t y) p := by
  ipra_rcases lt_or_le t j as before | after with [hp,h,g,e,ht]
  · exact at_skip v w _ _ _ _ _ _ t hp h g e (lt_of_lt_of_le before h.andE₁) (skip_before before)
  ipra_rcases lt_or_le j t as later | same with [hp,h,g,e,ht,after]
  · have pos := Common.pos_of_one_le (show _ ⊢[PRAAx] le one t from by ipra_le! with [later])
    have small := le_congr pos (.eqRefl _) (Order.le_of_lt_succ ht)
    have past := Order.le_of_lt_succ (le_congr (.eqRefl _) pos later)
    exact at_skip v w _ _ _ _ _ _ (pred t) hp h g e small ((skip_after past).eqTrans pos.eqSymm)
  exact congrAp2 quoF (pivot v w _ _ _ _ _ _ _ h g (le_antisymm same after)) (.eqRefl _)

theorem simple_row (v w : PTm 2) (p i j k x y t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p p i j x) (g : Γ ⊢[PRAAx] shape w p p i k y)
    (e : Γ ⊢[PRAAx] simple v p j x ≐ simple w p k y) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] inst2 v t x ≐ inst2 w t y := by
  have a := torsion_unique _ _ _ _ _ _ hp (.andI h.andE₁ (low_lt v p j x hp))
    (.andI g.andE₁ (low_lt w p k y hp)) e
  have dig := a.andE₂
  ipra_rw [a.andE₁.eqSymm] at g using [subst_shape]
  ipra_rw [a.andE₁.eqSymm] at dig using [subst_low]
  have small := Common.pos_of_two_le hp
  exact (Division.div_mod_of_lt small (entry v _ _ _ _ _ _ h ht).andE₁).andE₂.eqSymm.eqTrans
    ((same_rem v w _ _ _ _ _ _ _ hp h g dig ht).eqTrans
      (Division.div_mod_of_lt small (entry w _ _ _ _ _ _ g ht).andE₁).andE₂)

theorem lifted_row (v w : PTm 2) (p i j k x y t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] shape v p (p*p) i j x) (g : Γ ⊢[PRAAx] shape w p (p*p) i k y)
    (e : Γ ⊢[PRAAx] lifted v p i j x ≐ lifted w p i k y)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] inst2 v t x ≐ inst2 w t y := by
  have a := primitive_unique _ _ _ _ _ _ _ _ hp
    (.andI h.andE₁ (low_lt v p j x hp)) (high_lt v p i j x hp h)
    (.andI g.andE₁ (low_lt w p k y hp)) (high_lt w p i k y hp g) e
  have dig := a.andE₂
  ipra_rw [a.andE₁.eqSymm] at g using [subst_shape]
  ipra_rw [a.andE₁.eqSymm] at dig using [subst_low,subst_high]
  have lo := same_rem v w _ _ _ _ _ _ _ hp h g dig.andE₁ ht
  have hi := same_quo v w _ _ _ _ _ _ hp h g dig.andE₂ ht
  exact (div_mod_at (Common.pos_of_two_le hp)).andE₁.eqTrans
    ((congrAdd (congrMul (.eqRefl p) hi) lo).eqTrans
      (div_mod_at (Common.pos_of_two_le hp)).andE₁.eqSymm)

#print axioms simple_row
#print axioms lifted_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProfile
