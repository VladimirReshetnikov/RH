import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Additive
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.LinearRoots

/-! Additive laws needed for sums of powers. Use the polynomial
width throughout, including for a constant residue. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a b : PTm n}

theorem swap (h : Γ ⊢[PRAAx] valid p d H) (a b : PTm n) :
    Γ ⊢[PRAAx] plus p d a b ≐ plus p d b a :=
  padd_comm _ _ (pos h) _ _

theorem group (h : Γ ⊢[PRAAx] valid p d H) (a b c : PTm n) :
    Γ ⊢[PRAAx] plus p d (plus p d a b) c ≐ plus p d a (plus p d b c) :=
  padd_assoc _ _ (pos h) _ _ _

theorem plus_zero (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] plus p d a zero ≐ a :=
  padd_zero_right _ _ (pos h) (widen h ha)

theorem zero_plus (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] plus p d zero a ≐ a :=
  (swap h _ _).eqTrans (plus_zero h ha)

theorem unshift (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) (b : PTm n) :
    Γ ⊢[PRAAx] minus p d (plus p d a b) b ≐ a := by
  refine (group h _ _ _).eqTrans ?_
  ipra_rw [padd_neg _ _ (pos h)] using [subst_plus]
  exact plus_zero h ha

theorem cancel_plus (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) {c : PTm n}
    (e : Γ ⊢[PRAAx] plus p d a c ≐ plus p d b c) : Γ ⊢[PRAAx] a ≐ b := by
  refine (unshift h ha c).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_minus]
  exact unshift h hb c

theorem plus_one (h : Γ ⊢[PRAAx] valid p d H) (i : PTm n) :
    Γ ⊢[PRAAx] plus p d (rem i p) one ≐ rem (succ i) p := by
  have u := Common.pos_of_one_le (pos h)
  refine (padd_low_word (pos h) (div_mod_at u).andE₂ (base h)
    (le_trans h.andE₂.andE₁ (fits d))).eqTrans ?_
  exact (rem_add_congr u (rem_rem' _ u) (.eqRefl _)).eqTrans
    (congrAp2 remF (succ_eq_add_one i).eqSymm (.eqRefl _))

#print axioms cancel_plus
#print axioms plus_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
