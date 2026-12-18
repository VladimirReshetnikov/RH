import IPRADerivations.Algebra.FiniteFields.Words.Product
import IPRADerivations.Algebra.PolynomialWords.ScanTransfer

/-! # Proper factors of a field modulus

A product tested at width d+1 is exact when the input degree
bounds sum to at most d. Widen once to apply the usual irreducible
factor test, even when the cofactor is only given by a size bound. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d w e f a b : PTm n}

theorem no_proper_product (h : Γ ⊢[PRAAx] valid p d w)
    (he : Γ ⊢[PRAAx] le one e) (hed : Γ ⊢[PRAAx] lt e d)
    (hef : Γ ⊢[PRAAx] le (e+f) d) (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hb : Γ ⊢[PRAAx] lt b (pw p (succ f)))
    (eq : Γ ⊢[PRAAx] pmul p (succ d) (fullWord p e a) b ≐ fullWord p d w) :
    Γ ⊢[PRAAx] Fm.bot := by
  have room : Γ ⊢[PRAAx] lt d (succ d+e) := le_add_right _ _
  have bound := pmul_low_of_le_succ (pos h) (full_lt (base h) ha) hb
    (le_congr (succ_width_sum e f).eqSymm (.eqRefl _) (Order.succ_le_succ (Order.succ_le_succ hef))) room
  have product := (pmul_comm p (succ d+e) b (fullWord p e a) (pos h)).eqTrans
    ((pmul_shrink (pos h) room bound).eqTrans eq)
  have small := lt_of_lt_of_le hb
    (pw_le_pw_exp (pos h) (Order.succ_le_succ (le_trans (le_add_left f e) hef)))
  have bit := le_congr (.eqRefl _) h.andE₂.andE₂.andE₂.eqSymm (le_refl one)
  have same := monic_factor_eq_of_irred (base h) bit ha h.andE₂.andE₂.andE₁ he room small
    (le_refl _) product
  exact lt_irrefl _ _ (lt_congr same.andE₁ (.eqRefl _) hed)

#print axioms no_proper_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
