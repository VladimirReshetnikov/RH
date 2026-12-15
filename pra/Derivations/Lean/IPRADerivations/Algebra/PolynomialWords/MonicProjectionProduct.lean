import IPRADerivations.Algebra.PolynomialWords.MonicProjection
import IPRADerivations.Algebra.PolynomialWords.ResidueAgreement

/-! # Products in the quotient by p and X^I

Only the first I coefficients of both inputs can contribute to the
first I coefficients of the ordinary convolution. Long division at
either width preserves this convolution modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection

open_ipra exports
open LeanProofs.IPRA.Algebra.PolynomialWords
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product_low (p Q D I R A B j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le I D) (vanish : Γ ⊢[PRAAx] lowZero p Q I R) (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] rem (coef Q (rmod Q (D+D) D R (pmul Q (D+D) A B)) j) p ≐ rem (conv Q A B j) p := by
  have pos := Common.pos_of_one_le hp
  have live := lt_of_lt_of_le hj (le_trans hD (le_add_right D D))
  refine (remainder p Q D I _ R _ j hp hQ hdiv hD vanish hj).eqTrans ?_
  exact (congrAp2 remF (pmul_coef _ _ _ _ hQ live) (.eqRefl _)).eqTrans
    (Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv))

theorem product_at (p Q D I R A B a b j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le I D) (vanish : Γ ⊢[PRAAx] lowZero p Q I R)
    (ha : Γ ⊢[PRAAx] primeWordAgreement Q p I A a)
    (hb : Γ ⊢[PRAAx] primeWordAgreement Q p I B b)
    (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] rem (coef Q (rmod Q (D+D) D R (pmul Q (D+D) A B)) j) p ≐
      coef p (rmod p (I+I) I zero (pmul p (I+I) a b)) j := by
  have pos := Common.pos_of_one_le hp
  have low := product_low p p I I zero a b j hp hp (dvd_self' pos) (le_refl _) (low_zero_word p p I hp) hj
  refine (product_low p Q D I R A B j hp hQ hdiv hD vanish hj).eqTrans
    (Prf.eqTrans ?_ (low.eqSymm.eqTrans (rem_rem' _ pos)))
  exact convolution_residue_at _ _ _ _ _ _ _ _ hp ha hb hj

#print axioms product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection
