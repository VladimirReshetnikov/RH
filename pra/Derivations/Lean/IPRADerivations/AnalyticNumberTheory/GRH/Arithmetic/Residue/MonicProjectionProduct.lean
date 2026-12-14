import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.MonicProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ResidueMod

/-! # Products in the quotient by p and X^I

Only the first I coefficients of both inputs can contribute to the
first I coefficients of the ordinary convolution. Long division at
either width preserves this convolution modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection

open_ipra exports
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

private def lower (p Q I A a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift I) ⟶
    rem (coef (Syn.shift Q) (Syn.shift A) (var 0)) (Syn.shift p) ≐ coef (Syn.shift p) (Syn.shift a) (var 0))
ipra_subst lower [Syn.subst_shift,Syn.shift_subst,coef,rem,quo,pw,subst_ap2]

private theorem lower_at (p Q I A a i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] lower p Q I A a)
    (hi : Γ ⊢[PRAAx] lt i I) :
    Γ ⊢[PRAAx] rem (coef Q A i) p ≐ rem (coef p a i) p := by
  refine Prf.eqTrans ?_ (rem_rem' _ (Common.pos_of_one_le hp)).eqSymm
  ipra_elim h at i with [hi] using [lower,coef,rem,quo,pw,subst_ap2]

theorem product_at (p Q D I R A B a b j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le I D) (vanish : Γ ⊢[PRAAx] lowZero p Q I R)
    (ha : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      rem (coef (Syn.shift Q) (Syn.shift A) (var 0)) (Syn.shift p) ≐ coef (Syn.shift p) (Syn.shift a) (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      rem (coef (Syn.shift Q) (Syn.shift B) (var 0)) (Syn.shift p) ≐ coef (Syn.shift p) (Syn.shift b) (var 0)))
    (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] rem (coef Q (rmod Q (D+D) D R (pmul Q (D+D) A B)) j) p ≐
      coef p (rmod p (I+I) I zero (pmul p (I+I) a b)) j := by
  have pos := Common.pos_of_one_le hp
  have low := product_low p p I I zero a b j hp hp (dvd_self' pos) (le_refl _) (low_zero_word p p I hp) hj
  refine (product_low p Q D I R A B j hp hQ hdiv hD vanish hj).eqTrans
    (Prf.eqTrans ?_ (low.eqSymm.eqTrans (rem_rem' _ pos)))
  refine rem_sum_congr convB convB _ _ _ pos ?_
  change Γ ⊢[PRAAx] lower p Q I A a at ha
  change Γ ⊢[PRAAx] lower p Q I B b at hb
  ipra_enter [hi] with [hp,hj,ha,hb] using [pack4,subst_lower]
  ipra_scope i sh Δ shifting [p,Q,A,B,a,b,j]
  refine (congrAp2 remF (conv_term Q' A' B' j' i) (.eqRefl p')).eqTrans
    (Prf.eqTrans ?_ (congrAp2 remF (conv_term p' a' b' j' i) (.eqRefl p')).eqSymm)
  exact rem_mul_congr (Common.pos_of_one_le hp)
    (lower_at _ _ _ _ _ _ hp ha (lt_of_le_of_lt (Common.le_of_lt_succ hi) hj))
    (lower_at _ _ _ _ _ _ hp hb (lt_of_le_of_lt (Common.monus_le_self j' i) hj))

#print axioms subst_lower
#print axioms product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection
