import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.DivCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.LogicTactics

/-! # Low coefficients of a monic remainder at a smaller modulus

When the divisor has zero coefficients modulo p through degree I−1,
each subtraction in long division leaves these coefficients unchanged
modulo p. The only comparison between scalar moduli is p ∣ Q. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowZero (p Q I R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift I) ⟶ dvd (Syn.shift p) (coef (Syn.shift Q) (Syn.shift R) (var 0)))
ipra_subst lowZero [Syn.subst_shift,Syn.shift_subst,dvd,coef,rem,quo,pw,subst_ap2]

theorem low_zero_at (p Q I R j : PTm n) (h : Γ ⊢[PRAAx] lowZero p Q I R)
    (hj : Γ ⊢[PRAAx] lt j I) : Γ ⊢[PRAAx] dvd p (coef Q R j) := by
  ipra_elim h at j with [hj] using [lowZero,dvd,coef,rem,quo,pw,subst_ap2]

theorem low_zero_word (p Q I : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] lowZero p Q I zero := by
  unfold lowZero
  ipra_enter [_hj] with [hQ] using [dvd,coef,rem,quo,pw,subst_ap2]
  exact (congrAp2 remF (coef_zero_word hQ _) (.eqRefl _)).eqTrans (rem_zero _)

private theorem corrections (p Q D I K R A j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hD : Γ ⊢[PRAAx] le I D) (vanish : Γ ⊢[PRAAx] lowZero p Q I R) (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] dvd p (subAt Q D K R A j K) := by
  have pos := Common.pos_of_one_le hp
  refine dvd_congr_left pos.eqSymm (Fermat.dvd_sum subB ?_)
  ipra_enter [_ht] with [pos,hQ,hD,vanish,hj] using [subst_lowZero,pack6]
  ipra_scope t sh Δ shifting [Q,D,K,R,A,j]
  have low := lt_of_le_of_lt (Common.monus_le_self j' (monus K' (succ t))) hj
  have e := monic_coef (w := R') hQ (lt_of_lt_of_le low hD)
  have factor := dvd_congr e.eqSymm (low_zero_at _ _ _ _ _ vanish low)
  refine dvd_congr_left pos (dvd_congr (subB_term Q' D' K' R' A' j' t).eqSymm ?_)
  exact dvd_congr (mul_comm _ _) (dvd_mul' pos _ factor)

theorem remainder (p Q D I K R A j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q) (hdiv : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le I D) (vanish : Γ ⊢[PRAAx] lowZero p Q I R) (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] rem (coef Q (remAt Q D K R A K) j) p ≐ rem (coef Q A j) p := by
  have pos := Common.pos_of_one_le hp
  have e := div_congr Q D K R A hQ (le_refl K) (lt_of_lt_of_le hj (le_trans hD (le_add_right D K)))
  have z := corrections p Q D I K R A j hp hQ hD vanish hj
  refine Prf.eqSymm ((congrAp2 remF e.eqSymm (.eqRefl _)).eqTrans ?_)
  refine (Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv)).eqTrans ?_
  exact (rem_add_congr pos (.eqRefl _) (z.eqTrans (rem_zero _).eqSymm)).eqTrans
    (congrAp2 remF (add_zero _) (.eqRefl _))

#print axioms subst_lowZero
#print axioms low_zero_at
#print axioms low_zero_word
#print axioms remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection
