import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.LogicTactics

/-! # Common divisibility and scaling of gcd

A common divisor of two multiples divides their gcd times
the common scale, by the two signs of Bézout's identity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ScaledGcd

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b x y d k : PTm n}

private theorem linear (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ha : Γ ⊢[PRAAx] dvd d (a*k)) (hb : Γ ⊢[PRAAx] dvd d (b*k))
    {g : PTm n} (h : Γ ⊢[PRAAx] g+x*a ≐ y*b) :
    Γ ⊢[PRAAx] dvd d (g*k) := by
  have e : Γ ⊢[PRAAx] g*k+(a*k)*x ≐ (b*k)*y := by
    refine Prf.eqTrans ?_ ((congrMul h (.eqRefl k)).eqTrans ?_)
    · ipra_ring
    · ipra_ring
  exact dvd_sub' hd (dvd_congr e.eqSymm (dvd_mul' hd y hb)) (dvd_mul' hd x ha)

theorem dvd_scaled_gcd (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (ha : Γ ⊢[PRAAx] dvd d (a*k)) (hb : Γ ⊢[PRAAx] dvd d (b*k)) :
    Γ ⊢[PRAAx] dvd d (gcd a b*k) := by
  ipra_rcases (bezout_at a b) as h | h with [hd,ha,hb]
  · exact linear hd hb ha h
  · exact linear hd ha hb h

theorem scale_dvd (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (ha : Γ ⊢[PRAAx] dvd d a) : Γ ⊢[PRAAx] dvd (d*k) (a*k) :=
  dvd_of_eq' (Common.pos_mul hd hk) ((congrMul (eq_of_dvd' hd ha) (.eqRefl k)).eqTrans
    (show Γ ⊢[PRAAx] d*quo a d*k ≐ d*k*quo a d by ipra_ring))

theorem cancel_dvd (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (ha : Γ ⊢[PRAAx] dvd (d*k) (a*k)) : Γ ⊢[PRAAx] dvd d a := by
  have e := eq_of_dvd' (Common.pos_mul hd hk) ha
  refine dvd_of_eq' hd (w := quo (a*k) (d*k)) (Common.mul_cancel_eq hk ?_)
  exact (mul_comm _ _).eqTrans (e.eqTrans (by ipra_ring))

theorem gcd_scale (b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) :
    Γ ⊢[PRAAx] gcd (a*k) (b*k) ≐ gcd a b*k := by
  have hd := gcd_pos (B := b*k) (Common.pos_mul ha hk)
  have hg := gcd_pos (B := b) ha
  have d := gcd_dvd_at hd
  have g := gcd_dvd_at hg
  have pos := Common.pos_mul hg hk
  exact le_antisymm (dvd_le' hd (dvd_scaled_gcd hd d.andE₁ d.andE₂) pos)
    (dvd_le' pos (gcd_greatest' pos (scale_dvd hg hk g.andE₁) (scale_dvd hg hk g.andE₂)) hd)

#print axioms gcd_scale
#print axioms cancel_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.ScaledGcd
