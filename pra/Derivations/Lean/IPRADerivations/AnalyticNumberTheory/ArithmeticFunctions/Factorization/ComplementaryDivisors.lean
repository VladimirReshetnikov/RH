import IPRADerivations.Foundations.GcdSubstitution
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ScaledGcd
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.EvalTactics

/-! # Common multiples of two divisors in one period

For P = a·x = b·y, the number of simultaneous multiples of a
and b in [0,P) is gcd(x,y). Scaling gcd gives the symmetry
between this count and the one for the complementary pair. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ComplementaryDivisors

open_ipra exports
open ScaledGcd

variable {n : ℕ} {Γ : List (Fm PTm n)} {P a b x y u : PTm n}

theorem multiple_mask (u : PTm n) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (e : Γ ⊢[PRAAx] P ≐ a*x) :
    Γ ⊢[PRAAx] eqb (rem u a) zero ≐ eqb (rem (x*u) P) zero := by
  have hx := pos_of_eq_mul hp e
  have ha := pos_of_eq_mul hp (e.eqTrans (mul_comm _ _))
  ipra_cases (eq_or_ne (rem u a) zero) as [ok,bad] with [hx,ha,e]
  · have d := dvd_congr_left e.eqSymm (scale_dvd ha hx ok)
    exact (eqb_of_eq ok).eqTrans (eqb_of_eq (dvd_congr (mul_comm _ _) d)).eqSymm
  refine (eqb_of_ne bad).eqTrans (eqb_of_ne (.impI ?_)).eqSymm
  exact bad.wk.impE (cancel_dvd ha.wk hx.wk (dvd_congr_left e.wk (dvd_congr (mul_comm _ _) .hyp0)))

private theorem forward {z g : PTm n} (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hg : Γ ⊢[PRAAx] g ≐ succ (pred g))
    (div : Γ ⊢[PRAAx] dvd P (g*u)) (h : Γ ⊢[PRAAx] dvd g z) :
    Γ ⊢[PRAAx] dvd P (z*u) := by
  have e := eq_of_dvd' hg h
  refine dvd_congr ?_ (dvd_mul' hp (quo z g) div)
  exact Prf.eqTrans (by ipra_ring) (congrMul e.eqSymm (.eqRefl _))

theorem gcd_mask (u : PTm n) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a*x) (ey : Γ ⊢[PRAAx] P ≐ b*y) :
    Γ ⊢[PRAAx] eqb (rem u a) zero * eqb (rem u b) zero ≐ eqb (rem (gcd x y*u) P) zero := by
  have hx := pos_of_eq_mul hp ex
  have hg := gcd_pos (B := y) hx
  have parts := gcd_dvd_at hg
  refine (congrMul (multiple_mask _ hp ex) (multiple_mask _ hp ey)).eqTrans ?_
  ipra_cases (eq_or_ne (rem (gcd x y*u) P) zero) as [div,miss] with [hp,hg,parts]
  · have left := forward hp hg div parts.andE₁
    have right := forward hp hg div parts.andE₂
    exact (congrMul (eqb_of_eq left) (eqb_of_eq right)).eqTrans
      ((one_mul _).eqTrans (eqb_of_eq div).eqSymm)
  refine Prf.eqTrans ?_ (eqb_of_ne miss).eqSymm
  ipra_cases (eq_or_ne (rem (x*u) P) zero) as [dx,nx] with [hp,miss]
  · exact mul_eq_zero_of_right (eqb_of_ne (.impI (miss.wk.impE (dvd_scaled_gcd hp.wk dx.wk .hyp0))))
  exact mul_eq_zero_of_left (eqb_of_ne nx)

def both : PTm 2 :=
  eqb (rem (var 0) (fstT (var 1))) zero * eqb (rem (var 0) (sndT (var 1))) zero

def count (P a b : PTm n) := ap2 (sumF both) P (pairT a b)

ipra_subst count

theorem both_at (u a b : PTm n) :
    Γ ⊢[PRAAx] inst2 both u (pairT a b) ≐ eqb (rem u a) zero * eqb (rem u b) zero := by
  ipra_eval [both]

def modulus (P x y : PTm n) := quo P (gcd x y)

theorem subst_modulus {r : ℕ} (σ : Fin n → PTm r) (P x y : PTm n) :
    Syn.subst σ (modulus P x y) = modulus (Syn.subst σ P) (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [modulus,quo,subst_ap2,Foundations.GcdSubstitution.subst_gcd]

theorem modulus_spec (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a*x) (y : PTm n) :
    Γ ⊢[PRAAx] P ≐ modulus P x y*gcd x y := by
  have hg := gcd_pos (B := y) (pos_of_eq_mul hp ex)
  have dx := dvd_of_eq' (pos_of_eq_mul hp ex) (ex.eqTrans (mul_comm _ _))
  have dg := dvd_trans' hg (pos_of_eq_mul hp ex) (gcd_dvd_at hg).andE₁ dx
  exact (eq_of_dvd' hg dg).eqTrans (mul_comm _ _)

theorem count_eq (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a*x) (ey : Γ ⊢[PRAAx] P ≐ b*y) :
    Γ ⊢[PRAAx] count P a b ≐ gcd x y := by
  have dec := modulus_spec hp ex y
  have hq := pos_of_eq_mul hp (dec.eqTrans (mul_comm _ _))
  refine Prf.eqTrans ?_ ((Totient.count_multiples hq).eqTrans
    (Totient.quo_eq hq (congrAdd dec (.eqRefl _)) (Totient.pred_lt hq)))
  unfold count
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] with [hp,ex,ey] using [subst_modulus]
  rw [Totient.inst2_mul]
  exact (both_at _ _ _).eqTrans ((gcd_mask _ hp ex ey).eqTrans (multiple_mask _ hp (modulus_spec hp ex _)).eqSymm)

#print axioms count_eq

theorem count_swap (P a b : PTm n) : Γ ⊢[PRAAx] count P a b ≐ count P b a := by
  unfold count
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_h]
  exact (both_at _ _ _).eqTrans ((mul_comm _ _).eqTrans (both_at _ _ _).eqSymm)

theorem duality (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a*x) (ey : Γ ⊢[PRAAx] P ≐ b*y) :
    Γ ⊢[PRAAx] x*y*count P x y ≐ P*count P a b := by
  have hx := pos_of_eq_mul hp ex
  have hy := pos_of_eq_mul hp ey
  have ea := ex.eqTrans (mul_comm _ _)
  have eb := ey.eqTrans (mul_comm _ _)
  have ha := pos_of_eq_mul hp ea
  refine (congrMul (.eqRefl _) (count_eq hp ea eb)).eqTrans
    (Prf.eqTrans ?_ (congrMul (.eqRefl _) ((count_swap _ _ _).eqTrans (count_eq hp ey ex)).eqSymm))
  refine (mul_comm _ _).eqTrans ((gcd_scale b ha (Common.pos_mul hx hy)).eqSymm.eqTrans
    (Prf.eqTrans ?_ ((gcd_scale x hy hp).eqTrans (mul_comm _ _))))
  have left : Γ ⊢[PRAAx] a*(x*y) ≐ y*P := by
    exact Prf.eqTrans (by ipra_ring) (congrMul (.eqRefl y) ex.eqSymm)
  have right : Γ ⊢[PRAAx] b*(x*y) ≐ x*P := by
    exact Prf.eqTrans (by ipra_ring) (congrMul (.eqRefl x) ey.eqSymm)
  ipra_rw [left,right] using [Foundations.GcdSubstitution.subst_gcd]

#print axioms duality


end LeanProofs.IPRA.AnalyticNumberTheory.ComplementaryDivisors
