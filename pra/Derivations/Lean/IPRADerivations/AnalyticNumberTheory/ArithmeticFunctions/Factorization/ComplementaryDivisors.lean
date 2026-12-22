import IPRADerivations.Foundations.GcdSubstitution
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ScaledGcd
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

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

theorem gcd_mask (u : PTm n) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a*x) (ey : Γ ⊢[PRAAx] P ≐ b*y) :
    Γ ⊢[PRAAx] eqb (rem u a) zero * eqb (rem u b) zero ≐ eqb (rem (gcd x y*u) P) zero := by
  have parts := Gcd.gcd_dvd_all (Γ := Γ) x y
  refine (congrMul (multiple_mask _ hp ex) (multiple_mask _ hp ey)).eqTrans ?_
  ipra_cases (eq_or_ne (rem (gcd x y*u) P) zero) as [div,miss] with [hp,parts]
  · have left := dvd_trans_all div (dvd_mul_pair parts.andE₁ (dvd_refl u))
    have right := dvd_trans_all div (dvd_mul_pair parts.andE₂ (dvd_refl u))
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

theorem modulus_spec (_hp : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ex : Γ ⊢[PRAAx] P ≐ a*x) (y : PTm n) :
    Γ ⊢[PRAAx] P ≐ modulus P x y*gcd x y := by
  have dx := dvd_of_multiple (ex.eqTrans (mul_comm _ _))
  exact (factor_of_dvd (dvd_trans_all (Gcd.gcd_dvd_all x y).andE₁ dx)).eqTrans (mul_comm _ _)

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
  have ea := ex.eqTrans (mul_comm _ _)
  have eb := ey.eqTrans (mul_comm _ _)
  refine (congrMul (.eqRefl _) (count_eq hp ea eb)).eqTrans
    (Prf.eqTrans ?_ (congrMul (.eqRefl _) (count_eq hp ex ey).eqSymm))
  refine (Gcd.gcd_mul_left _ _ _).eqSymm.eqTrans (Prf.eqTrans ?_ (Gcd.gcd_mul_left P x y))
  refine (Gcd.gcd_comm _ _).eqTrans (Gcd.congrGcd ?_ ?_)
  · exact Prf.eqTrans (by ipra_ring) (congrMul ey.eqSymm (.eqRefl x))
  · exact Prf.eqTrans (by ipra_ring) (congrMul ex.eqSymm (.eqRefl y))

#print axioms duality


end LeanProofs.IPRA.AnalyticNumberTheory.ComplementaryDivisors
