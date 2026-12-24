import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Core.Conjunction
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Testing and multiplying positive coprime factorizations

The quotient is computed from the proposed divisor and dividend.
A single zero test checks the four conditions, including exact division. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (factorial_quotient)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left coprime_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r s a b u C : PTm n}

def good (s a : PTm n) : Fm PTm n :=
  le one s ⋏ (le one (quo a s) ⋏ ((a ≐ s*quo a s) ⋏ (gcd s (quo a s) ≐ one)))

def indicator (s a : PTm n) : PTm n :=
  eqb ((monus one s + monus one (quo a s)) +
    (rem a s + monus one (eqb (gcd s (quo a s)) one))) zero

ipra_subst good [↓Gcd.subst_gcd, quo, subst_ap2]
ipra_subst indicator [↓Gcd.subst_gcd, quo, rem, subst_ap2, subst_eqb]

theorem good_of_split (hs : Γ ⊢[PRAAx] le one s) (hu : Γ ⊢[PRAAx] le one u)
    (eq : Γ ⊢[PRAAx] a ≐ s*u) (cop : Γ ⊢[PRAAx] gcd s u ≐ one) :
    Γ ⊢[PRAAx] good s a := by
  have q := Division.quo_eq_mul (Common.pos_of_one_le hs) eq
  exact ipra_and [hs, le_congr (.eqRefl one) q.eqSymm hu, factor_of_dvd (dvd_of_multiple eq),
    (Gcd.congrGcd (.eqRefl s) q).eqTrans cop]

theorem good_one : Γ ⊢[PRAAx] good (one : PTm n) one :=
  good_of_split (le_refl one) (le_refl one) (one_mul one).eqSymm (coprime_one one)

theorem indicator_cases (s a : PTm n) :
    Γ ⊢[PRAAx] (indicator s a ≐ zero) ⋎ (indicator s a ≐ one) := by
  unfold indicator
  exact Common.eqb_zero_or_one _ _

theorem good_of_indicator (h : Γ ⊢[PRAAx] indicator s a ≐ one) :
    Γ ⊢[PRAAx] good s a := by
  unfold indicator at h
  have e := Common.eq_of_eqb h
  have pos := Common.add_eq_zero_left e
  have split := Common.add_eq_zero_right e
  exact ipra_and [Common.add_eq_zero_left pos, Common.add_eq_zero_right pos,
    factor_of_dvd (Common.add_eq_zero_left split),
    Common.eq_of_eqb_compl_zero (Common.add_eq_zero_right split)]

theorem indicator_of_good (h : Γ ⊢[PRAAx] good s a) :
    Γ ⊢[PRAAx] indicator s a ≐ one := by
  unfold indicator
  have pos := congrAdd h.andE₁ h.andE₂.andE₁
  have split := congrAdd (dvd_of_multiple h.andE₂.andE₂.andE₁)
    (Common.eqb_compl_zero_of_eq h.andE₂.andE₂.andE₂)
  exact eqb_of_eq ((congrAdd pos split).eqTrans (by ipra_ring))

theorem indicator_iff (s a : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (indicator s a ≐ one) (good s a) :=
  .iffI (.impI (good_of_indicator Prf.hyp0)) (.impI (indicator_of_good Prf.hyp0))

theorem indicator_zero_iff (s a : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (indicator s a ≐ zero) (neg (good s a)) := by
  refine .iffI (.impI (.impI ?_)) (.impI (.orE (indicator_cases s a) Prf.hyp0 ?_))
  · exact succ_ne_zero ((indicator_of_good Prf.hyp0).eqSymm.eqTrans Prf.hyp1)
  · exact .botE _ (.impE Prf.hyp1 (good_of_indicator Prf.hyp0))

theorem mul_split (hr : Γ ⊢[PRAAx] good r a) (hs : Γ ⊢[PRAAx] good s b) :
    Γ ⊢[PRAAx] a*b ≐ (r*s)*(quo a r*quo b s) :=
  (congrMul hr.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₁).eqTrans (by ipra_ring)

/-- Each divisor divides C!, so it is coprime to both quotients. -/
theorem mul (hr : Γ ⊢[PRAAx] good r a) (hs : Γ ⊢[PRAAx] good s b)
    (br : Γ ⊢[PRAAx] le r C) (bs : Γ ⊢[PRAAx] le s C)
    (cleanR : Γ ⊢[PRAAx] gcd (quo a r) (fact C) ≐ one)
    (cleanS : Γ ⊢[PRAAx] gcd (quo b s) (fact C) ≐ one) :
    Γ ⊢[PRAAx] good (r*s) (a*b) ⋏ (gcd (quo (a*b) (r*s)) (fact C) ≐ one) := by
  have clean := coprime_mul_left cleanR cleanS
  have small {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (bd : Γ ⊢[PRAAx] le d C) :
      Γ ⊢[PRAAx] gcd d (quo a r*quo b s) ≐ one :=
    Gcd.coprime_divisors (Gcd.coprime_symm clean)
      (dvd_of_multiple (factorial_quotient d C hd bd).eqSymm) (dvd_refl _)
  have cop := coprime_mul_left (small hr.andE₁ br) (small hs.andE₁ bs)
  have pos := Common.one_le_mul r s hr.andE₁ hs.andE₁
  have posQ := Common.one_le_mul _ _ hr.andE₂.andE₁ hs.andE₂.andE₁
  have split := mul_split hr hs
  have q := Division.quo_eq_mul (Common.pos_of_one_le pos) split
  exact .andI (good_of_split pos posQ split cop)
    ((Gcd.congrGcd q (.eqRefl (fact C))).eqTrans clean)

#print axioms good_of_split
#print axioms indicator_cases
#print axioms indicator_iff
#print axioms indicator_zero_iff
#print axioms mul

end LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor
