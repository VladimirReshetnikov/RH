import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CofactorInverse
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics

/-! # Detecting a trivial kernel on a cyclic prime-power group

Every nonzero element modulo p^(k+1) generates a subgroup containing
each multiple of p^k. Thus a label that distinguishes even one such
multiple from zero detects the trivial kernel. The only closure law
used is stability of that kernel under taking multiples. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k x y : PTm n}

def scaleToLast (p k x y : PTm n) := pairingWeight p (succ k) k x * quo y (pw p k)
ipra_subst scaleToLast [subst_pairingWeight,quo,pw,subst_ap2]

theorem scale_to_last (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] neg (dvd (pw p (succ k)) x)) (hy : Γ ⊢[PRAAx] dvd (pw p k) y) :
    Γ ⊢[PRAAx] rem (scaleToLast p k x y * x) (pw p (succ k)) ≐ rem y (pw p (succ k)) := by
  have pos : Γ ⊢[PRAAx] x ≐ succ (pred x) := by
    ipra_cases (zero_or_succ x) as [hz,h] with [hx]
    · exact .botE _ (hx.impE (dvd_of_multiple (hz.eqTrans (mul_zero _).eqSymm)))
    · exact h
  have step := pairing_weight_mul_denominator p (succ k) k x hp pos (Valuation.val_le_of_not_dvd hx)
  have hm := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ k))
  refine Prf.eqTrans (rem_of_eq ?_) ((rem_mul_right_congr (quo y (pw p k)) hm step).eqTrans
    (rem_of_eq (factor_of_dvd hy).eqSymm))
  unfold scaleToLast
  ipra_ring

def zeroMultiples (L : PTm 2) (m w x : PTm n) :=
  Fm.all (inst2 L (rem (var 0 * Syn.shift x) (Syn.shift m)) (Syn.shift w) ≐
    Syn.shift (inst2 L zero w))
ipra_subst zeroMultiples [subst_inst2,rem,subst_ap2]

theorem trivial_kernel (L : PTm 2) (w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (detect : Γ ⊢[PRAAx] neg (inst2 L (rem y (pw p (succ k))) w ≐ inst2 L zero w))
    (vanish : Γ ⊢[PRAAx] zeroMultiples L (pw p (succ k)) w x) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) x := by
  ipra_cases (eq_or_ne (rem x (pw p (succ k))) zero) as [hit,miss] with [hp,hy,detect,vanish]
  · exact hit
  · have step := scale_to_last hp miss hy
    refine .botE _ (detect.impE (Prf.eqTrans (congrInst2 L step.eqSymm (.eqRefl _)) ?_))
    ipra_elim vanish at (scaleToLast p k x y) using [zeroMultiples,subst_inst2,rem,subst_ap2]

#print axioms subst_scaleToLast
#print axioms scale_to_last
#print axioms subst_zeroMultiples
#print axioms trivial_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
