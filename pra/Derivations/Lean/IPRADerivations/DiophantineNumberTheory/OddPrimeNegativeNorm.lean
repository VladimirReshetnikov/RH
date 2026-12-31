import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootLift
import IPRADerivations.DiophantineNumberTheory.FourSquaresSeed
import IPRADerivations.Foundations.SignedRowCongruence

/-! # A norm of −1 modulo every power of an odd prime

For any m ≡ −1 mod p, take t = (m+1)/(4m) modulo p^k. Since p divides t,
the nilpotent root r of r − r² = t gives m(1−2r)² ≡ −1. Thus one
common multiplier lifts both coordinates of a sum of squares. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.DiophantineNumberTheory.OddPrimeNegativeNorm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse subst_primePowerInverse prime_power_inverse prime_not_dvd_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root lift)
open SignedEuclidean (remainder remainder_congr same_residue)
open FourSquaresSeed (sa sb)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Computing the inverse at precision k+1 includes k = 0 without a branch. -/
def factor (p k m : PTm n) : ZT n :=
  let v := primePowerInverse p (succ k) (two*two*m)
  ZT.ofNat one - ZT.ofNat (two * root ((m+one)*v) k)

ipra_subst factor {l} [ZT.subst_sub,ZT.subst_ofNat,subst_root,subst_primePowerInverse,two]

theorem denominator_unit (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ho : Γ ⊢[PRAAx] neg (p ≐ two)) (hs : Γ ⊢[PRAAx] dvd p (m+one)) :
    Γ ⊢[PRAAx] neg (dvd p (two*two*m)) := by
  have h2 := Common.not_dvd_of_lt Common.one_le_two
    (Order.lt_of_le_of_ne hp.andE₁ (Order.ne_symm ho))
  refine prime_not_dvd_mul hp (prime_not_dvd_mul hp h2 h2) (.impI ?_)
  apply (Common.not_dvd_one hp.andE₁).wk.impE
  exact (rem_add_of_dvd one (y := m) Prf.hyp0).eqSymm.eqTrans
    ((rem_of_eq (add_comm one m)).eqTrans hs.wk)

private theorem balance (P m r v : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hr : Γ ⊢[PRAAx] rem (r*r+(m+one)*v) P ≐ rem r P)
    (hv : Γ ⊢[PRAAx] rem (v*(two*two*m)) P ≐ rem one P) :
    let c := ZT.ofNat one - ZT.ofNat (two*r)
    Γ ⊢[PRAAx] remainder (ZT.ofNat m * (c*c)) P ≐ remainder (-ZT.ofNat one) P := by
  intro c
  let q (x y : PTm n) := ZT.ofNat (quo x P) - ZT.ofNat (quo y P)
  refine same_residue P _ _ (ZT.ofNat (two*two*m) * q (r*r+(m+one)*v) r -
    ZT.ofNat (m+one) * q (v*(two*two*m)) one) hP ?_
  ipra_lc [c,q] 4 * 𝔞 m * natEq (Division.add_mul_eq_of_rem_eq hr) -
    (𝔞 m + 1) * natEq (Division.add_mul_eq_of_rem_eq hv)

theorem factor_norm (p k m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ho : Γ ⊢[PRAAx] neg (p ≐ two)) (hs : Γ ⊢[PRAAx] dvd p (m+one)) :
    Γ ⊢[PRAAx] remainder (ZT.ofNat m * (factor p k m * factor p k m)) (pw p k) ≐
      remainder (-ZT.ofNat one) (pw p k) := by
  let v := primePowerInverse p (succ k) (two*two*m)
  have hk := Common.one_le_succ (Γ := Γ) k
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hv := prime_power_inverse p _ _ hp hk (denominator_unit p m hp ho hs)
  have h1 := (Division.div_mod_of_lt (x := one) (Common.pos_of_two_le hq) hq).andE₂
  have hr := lift ((m+one)*v) k _ (Common.pw_dvd_of_dvd k (dvd_mul_all v hs))
  exact balance _ m _ v (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    hr.andE₁ (rem_congr_of_dvd (dvd_of_multiple (pw_succ p k)) (hv.eqTrans h1.eqSymm))

def seedNorm (p : PTm n) := sa p * sa p + sb p * sb p

def realPart (p k : PTm n) := ZT.ofNat (sa p) * factor p k (seedNorm p)
def imagPart (p k : PTm n) := ZT.ofNat (sb p) * factor p k (seedNorm p)

ipra_subst [realPart,imagPart] [ZT.subst_mul,ZT.subst_ofNat,subst_factor,seedNorm,sa,sb,
  FourSquaresSeed.sI,FourSquaresSeed.sJ,FourSquaresSeed.jv,Pigeonhole.phpI,Pigeonhole.firstMatch,
  Pigeonhole.phpJ,Search.mu,subst_pairT,subst_ap2,half,subst_ap1]

theorem norm_negative (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ho : Γ ⊢[PRAAx] neg (p ≐ two)) :
    Γ ⊢[PRAAx] remainder (realPart p k * realPart p k + imagPart p k * imagPart p k) (pw p k) ≐
      remainder (-ZT.ofNat one) (pw p k) := by
  have odd : Γ ⊢[PRAAx] par p ≐ one := by
    refine .orE (par_cases p) ?_ Prf.hyp0
    exact .botE _ (ho.wk.impE (prime_eq_of_dvd hp.wk (le_refl two)
      (dvd_of_eq (even_of Prf.hyp0))).eqSymm)
  have hs : Γ ⊢[PRAAx] dvd p (seedNorm p + one) :=
    dvd_congr (add_assoc _ _ _).eqSymm (FourSquaresSeed.seed hp (odd_of odd)).andE₁
  refine Prf.eqTrans ?_ (factor_norm p k _ hp ho hs)
  refine remainder_congr (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) ?_
  ipra_lc [realPart,imagPart,seedNorm]

#print axioms subst_factor
#print axioms denominator_unit
#print axioms factor_norm
#print axioms subst_realPart
#print axioms subst_imagPart
#print axioms norm_negative

end LeanProofs.IPRA.DiophantineNumberTheory.OddPrimeNegativeNorm
