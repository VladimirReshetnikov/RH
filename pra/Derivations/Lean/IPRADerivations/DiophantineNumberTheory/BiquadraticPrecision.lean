import IPRADerivations.Algebra.QuadraticTensorEvaluation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootCompatibility
import IPRADerivations.DiophantineNumberTheory.BiquadraticNegativeNorm
import IPRADerivations.DiophantineNumberTheory.SplitPrecision

/-! # Compatibility of the local norm representatives

For fixed p, increasing the precision preserves both quadratic
coefficients modulo the original prime power. In the odd prime
construction, reduce the inverse in the multiplier first, then
compare the two root iterations. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.DiophantineNumberTheory

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse prime_power_inverse_compatible)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root root_compatible)
open LeanProofs.IPRA.QBody
  (congr_add congr_scale congr_refl congr_of_eq congr_trans congr_symm)
open SignedEuclidean (remainder same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace OddPrimeNegativeNorm

theorem scaled_compatible (p m k l : PTm n) (z : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] neg (p ≐ two))
    (hs : Γ ⊢[PRAAx] dvd p (m+one)) (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] remainder (z * factor p l m) (pw p k) ≐ remainder (z * factor p k m) (pw p k) := by
  let t (i : PTm n) := (m+one)*primePowerInverse p (succ i) (two*two*m)
  let r (i : PTm n) := root (t i) i
  let K := pw p k
  have hk := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have v := prime_power_inverse_compatible p _ k l hp (denominator_unit p m hp ho hs) hkl
  have h := root_compatible p (t l) (t k) k l (dvd_mul_all _ hs)
    (Division.rem_mul_congr_all (.eqRefl _) v) hkl
  refine same_residue K _ _ (ZT.ofNat two * z *
    (ZT.ofNat (quo (r k) K) - ZT.ofNat (quo (r l) K))) hk ?_
  ipra_lc [factor,K,r,t] -2 * ZT.toZ Γ z * natEq (Division.add_mul_eq_of_rem_eq h)

#print axioms scaled_compatible

end OddPrimeNegativeNorm

namespace QuadraticNegativeNorm

open FermatTwoSquares (odd_of_prime_ne_two)
open WeightedSquaresSeed (sa sb seed)

theorem compatible (D p k l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ho : Γ ⊢[PRAAx] neg (p ≐ two)) (hn : Γ ⊢[PRAAx] neg (dvd p D))
    (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] QBody.congr (unit D p l) (unit D p k) (pw p k) := by
  have hs : Γ ⊢[PRAAx] dvd p (value D (sa p D) (sb p D)+one) :=
    dvd_congr (add_assoc _ _ _).eqSymm (seed p D hp (odd_of (odd_of_prime_ne_two hp ho)) hn)
  have aux (z : ZT n) := OddPrimeNegativeNorm.scaled_compatible p _ k l z hp ho hs hkl
  exact .andI (aux _) (aux _)

#print axioms compatible

end QuadraticNegativeNorm

namespace BiquadraticNegativeNorm

def agrees (T p k l : PTm n) :=
  QBody.congr (constantPart T p l) (constantPart T p k) (pw p k) ⋏
  QBody.congr (linearPart T p l) (linearPart T p k) (pw p k)

theorem compatible (T p k l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₂ : Γ ⊢[PRAAx] dvd two T) (h₃ : Γ ⊢[PRAAx] dvd (two+one) T)
    (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] agrees T p k l := by
  have hk := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  ipra_rcases eq_or_ne (rem T p) zero as h | h with [hp,h₂,h₃,hk,hkl]
  · have d := SplitNegativeNorm.compatible T p k l hp h hkl
    refine .andI ?_ ?_ <;>
      refine congr_trans (congr_of_eq hk (choose_left _ _ _ h))
        (congr_trans ?_ (congr_symm (congr_of_eq hk (choose_left _ _ _ h))))
    · exact d
    · exact congr_refl
  · have ho := Prf.impI (φ := p ≐ two) (h.wk.impE (dvd_congr_left Prf.hyp0.eqSymm h₂.wk))
    have hn := Prf.impI (φ := dvd p (two+one)) (h.wk.impE (dvd_trans_all Prf.hyp0 h₃.wk))
    have d := QuadraticNegativeNorm.compatible _ _ _ _ hp ho hn hkl
    refine .andI ?_ ?_ <;>
      refine congr_trans (congr_of_eq hk (choose_right _ _ _ h))
        (congr_trans ?_ (congr_symm (congr_of_eq hk (choose_right _ _ _ h))))
    · exact .andI d.andE₁ (.eqRefl _)
    · exact .andI d.andE₂ (.eqRefl _)

def signedAgrees (f : PTm 2) (T p k l j x : PTm n) :=
  QBody.congr (signedConstant f T p l j x) (signedConstant f T p k j x) (pw p k) ⋏
  QBody.congr (signedLinear f T p l j x) (signedLinear f T p k j x) (pw p k)

theorem signed_compatible (f : PTm 2) (T p k l j x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₂ : Γ ⊢[PRAAx] dvd two T) (h₃ : Γ ⊢[PRAAx] dvd (two+one) T)
    (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] signedAgrees f T p k l j x := by
  have hk := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have h := compatible T p k l hp h₂ h₃ hkl
  exact .andI (congr_add hk (congr_scale _ hk h.andE₁) (congr_scale _ hk congr_refl))
    (congr_add hk (congr_scale _ hk h.andE₂) (congr_scale _ hk congr_refl))

#print axioms compatible
#print axioms signed_compatible

end BiquadraticNegativeNorm
end LeanProofs.IPRA.DiophantineNumberTheory
