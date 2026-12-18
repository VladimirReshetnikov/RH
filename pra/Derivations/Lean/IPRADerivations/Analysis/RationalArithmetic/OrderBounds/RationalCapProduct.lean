import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteRatio
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors

/-! # Transfer an absolute cap along a divisibility of products -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_ofNat)
open LeanProofs.IPRA.Foundations.GapDecision renaming zabs_mul → abs_product
open RationalArithmetic (multiply)
open RationalNormalForm (denominator_positive)
open RationalPositiveCover (top bottom positive_parts)
open RationalRepresentations (represents_multiply represents_self)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q v x U V : PTm n}

theorem cap_product (hq : Γ ⊢[PRAAx] nonzero q)
    (h : Γ ⊢[PRAAx] absoluteCap (top q) (bottom q) v U V) :
    Γ ⊢[PRAAx] absoluteCap one one (multiply q v) U V := by
  have parts := positive_parts hq
  have prod := represents_multiply q v _ _ _ _ (represents_self (Γ := Γ) q) (represents_self v)
  have eq := zabs_congr (ZT.toZ_eq prod)
  ipra_rw [abs_product _ _,abs_product _ _,abs_product _ _,zabs_ofNat _,zabs_ofNat _] at eq
  unfold absoluteCap at h ⊢
  ipra_rw [parts.andE₁,parts.andE₂] at h
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (denominator_positive q) (denominator_positive v))
  ipra_le 𝔞 (denominatorOf (multiply q v)) * sl h with 𝔞 V * natEq eq

theorem cap_of_product_dvd (hq : Γ ⊢[PRAAx] nonzero q) (hv : Γ ⊢[PRAAx] nonzero v)
    (hx : Γ ⊢[PRAAx] nonzero x)
    (div : Γ ⊢[PRAAx] dvd (absCross x (multiply q v)) (absCross (multiply q v) x))
    (h : Γ ⊢[PRAAx] absoluteCap (top q) (bottom q) v U V) :
    Γ ⊢[PRAAx] absoluteCap one one x U V := by
  have nz := (value_multiply _ q v prime_two hq hv).andE₁
  exact cap_mono (dvd_le' (Common.pos_of_one_le (absCross_positive _ hx)) div
    (Common.pos_of_one_le (absCross_positive _ nz))) (cap_product hq h)

#print axioms cap_product
#print axioms cap_of_product_dvd

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
