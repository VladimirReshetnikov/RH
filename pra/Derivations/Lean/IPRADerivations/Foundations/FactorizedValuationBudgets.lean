import IPRADerivations.Foundations.PowerCommutationAndZeroSlack
import IPRADerivations.Core.CertificateTactics

/-! # Factorized valuation combination budgets and pair-divisor bounds

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) collecting general signed-integer valuation combination inequalities,
reassociation identities for blended exponents, and pair-product divisor cutoff
bounds at arbitrary arity `n`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.FactorizedValuationBudgets

open_ipra
open LeanProofs.IPRA.Foundations.ReserveClockAndExceptionBounds (lt_add_succ_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positivity of a binary product `A * B` from `A ≥ 1` and `B ≥ 1`. -/
theorem pair_pos (A B : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (A * B) :=
  Common.one_le_mul _ _ hA hB

/-- Combine three factor valuation bounds into the blended valuation bound for `D · G^u · Z`. -/
theorem blended_valuation_combine (S m u : PTm n) (vD vG vZ eD eG eZ : ZT n)
    (hD : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vD)) (ZT.ofNat m * eD))
    (hG : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vG)) (ZT.ofNat m * eG))
    (hZ : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vZ)) (ZT.ofNat m * eZ)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (vD + ZT.ofNat u * vG + vZ)))
      (ZT.ofNat m * (eD + ZT.ofNat u * eG + eZ)) := by
  ipra_zle zsl hD + 𝔞 u * zsl hG + zsl hZ

/-- Zero-allowance specialization of `blended_valuation_combine`. -/
theorem blended_valuation_zero (S m u : PTm n) (vD vG vZ : ZT n)
    (hD : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vD)) (ZT.ofNat m * ZT.ofNat zero))
    (hG : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vG)) (ZT.ofNat m * ZT.ofNat zero))
    (hZ : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vZ)) (ZT.ofNat m * ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (vD + ZT.ofNat u * vG + vZ)))
      (ZT.ofNat m * ZT.ofNat zero) := by
  ipra_zle zsl hD + 𝔞 u * zsl hG + zsl hZ

/-- Reassociate the blended net exponent `(2·eI - eA) + u·eG + eZ = (2·eI + u·eG + eZ) - eA`. -/
theorem blended_exponent_reassoc (u : PTm n) (eI eG eZ eA : ZT n) :
    Γ ⊢[PRAAx] ZT.eq ((ZT.ofNat two * eI - eA) + ZT.ofNat u * eG + eZ)
      ((ZT.ofNat two * eI + ZT.ofNat u * eG + eZ) - eA) := by
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
  ring

/-- Combine factor valuation bounds directly into the net blended allowance bound. -/
theorem blended_valuation_net (S m u : PTm n) (vD vG vZ eI eG eZ eA : ZT n)
    (hD : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vD)) (ZT.ofNat m * (ZT.ofNat two * eI - eA)))
    (hG : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vG)) (ZT.ofNat m * eG))
    (hZ : Γ ⊢[PRAAx] zle (-(ZT.ofNat S * vZ)) (ZT.ofNat m * eZ)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * (vD + ZT.ofNat u * vG + vZ)))
      (ZT.ofNat m * ((ZT.ofNat two * eI + ZT.ofNat u * eG + eZ) - eA)) := by
  ipra_zle zsl hD + 𝔞 u * zsl hG + zsl hZ

/-- Any prime bounded by a pair product `A * B` lies strictly below `N + succ (A * B)`. -/
theorem lt_add_succ_pair (p N A B : PTm n) (h : Γ ⊢[PRAAx] le p (A * B)) :
    Γ ⊢[PRAAx] lt p (N + succ (A * B)) :=
  lt_add_succ_of_le p N (A * B) h

/-- Scale a signed integer inequality on the left by any natural multiplier `m`. -/
theorem zle_mul_nonneg_of_le (m : PTm n) (x y : ZT n) (h : Γ ⊢[PRAAx] zle x y) :
    Γ ⊢[PRAAx] zle (ZT.ofNat m * x) (ZT.ofNat m * y) := by
  ipra_zle 𝔞 m * zsl h

#print axioms pair_pos
#print axioms blended_valuation_combine
#print axioms blended_valuation_zero
#print axioms blended_exponent_reassoc
#print axioms blended_valuation_net
#print axioms lt_add_succ_pair
#print axioms zle_mul_nonneg_of_le

end LeanProofs.IPRA.Foundations.FactorizedValuationBudgets
