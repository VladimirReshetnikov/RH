import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.Core.PredecessorBounds

/-!
# Cancelling factors in congruences modulo prime powers

A positive factor costs its valuation in precision. For factorials up to
`(N − 1)!` that single valuation bounds the loss at every index below `N`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cancel_residue_factor_of_le {p k v d x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le (val p d) v)
    (eq : Γ ⊢[PRAAx] rem (x * d) (pw p (k + v)) ≐ rem (y * d) (pw p (k + v)))
    (hxy : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k) := by
  have split := eq_add_of_le hxy
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (k + v)
  have multiple : Γ ⊢[PRAAx] dvd (pw p (k + v)) (monus y x * d) := by
    refine (rem_of_balanced_add pos ?_ (zero_add (x * d)) (.eqRefl _) eq.eqSymm).eqTrans (rem_zero _)
    ipra_lc -𝔞 d * natEq split
  exact (rem_add_of_dvd x (cancel_factor hp hd hv multiple)).eqSymm.eqTrans (rem_of_eq split.eqSymm)

/-- Cancelling a common positive factor modulo `p^(k + v)` leaves at least
`k` digits whenever the factor's valuation is at most `v`. -/
theorem cancel_residue_factor {p k v d x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le (val p d) v)
    (eq : Γ ⊢[PRAAx] rem (x * d) (pw p (k + v)) ≐ rem (y * d) (pw p (k + v))) :
    Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k) :=
  .orE (le_total x y)
    (cancel_residue_factor_of_le hp.wk hd.wk hv.wk eq.wk Prf.hyp0)
    (cancel_residue_factor_of_le hp.wk hd.wk hv.wk eq.eqSymm.wk Prf.hyp0).eqSymm

/-- A single precision suffices to cancel any `i!` with `i < N`. -/
theorem cancel_factorial {p k N i x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i N)
    (eq : Γ ⊢[PRAAx] rem (x * fact i) (pw p (k + val p (fact (pred N)))) ≐
      rem (y * fact i) (pw p (k + val p (fact (pred N))))) :
    Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k) := by
  refine cancel_residue_factor hp (Primes.factorial_positive i) ?_ eq
  exact Valuation.exponent_le_of_dvd hp.andE₁ (Primes.fact_pos (pred N))
    (dvd_trans_all Valuation.val_dvd (dvd_of_multiple (Primes.fact_dvd_fact (Common.le_pred_of_lt hi))))

#print axioms cancel_residue_factor
#print axioms cancel_factorial

end LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul
