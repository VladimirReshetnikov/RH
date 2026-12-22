import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderDivides
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! Recover an exact prime-power order from the first congruent
power in a prime-power tower. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPrimePowerOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow pow_of_order_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (divisor_of_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A unit has order p^s if this exponent gives the trivial
residue and the preceding power of p, when defined, does not. -/
theorem exact_order (p g M s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (cop : Γ ⊢[PRAAx] gcd g M ≐ one)
    (hit : Γ ⊢[PRAAx] rem (pw g (pw p s)) M ≐ rem one M)
    (previous : Γ ⊢[PRAAx] le one s ⟶ neg (rem (pw g (pw p (pred s))) M ≐ rem one M)) :
    Γ ⊢[PRAAx] ord g M ≐ pw p s := by
  let O := ord g M
  let e := val p O
  let t := pred s
  have d := order_dvd_of_pow cop hM hit
  have exp := divisor_of_power hp d
  have ge : Γ ⊢[PRAAx] le s e := by
    refine .orE (lt_or_le e s) ?_ Prf.hyp0
    let Δ := lt e s :: Γ
    have less : Δ ⊢[PRAAx] lt e s := Prf.hyp0
    have hOne : Δ ⊢[PRAAx] le one s := le_trans (Common.one_le_succ e) less
    have sPos : Δ ⊢[PRAAx] s ≐ succ t := Common.pos_of_one_le hOne
    have small : Δ ⊢[PRAAx] le e t :=
      Common.le_of_lt_succ (lt_congr (.eqRefl _) sPos less)
    have dSmall : Δ ⊢[PRAAx] dvd O (pw p t) :=
      dvd_congr_left exp.andE₁.wk.eqSymm (Common.pw_dvd_of_le p small)
    exact .botE _ (.impE (.impE previous.wk hOne) (pow_of_order_dvd cop.wk hM.wk dSmall))
  exact exp.andE₁.eqTrans (congrAp2 powF (le_antisymm exp.andE₂ ge) (.eqRefl p))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendPrimePowerOrder
