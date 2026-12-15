import IPRADerivations.Combinatorics.KummerCarries
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit

/-! # Legendre's bound with a specified digit budget

Truncate the sum at any L with m < p^L. The estimate loses at most L
digits, including for nonstandard degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.LegendreBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dm dB dB_at qB' quo_small telescope)
open LeanProofs.IPRA.Combinatorics.LegendreFact (legendre_fact)
open LeanProofs.IPRA.Combinatorics.KummerCarries (Qs_ext)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Valuation (val pw_pos')
open ValuationMul (p_pos)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digit_budget (p L m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (ap2 (sumF Combinatorics.LegendreDigits.dB) L (pairT p m)) (L*monus p one) := by
  apply sum_le_uniform_bound
  have h₂ := hp.andE₁
  ipra_enter [_hi] with [h₂]
  have pos := p_pos h₂
  have digit := (dm pos (quo (Syn.shift m) (pw (Syn.shift p) (var 0)))).andE₂
  refine le_congr (dB_at _ _ _).eqSymm (.eqRefl _) ?_
  have bound := eq_add_of_le (le_trans Common.one_le_two h₂)
  exact Common.le_of_lt_succ (le_congr (.eqRefl _) (bound.eqTrans (by ipra_ring)) digit)

theorem quotient_prefix (p L m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (ap2 (sumF qB') L (pairT p m)) (val p (fact m)) := by
  have eq := (legendre_fact hp m).eqTrans ((Qs_ext hp.andE₁ L).eqSymm.eqTrans
    ((congrAp2 (sumF qB') (add_comm m L) (.eqRefl _)).eqTrans (sum_split qB' L m (pairT p m))))
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)

theorem factorial_lower (p L m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt m (pw p L)) :
    Γ ⊢[PRAAx] le m (monus p one*(val p (fact m)+L)) := by
  have pos := p_pos hp.andE₁
  have tail := quo_small (pw_pos' pos L) small
  ipra_le sl (digit_budget p L m hp) + 𝔞 (monus p one)*sl (quotient_prefix p L m hp)
    with natEq tail - natEq (telescope pos L m)

#print axioms digit_budget
#print axioms quotient_prefix
#print axioms factorial_lower

end LeanProofs.IPRA.Combinatorics.LegendreBounds
