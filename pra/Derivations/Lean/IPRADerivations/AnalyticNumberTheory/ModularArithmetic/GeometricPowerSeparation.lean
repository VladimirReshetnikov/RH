import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DyadicPowerSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricSeriesBounds

/-! # Two geometric sums cannot both be powers of the same prime

Each sum is congruent to its length modulo the large power of two.
An upper bound on the sums gives the exponent range in which this
residue can occur only once. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports
open Primes (prime)
open Valuation (val)
open ValuationMul (divisor_of_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b x y r s ℓ u : PTm n}

def avoidsPowers (ℓ x : PTm n) := neg (x ≐ pw ℓ (val ℓ x))

ipra_subst avoidsPowers [Valuation.subst_val]

theorem avoidsPowers_at (u : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) (h : Γ ⊢[PRAAx] avoidsPowers ℓ x) :
    Γ ⊢[PRAAx] neg (dvd x (pw ℓ u)) :=
  .impI (h.wk.impE (divisor_of_power hp.wk .hyp0).andE₁)

theorem distinct_powers (hr : Γ ⊢[PRAAx] le two r) (odd : Γ ⊢[PRAAx] rem r two ≐ one)
    (small : Γ ⊢[PRAAx] lt (succ r) (pw two s)) (hp : Γ ⊢[PRAAx] le two ℓ)
    (less : Γ ⊢[PRAAx] lt (pw ℓ a) (pw ℓ b))
    (high : Γ ⊢[PRAAx] lt (pw ℓ b) (pw two (pw two s)))
    (ha : Γ ⊢[PRAAx] rem (pw ℓ a) (pw two (two*s+s)) ≐ r)
    (hb : Γ ⊢[PRAAx] rem (pw ℓ b) (pw two (two*s+s)) ≐ r) :
    Γ ⊢[PRAAx] Fm.bot := by
  have ord : Γ ⊢[PRAAx] lt a b := by
    ipra_cases (lt_or_le a b) as [yes,no] with [hp,less]
    · exact yes
    exact lt_irrefl _ _ (lt_of_lt_of_le less (pw_le_pw_exp (le_trans Common.one_le_two hp) no))
  have fit : Γ ⊢[PRAAx] lt b (pw two s) := by
    ipra_cases (lt_or_le b (pw two s)) as [yes,no] with [hp,high]
    · exact yes
    exact lt_irrefl _ _ (lt_of_lt_of_le high (le_trans (pw_le_pw_exp Common.one_le_two no) (pw_le_pw b hp)))
  exact DyadicOrder.power_separation r s ℓ a b hr odd small ord fit ha hb

theorem pair_separation (hr : Γ ⊢[PRAAx] le two r) (odd : Γ ⊢[PRAAx] rem r two ≐ one)
    (small : Γ ⊢[PRAAx] lt (succ r) (pw two s)) (hp : Γ ⊢[PRAAx] le two ℓ)
    (less : Γ ⊢[PRAAx] lt x y) (high : Γ ⊢[PRAAx] lt y (pw two (pw two s)))
    (hx : Γ ⊢[PRAAx] rem x (pw two (two*s+s)) ≐ r)
    (hy : Γ ⊢[PRAAx] rem y (pw two (two*s+s)) ≐ r) :
    Γ ⊢[PRAAx] avoidsPowers ℓ x ⋎ avoidsPowers ℓ y := by
  ipra_cases (eq_or_ne x (pw ℓ (val ℓ x))) as [ex,nx] with [hr,odd,small,hp,less,high,hx,hy]
  · refine .orI₂ (.impI ?_)
    exact distinct_powers hr.wk odd.wk small.wk hp.wk (lt_congr ex.wk .hyp0 less.wk)
      (lt_congr .hyp0 (.eqRefl _) high.wk)
      ((congrAp2 remF ex.wk.eqSymm (.eqRefl _)).eqTrans hx.wk)
      ((congrAp2 remF .hyp0 (.eqRefl _)).eqSymm.eqTrans hy.wk)
  exact .orI₁ nx

#print axioms avoidsPowers_at
#print axioms distinct_powers
#print axioms pair_separation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
