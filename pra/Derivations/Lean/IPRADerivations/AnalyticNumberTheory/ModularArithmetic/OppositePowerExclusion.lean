import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPowerPeriod
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Excluding minus one from the powers of an involution

If p² is one modulo D > 2, every power reduces to one or p.
Thus checking p alone detects whether any power gives minus one.
For p congruent to seven modulo sixteen, no power gives minus
one modulo any multiple of sixteen. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.OddPowerPeriod

open_ipra
open LeanProofs.IPRA.Division (rem_add_congr_all rem_mul_congr_all)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem miss_of_congr {x y D : PTm n} (same : Γ ⊢[PRAAx] rem x D ≐ rem y D)
    (miss : Γ ⊢[PRAAx] neg (dvd D (y+one))) : Γ ⊢[PRAAx] neg (dvd D (x+one)) :=
  let h := rem_add_congr_all same (.eqRefl (rem one D))
  .impI (miss.wk.impE (h.eqSymm.wk.eqTrans .hyp0))

theorem no_opposite_power (p D e : PTm n) (large : Γ ⊢[PRAAx] lt two D)
    (sq : Γ ⊢[PRAAx] rem (p*p) D ≐ rem one D) (miss : Γ ⊢[PRAAx] neg (dvd D (p+one))) :
    Γ ⊢[PRAAx] neg (dvd D (pw p e+one)) := by
  ipra_cases (even_or_odd e) as [ev,od] with [large,sq,miss]
  · have same := (rem_of_eq (M := D) (congrAp2 powF ev (.eqRefl p))).eqTrans
      (even_power p D (half e) sq)
    have low := lt_congr (succ_eq_add_one one) (.eqRefl _) large
    exact miss_of_congr same (Common.not_dvd_of_lt (le_add_left one one) low)
  · have exp := od.eqTrans (succ_eq_add_one _).eqSymm
    have same := (rem_of_eq (M := D) (congrAp2 powF exp (.eqRefl p))).eqTrans
      (odd_power p D (half e) sq)
    exact miss_of_congr same miss

theorem no_hit_of_seven (p q e : PTm n)
    (h16 : Γ ⊢[PRAAx] dvd (num 16) q) (h7 : Γ ⊢[PRAAx] rem p (num 16) ≐ num 7) :
    Γ ⊢[PRAAx] neg (dvd q (pw p e+one)) := by
  have small : Γ ⊢[PRAAx] lt (num 7) (num 16) := by ipra_le!
  have z := (Division.div_mod_of_lt (Common.pos_of_one_le (by ipra_le!)) small).andE₂
  have same := h7.eqTrans z.eqSymm
  have sq : Γ ⊢[PRAAx] rem (p*p) (num 16) ≐ rem one (num 16) := by
    refine (rem_mul_congr_all same same).eqTrans
      ((rem_of_eq ?_).eqTrans (Division.rem_add_mul one (num 16) (num 3)))
    ipra_ring
  have miss := miss_of_congr same (Common.not_dvd_of_lt (le_add_left one _) (by ipra_le!))
  have no := no_opposite_power p (num 16) e (by ipra_le!) sq miss
  exact .impI (no.wk.impE (dvd_trans_all h16.wk .hyp0))

#print axioms no_opposite_power
#print axioms no_hit_of_seven

end LeanProofs.IPRA.AnalyticNumberTheory.OddPowerPeriod
