import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkConditions

/-! # The level bound for the two gauges

The upper level comparison, together with the prime interval,
bounds N directly in terms of the base and the frame size. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkConditions (tests)
open SpreadLinkRatio (places lifts combined)
open SpreadLinkRoot (weights)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b q r N k f ρ w u H P Q : PTm n}

theorem level_bound (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (cap : Γ ⊢[PRAAx] le
      (pw N (two*f)*pw b (num 14*f)*pw (combined one Q ρ f) two)
      (pw (pw (q*r) (places ρ f)*combined (weights b w u f) P ρ f) two)) :
    Γ ⊢[PRAAx] le N (pw b (num 60*succ ρ)) := by
  unfold tests at arith
  ipra_rcases arith as ⟨rg,_,hq,hp,ha,_,_,_,_,_⟩
  have hb := le_trans (pw_one_le Common.one_le_two _) rg.andE₁
  have hf := rg.andE₂.andE₂.andE₂.andE₁
  have hm := (SpreadLinkFilling.guards _ _ _ _ _ _ _ rg).andE₂.andE₂.andE₂.andE₁
  have low := Common.mul_le_mul (pw_le_pw (places ρ f) hm)
    (Common.mul_le_mul (pw_le_pw (lifts ρ) (le_congr (.eqRefl _) (Common.mul_one_right _) ha))
      (pw_le_pw (places ρ f) hp))
  unfold combined at cap
  ipra_rw [pw_base_one,one_mul] at cap
  have top := le_trans cap (pw_le_pw two low)
  have e : Γ ⊢[PRAAx] le ((num 23*places ρ f+(f*lifts ρ+places ρ f))*two)
      (num 60*succ ρ*(two*f)+num 14*f) := by
    unfold places lifts
    ipra_le!
  apply PowerTactics.pt_le_of_pw_le_pw (Common.one_le_mul _ _ Common.one_le_two hf)
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (pw_one_le hb (num 14*f))
    (pw_one_le (pw_one_le hq (places ρ f)) two))
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _) top) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw (pw Q (places ρ f)) two) (pw_le_pw_exp hb e))

#print axioms level_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
