import IPRADerivations.Combinatorics.WeightedTests.SpreadComparisonSlack

/-! # Separate the contribution of matching links from mixed terms

The main contribution and the norm of the sum may use different
denominators. Only an upper bound for mixed terms is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mixed_charge {T D I P L Q F C A : PTm n}
    (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le D T)
    (size : Γ ⊢[PRAAx] le (P*I) A)
    (pairs : Γ ⊢[PRAAx] le (T*(Q*L)) (T*(F*C)+Q*(F*I))) :
    Γ ⊢[PRAAx] le (D*(Q*(P*L))) (D*(F*(P*C))+Q*(F*A)) := by
  apply Common.mul_cancel_le ht
  ipra_le 𝔞 D*𝔞 P*sl pairs + 𝔞 D*𝔞 Q*𝔞 F*sl size + 𝔞 Q*𝔞 F*𝔞 A*sl hd

theorem mixed_terms {a c P L F B Q A T : PTm n}
    (ht : Γ ⊢[PRAAx] le one T) (hq : Γ ⊢[PRAAx] le one Q)
    (room : Γ ⊢[PRAAx] le (two*a) T)
    (main : Γ ⊢[PRAAx] le (a*(P*B)) (c*(Q*A)))
    (mixed : Γ ⊢[PRAAx] le (T*(Q*(P*L))) (T*(F*(P*B))+Q*(F*A))) :
    Γ ⊢[PRAAx] le (two*(a*(P*L))) ((two*c+one)*(F*A)) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ ht hq)
  ipra_le 2*𝔞 a*sl mixed + 2*𝔞 T*𝔞 F*sl main + 𝔞 Q*𝔞 F*𝔞 A*sl room

theorem mixed_room {b : PTm n} (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (two*pw b (num 4)) (pw b (num 40)) ⋏ le (two*num 8) (pw b (num 40)) := by
  have pos := le_trans Common.one_le_two hb
  have t := le_trans (power_costs hb).andE₂
    (pw_le_pw_exp pos (show Γ ⊢[PRAAx] le (num 30) (num 40) by ipra_le!))
  refine .andI ?_ (le_congr (by ipra_ring) (.eqRefl _) t)
  refine le_trans (mul_le_mul_right _ hb) ?_
  exact le_congr ((pw_succ b (num 4)).eqTrans (mul_comm _ _)) (.eqRefl _)
    (pw_le_pw_exp pos (by ipra_le!))

theorem mixed_budget {a c P L R F E B Q A b : PTm n}
    (hb : Γ ⊢[PRAAx] le two b) (hq : Γ ⊢[PRAAx] le one Q)
    (room : Γ ⊢[PRAAx] le (two*a) (pw b (num 40)))
    (main : Γ ⊢[PRAAx] le (a*(P*B)) (c*(Q*A)))
    (mixed : Γ ⊢[PRAAx] le (pw b (num 40)*(Q*(P*L))) (pw b (num 40)*(F*(P*B))+Q*(F*A)))
    (cut : Γ ⊢[PRAAx] le (pw b (num 40)*(P*R)) (E*A)) :
    Γ ⊢[PRAAx] le (two*(a*(P*L))) ((two*c+one)*(F*A)) ⋏ le (pw b (num 30)*(P*R)) (E*A) := by
  have pos := le_trans Common.one_le_two hb
  exact .andI (mixed_terms (pw_one_le pos _) hq room main mixed)
    (le_trans (mul_le_mul_right _ (pw_le_pw_exp pos (by ipra_le!))) cut)

#print axioms mixed_charge
#print axioms mixed_room
#print axioms mixed_budget

end LeanProofs.IPRA.Combinatorics.WeightedTests
