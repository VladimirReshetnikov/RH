import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkCosts

/-! # Weighted square estimates with separate scales for the approximation and error -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy (proper_cost terminal_cost precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem proper_scaled {P M L R D F E b A : PTm n}
    (hb : Γ ⊢[PRAAx] le two b) (hf : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one E)
    (sq : Γ ⊢[PRAAx] le (pw b (num 4)*(F*E*M))
      ((pw b (num 4)+one)*(D*E*L)+pw b (num 4)*(pw b (num 4)+one)*(D*F*R)))
    (links : Γ ⊢[PRAAx] le (pw b (num 4)*(P*L)) ((pw b (num 4)+one)*(F*A)))
    (error : Γ ⊢[PRAAx] le (pw b (num 30)*(P*R)) (E*A)) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(P*M)) ((pw b (num 4)+num 4)*(D*A)) := by
  let t := pw b (num 4)
  have l : Γ ⊢[PRAAx] le (t*(P*(D*E*L))) ((t+one)*(F*E*(D*A))) := by
    apply le_congr _ _ (mul_le_mul_left (D*E) links) <;> (try unfold t) <;> ipra_ring
  have e : Γ ⊢[PRAAx] le (t*(t+one)*(P*(D*F*R))) (F*E*(D*A)) := by
    have r := le_trans (mul_le_mul_right _ (precision _ hb).andE₁) error
    apply le_congr _ _ (mul_le_mul_left (D*F) r) <;> (try unfold t) <;> ipra_ring
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hf he)
  have ht := pw_one_le (le_trans Common.one_le_two hb) (num 4)
  apply le_congr _ _ (proper_cost _ _ _ _ _ _ ht sq l e) <;> ipra_ring

theorem terminal_scaled {P M L R D F E b A : PTm n}
    (hb : Γ ⊢[PRAAx] le two b) (hf : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one E)
    (sq : Γ ⊢[PRAAx] le (one*(F*E*M)) ((one+one)*(D*E*L)+one*(one+one)*(D*F*R)))
    (links : Γ ⊢[PRAAx] le (num 8*(P*L)) (F*A))
    (error : Γ ⊢[PRAAx] le (pw b (num 30)*(P*R)) (E*A)) :
    Γ ⊢[PRAAx] le (two*(P*M)) (D*A) := by
  have l : Γ ⊢[PRAAx] le (num 8*(P*(D*E*L))) (F*E*(D*A)) := by
    apply le_congr _ _ (mul_le_mul_left (D*E) links) <;> ipra_ring
  have e : Γ ⊢[PRAAx] le (num 8*(P*(D*F*R))) (F*E*(D*A)) := by
    have r := le_trans (mul_le_mul_right _ (precision _ hb).andE₂) error
    apply le_congr _ _ (mul_le_mul_left (D*F) r) <;> ipra_ring
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hf he)
  refine le_congr ?_ (.eqRefl _) (terminal_cost _ _ _ _ _ sq l e)
  ipra_ring

#print axioms proper_scaled
#print axioms terminal_scaled

end LeanProofs.IPRA.Combinatorics.WeightedTests
