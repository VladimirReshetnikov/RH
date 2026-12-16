import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorBudget

/-! # Two budgets for a weighted square estimate -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem proper_cost (t P M L E A : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (sq : Γ ⊢[PRAAx] le (t*M) ((t+one)*L+t*(t+one)*E))
    (links : Γ ⊢[PRAAx] le (t*(P*L)) ((t+one)*A))
    (error : Γ ⊢[PRAAx] le (t*(t+one)*(P*E)) A) :
    Γ ⊢[PRAAx] le (t*(P*M)) ((t+num 4)*A) := by
  apply Common.mul_cancel_le ht
  ipra_le 𝔞 t*𝔞 P*sl sq + (𝔞 t+1)*sl links + 𝔞 t*sl error + sl ht*𝔞 A

theorem terminal_cost (P M L E A : PTm n)
    (sq : Γ ⊢[PRAAx] le (one*M) ((one+one)*L+one*(one+one)*E))
    (links : Γ ⊢[PRAAx] le (num 8*(P*L)) A)
    (error : Γ ⊢[PRAAx] le (num 8*(P*E)) A) :
    Γ ⊢[PRAAx] le (two*(P*M)) A := by
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le 4*𝔞 P*sl sq + sl links + sl error

theorem precision (b : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    let t := pw b (num 4)
    Γ ⊢[PRAAx] le (t*(t+one)) (pw b (num 30)) ⋏ le (num 8) (pw b (num 30)) := by
  let t := pw b (num 4)
  have ht : Γ ⊢[PRAAx] le two t := le_trans hb (le_base_pw (by ipra_le!))
  have grow : Γ ⊢[PRAAx] le (t*t*b) (pw b (num 30)) := by
    have e := (pw_succ (Γ := Γ) b (num 4+num 4)).eqTrans (congrMul (pw_add b (num 4) (num 4)) (.eqRefl _))
    exact le_congr e (.eqRefl _) (pw_le_pw_exp (le_trans Common.one_le_two hb) (by ipra_le!))
  refine .andI (le_trans ?_ grow) (le_trans ?_ grow)
  · ipra_le 𝔞 t*𝔞 t*sl hb + 𝔞 t*(sl ht+1)
  · ipra_le 𝔞 t*𝔞 t*sl hb + 2*(𝔞 t+2)*sl ht

#print axioms terminal_cost
#print axioms proper_cost
#print axioms precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy
