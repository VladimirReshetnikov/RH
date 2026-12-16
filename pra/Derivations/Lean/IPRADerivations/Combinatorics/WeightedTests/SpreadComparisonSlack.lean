import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkCosts

/-! # Leave room for mixed terms in a weighted square comparison

Use half a unit of extra budget on the approximating sum. The error
bound still gives the same final constants in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem proper_slack {t P M L E A : PTm n}
    (ht : Γ ⊢[PRAAx] le (num 3) t)
    (sq : Γ ⊢[PRAAx] le (t*M) ((t+one)*L+t*(t+one)*E))
    (links : Γ ⊢[PRAAx] le (two*(t*(P*L))) ((two*(t+one)+one)*A))
    (error : Γ ⊢[PRAAx] le (t*(t+one)*(P*E)) A) :
    Γ ⊢[PRAAx] le (t*(P*M)) ((t+num 4)*A) := by
  have pos : Γ ⊢[PRAAx] le one t := by ipra_le! with [ht]
  apply Common.mul_cancel_le (Common.one_le_mul _ _ Common.one_le_two pos)
  ipra_le 2*𝔞 t*𝔞 P*sl sq + (𝔞 t+1)*sl links + 2*𝔞 t*sl error + sl ht*𝔞 A

theorem terminal_slack {P M L E A : PTm n}
    (sq : Γ ⊢[PRAAx] le (one*M) ((one+one)*L+one*(one+one)*E))
    (links : Γ ⊢[PRAAx] le (two*(num 8*(P*L))) ((two*one+one)*A))
    (error : Γ ⊢[PRAAx] le (num 16*(P*E)) A) :
    Γ ⊢[PRAAx] le (two*(P*M)) A := by
  apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!)
  ipra_le 8*𝔞 P*sl sq + sl links + sl error

theorem power_costs {b : PTm n} (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (num 3) (pw b (num 4)) ⋏ le (num 16) (pw b (num 30)) := by
  have e := pw_le_pw (num 4) hb
  have h : Γ ⊢[PRAAx] le (num 16) (pw b (num 4)) :=
    le_congr (by
      change Γ ⊢[PRAAx] pw two (succ (succ (succ one))) ≐ num 16
      ipra_rw [pw_succ two (succ (succ one)),pw_succ two (succ one),pw_succ two one,pw_one two]
      ipra_ring) (.eqRefl _) e
  exact .andI (by ipra_le! with [h]) (le_trans h
    (pw_le_pw_exp (le_trans Common.one_le_two hb) (by ipra_le!)))

/-- Split one bound into a main contribution and a mixed contribution. -/
theorem slack_of_sum {a c P L D A B X : PTm n}
    (split : Γ ⊢[PRAAx] le L (B+X))
    (main : Γ ⊢[PRAAx] le (a*(P*B)) (c*(D*A)))
    (cross : Γ ⊢[PRAAx] le (two*a*(P*X)) (D*A)) :
    Γ ⊢[PRAAx] le (two*(a*(P*L))) ((two*c+one)*(D*A)) := by
  ipra_le 2*𝔞 a*𝔞 P*sl split + 2*sl main + sl cross

#print axioms proper_slack
#print axioms terminal_slack
#print axioms power_costs
#print axioms slack_of_sum

end LeanProofs.IPRA.Combinatorics.WeightedTests
