import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPanel

/-! The proper fixer uses a weighted square estimate with parameter
b⁴. On the complement of the scalar cosets in the full fixer,
parameter one suffices. Each estimate keeps the common denominator
of the main term outside the Gaussian sums. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem open_bound (C B f h : PTm 2) (G y z u P b A : PTm n)
    (hb : Γ ⊢[PRAAx] le two b)
    (links : Γ ⊢[PRAAx] le (pw b (num 4)*(P*energy B f h G y z u)) ((pw b (num 4)+one)*A))
    (error : Γ ⊢[PRAAx] le (pw b (num 30)*(P*energy (gap C B) f h G y z u)) A) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(P*energy C f h G y z u)) ((pw b (num 4)+num 4)*A) :=
  proper_cost _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hb) _)
    (compare C B f h G y z u _) links
    (le_trans (mul_le_mul_right _ (precision _ hb).andE₁) error)

theorem off_bound (C B f h : PTm 2) (G y z u P b A : PTm n)
    (hb : Γ ⊢[PRAAx] le two b)
    (links : Γ ⊢[PRAAx] le (num 8*(P*energy B f h G y z u)) A)
    (error : Γ ⊢[PRAAx] le (pw b (num 30)*(P*energy (gap C B) f h G y z u)) A) :
    Γ ⊢[PRAAx] le (two*(P*energy C f h G y z u)) A :=
  terminal_cost _ _ _ _ _ (compare C B f h G y z u one) links
    (le_trans (mul_le_mul_right _ (precision _ hb).andE₂) error)

#print axioms open_bound
#print axioms off_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkEnergy
