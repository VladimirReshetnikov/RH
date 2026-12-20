import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedMatrix

/-! Spend the p factor from the source power on either a nonunit
coordinate or an excess grade. The coefficient itself need not be a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def oneBudget (p V D I g z : PTm n) :=
  le one z ⋏ le (val p z) one ⋏ le (g + V*D*val p z) (V*I + V*D)

theorem budget_of_clears (p V D I g z y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y)
    (hne : Γ ⊢[PRAAx] neg (y ≐ RationalGaussianEmbedding.scalarZero))
    (h : Γ ⊢[PRAAx] clears p one y) (b : Γ ⊢[PRAAx] oneBudget p V D I g z) :
    Γ ⊢[PRAAx] weightedBudget p V D I g z y := by
  have d := ((clears_iff _ _ _ hp).iffMp h).impE (nonzero_code y hf hne)
  have s := le_trans (le_add_right one _) d
  refine .andI b.andE₁ (.andI (le_trans b.andE₂.andE₁ s) (le_trans b.andE₂.andE₂ ?_))
  exact add_le_add_left _ (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ s))

#print axioms budget_of_clears

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
