import IPRADerivations.Algebra.PolynomialWords.PowerGridPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstAction

/-! The width of the expansion covers both the factorial valuation at a prime and the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)

export LeanProofs.IPRA.Algebra.PolynomialWords.PowerGrid
  (triangular_guard_room factorial_degree_room factorial_room)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_lt_width (d N U i J : PTm n)
    (e : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (hJ : Γ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    Γ ⊢[PRAAx] lt d J := by
  have total := digit_total_bound d N _ (degree_digit_range (Γ := Γ) _ _ i (Common.one_le_succ d))
  have scale := mul_le_mul_right (d*N) (pw_one_le (Common.one_le_succ d) U (Γ := Γ))
  exact lt_of_le_of_lt (le_congr e (.eqRefl _) total)
    (lt_of_le_of_lt (le_congr (one_mul _) (mul_assoc _ _ _).eqSymm scale) hJ)

theorem degree_le_width (d N U i J : PTm n)
    (e : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (hJ : Γ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) :
    Γ ⊢[PRAAx] le d J :=
  le_of_lt (degree_lt_width d N U i J e hJ)

#print axioms degree_lt_width
#print axioms degree_le_width
#print axioms triangular_guard_room
#print axioms factorial_degree_room
#print axioms factorial_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
