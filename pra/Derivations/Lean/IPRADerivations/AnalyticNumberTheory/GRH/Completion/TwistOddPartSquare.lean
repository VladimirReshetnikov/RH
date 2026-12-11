import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.LogicTactics

/-! Reduce the square odd-part branch to ordinary squares. A single bit
from the 2-valuation chooses whether to multiply the input by two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquare

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def oddPart (m : PTm n) : PTm n := quo m (pw two (val two m))

/-- The square root after scaling by the parity bit in the 2-valuation. -/
def liftRoot (m t : PTm n) : PTm n :=
  pw two (half (val two m)+par (val two m))*t

/-- The computed scale, either one or two, suffices to turn a square odd
part into an actual square. -/
theorem scaled_odd_part_square (m t : PTm n)
    (h : Γ ⊢[PRAAx] oddPart m ≐ t*t) :
    Γ ⊢[PRAAx] pw two (par (val two m))*m ≐ liftRoot m t*liftRoot m t := by
  refine (congrMul (.eqRefl _) ((cof_eq (le_refl two)).eqTrans (congrMul (.eqRefl _) h))).eqTrans ?_
  ipra_pow_eq with [half_par (val two m)] using [liftRoot]

/-- A square odd part determines an ordinary square at either the
original input or twice that input. -/
theorem odd_part_square_cases (m t : PTm n) (h : Γ ⊢[PRAAx] oddPart m ≐ t*t) :
    Γ ⊢[PRAAx] (m ≐ liftRoot m t*liftRoot m t) ⋎ (two*m ≐ liftRoot m t*liftRoot m t) := by
  have scaled := scaled_odd_part_square m t h
  ipra_rcases par_cases (val two m) as h0 | h1 with [scaled]
  · exact .orI₁ (by ipra_rw! [← scaled, h0, pw_zero])
  · exact .orI₂ (by ipra_rw! [← scaled, h1, pw_one])

#print axioms scaled_odd_part_square
#print axioms odd_part_square_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquare
