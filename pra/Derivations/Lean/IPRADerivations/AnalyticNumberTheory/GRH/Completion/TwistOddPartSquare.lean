import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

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
  let e := val two m
  let f := par e
  let k := half e+f
  have expEq : Γ ⊢[PRAAx] e+f ≐ k+k :=
    (congrAdd (half_par e) (.eqRefl _)).eqTrans (by dsimp only [k]; ipra_ring)
  have factored : Γ ⊢[PRAAx] m ≐ pw two e*(t*t) :=
    (cof_eq (le_refl two)).eqTrans (congrMul (.eqRefl _) h)
  have combine : Γ ⊢[PRAAx] pw two f*(pw two e*(t*t)) ≐ pw two (e+f)*(t*t) :=
    (by ipra_ring : Γ ⊢[PRAAx] pw two f*(pw two e*(t*t)) ≐ (pw two e*pw two f)*(t*t)).eqTrans
      (congrMul (pw_add two e f).eqSymm (.eqRefl _))
  have square : Γ ⊢[PRAAx] pw two (e+f)*(t*t) ≐ (pw two k*pw two k)*(t*t) :=
    congrMul ((congrAp2 powF expEq (.eqRefl _)).eqTrans (pw_add two k k)) (.eqRefl _)
  exact (congrMul (.eqRefl _) factored).eqTrans
    (combine.eqTrans (square.eqTrans (by dsimp only [liftRoot, k, f, e]; ipra_ring)))

/-- A square odd part determines an ordinary square at either the
original input or twice that input. -/
theorem odd_part_square_cases (m t : PTm n) (h : Γ ⊢[PRAAx] oddPart m ≐ t*t) :
    Γ ⊢[PRAAx] (m ≐ liftRoot m t*liftRoot m t) ⋎ (two*m ≐ liftRoot m t*liftRoot m t) := by
  have scaled := scaled_odd_part_square m t h
  refine .orE (par_cases (val two m)) ?_ ?_
  · exact .orI₁ <|
      ((congrMul ((congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (pw_zero _)) (.eqRefl _)).eqTrans
        (by ipra_ring)).eqSymm.eqTrans scaled.wk
  · exact .orI₂ <|
      (congrMul ((congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (pw_one _)) (.eqRefl _)).eqSymm.eqTrans scaled.wk

#print axioms scaled_odd_part_square
#print axioms odd_part_square_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquare
