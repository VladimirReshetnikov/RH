import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddNumerators
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.TwistOddReciprocity

/-! # The signed twist character at a positive numerator -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocity

open_ipra
open JacobiCharacter (positive negative)
open TwistOddPartSquare (oddPart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The quotient by the full power of two is odd at every positive input. -/
theorem odd_part_odd (m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] par (oddPart m) ≐ one := by
  have notDivisible := Valuation.cof_not_dvd (le_refl (two : PTm n)) hm
  have residue : Γ ⊢[PRAAx] rem (oddPart m) two ≐ one :=
    PhiEvenPow.eq_one_of_lt_two (Multiplicative.rem_lt' Common.two_pos _) notDivisible
  exact (Mobius.rem_par (oddPart m)).eqSymm.eqTrans residue

/-- For positive `m`, the two literal sign parts of `(m/q)` agree with those of
`(-q/oddPart(m))` at a twist prime `q` in the class seven modulo eight. -/
theorem reflected_at_positive (m q : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hq : Γ ⊢[PRAAx] Primes.prime q) (residue : Γ ⊢[PRAAx] rem q (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] (positive q m ≐ positive (oddPart m) (pred (oddPart m)*q)) ⋏
      (negative q m ≐ negative (oddPart m) (pred (oddPart m)*q)) := by
  have removeTwos := TwistOddNumerators.odd_part_read q m hq residue
  have reflected := TwistOddReciprocity.reflected_at_odd (oddPart m) q hq (odd_part_odd m hm) residue
  exact .andI (removeTwos.andE₁.eqTrans reflected.andE₁) (removeTwos.andE₂.eqTrans reflected.andE₂)

#print axioms odd_part_odd
#print axioms reflected_at_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReciprocity
