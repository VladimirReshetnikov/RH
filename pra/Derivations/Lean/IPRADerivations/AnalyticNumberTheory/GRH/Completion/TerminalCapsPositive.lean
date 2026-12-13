import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithm
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics

/-!
# The finite cap products of a power table are positive

The finite-place factor of the product formula is the quotient of two products over the indices
`p < C` of a table `powerCaps T C m`. Its entry at `p` is the pair

    (p^(isP p · m · pos), pred (p^(isP p · m · neg))),

where `(pos, neg)` is the signed cap stored in `T` at `p`, and the denominator is read as the
successor of the second component. Both components are therefore positive whatever `T` contains: the
exponent vanishes at every index that is not a prime, in particular at `0`, and a positive base has
positive powers.

Consumers of the product formula take the positivity of the two products as a hypothesis, in the
form `GaussianPositiveRationalLogarithm.source (numeratorProduct ..) (denominatorProduct ..)`; in
`TerminalJoinCeiling` it has the name `finiteCapsPositive`. `caps_positive` proves that formula for
every table, cutoff and exponent, so the hypothesis can be dropped.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCapsPositive

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (capNumerator capDenominator numeratorProduct denominatorProduct powerCaps subst_powerCaps
    subst_capNumerator subst_capDenominator)
open private numeratorBody denominatorBody cap_power_num one_le_masked_power from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product of the cap numerators of a power table is positive. -/
theorem numerator_positive (T C m : PTm n) :
    Γ ⊢[PRAAx] le one (numeratorProduct (powerCaps T C m) C) := by
  unfold numeratorProduct
  refine prod_one_le_bounded numeratorBody _ _ ?_
  ipra_enter [hi] using [numeratorBody,inst2,subst_powerCaps,subst_capNumerator]
  exact le_congr (.eqRefl _) (cap_power_num _ _ _ _ hi).eqSymm (one_le_masked_power _ _)

/-- The product of the cap denominators of any table is positive. -/
theorem denominator_positive (T C : PTm n) :
    Γ ⊢[PRAAx] le one (denominatorProduct T C) := by
  unfold denominatorProduct
  refine prod_one_le_bounded denominatorBody _ _ ?_
  ipra_enter [_hi] using [denominatorBody,inst2,subst_capDenominator]
  unfold capDenominator
  ipra_le!

/-- Both products of a power table are positive, in the form the logarithm of their quotient
requires. -/
theorem caps_positive (T C m : PTm n) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm.source
      (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C) :=
  .andI (numerator_positive T C m) (denominator_positive _ C)

#print axioms caps_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCapsPositive
