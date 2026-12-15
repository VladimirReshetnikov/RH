import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalQuotient

/-! # Integrality after division by a natural number -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open RationalNaturalFractions (unitWeight unit_weight_cancel)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalNormalForm (wellFormed)
open RationalSupMetric (numeratorOf)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_weight_integral (p y s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (form : Γ ⊢[PRAAx] wellFormed y) (hy : Γ ⊢[PRAAx] integral p y)
    (hs : Γ ⊢[PRAAx] le one s)
    (hv : Γ ⊢[PRAAx] le (val p s) (val p (zabs (numeratorOf y)))) :
    Γ ⊢[PRAAx] integral p (unitWeight y s) := by
  refine quotient_integral p s y _ hp hs (RationalArithmetic.multiply_guard _ _)
    ((RationalAlgebra.multiply_commutative _ _).eqTrans (unit_weight_cancel y s hs form).eqSymm) ?_
  have d := denominator_valuation_zero p y hp hy
  exact .impI (le_congr ((congrAdd (.eqRefl _) d).eqTrans (add_zero _)).eqSymm
    (add_zero _).eqSymm hv).wk

#print axioms unit_weight_integral

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
