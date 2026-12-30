import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphDivisor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice

/-! # Integral Gram determinants from a unit graph divisor

The graph divisor measures the cost of clearing denominators at each
prime. When it is one, the bounded prime tests recover denominator
one for every entry and hence for the Gram determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22900

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_one)
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE)
open RationalDivision (positive positive_nonzero positive_represents)
open RationalRepresentations (scalar_congr)
open RationalScalarPowerGaussianEmbedding (rational_power_representation)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalDeterminantPrimeIntegral (determinant_denominator_one)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_of_rectTests integer_mul rectTests)
open RationalLocalClearing (clearCost integral_of_cost_zero)
open RationalMatrixAlgebra (wellFormedRect subst_wellFormedRect)
open RationalMeasuredLattice (gram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W L r : PTm n}

theorem cost_zero_of_unit (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] divisor W L r ≐ one) :
    Γ ⊢[PRAAx] clearCost p W L r ≐ zero :=
  (divisor_val _ _ _ hp).eqSymm.eqTrans ((val_congr p h).eqTrans (val_one hp.andE₁))

theorem integer_of_unit (wf : Γ ⊢[PRAAx] wellFormedRect W L r)
    (h : Γ ⊢[PRAAx] divisor W L r ≐ one) :
    Γ ⊢[PRAAx] integerRect W L r := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [wf,h] using [rectTests,subst_prime,subst_wellFormedRect,subst_divisor]
  exact integral_of_cost_zero hp wf (cost_zero_of_unit hp h)

theorem gram_denominator_one (wf : Γ ⊢[PRAAx] wellFormedRect W L r)
    (h : Γ ⊢[PRAAx] divisor W L r ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (determinant (gram W L r) r) ≐ one := by
  have e := integer_of_unit wf h
  exact determinant_denominator_one _ _ (integer_mul (integer_transpose e) e)

theorem gram_natural_bounds {C b : PTm n}
    (wf : Γ ⊢[PRAAx] wellFormedRect W L r) (h : Γ ⊢[PRAAx] divisor W L r ≐ one)
    (code : Γ ⊢[PRAAx] C ≐ natCode b)
    (bound : Γ ⊢[PRAAx] positive (determinant (gram W L r) r) ⋏
      rationalLE (determinant (gram W L r) r) (scalarPower C r)) :
    let g := determinant (gram W L r) r
    let a := zabs (numeratorOf g)
    Γ ⊢[PRAAx] (denominatorOf g ≐ one) ⋏ le one a ⋏ le a (pw b r) := by
  intro g a
  have den := gram_denominator_one wf h
  have rep := scalar_congr code.eqSymm (ZT.derive rfl) (.eqRefl _) (natCode_represents b)
  have upper := comparison_to_cleared _ _ _ _ _ _ (positive_represents bound.andE₁)
    (rational_power_representation C b one r rep) bound.andE₂
  refine .andI den (.andI (positive_nonzero bound.andE₁) ?_)
  exact le_congr ((congrMul (pw_base_one r) (.eqRefl a)).eqTrans (one_mul _))
    ((congrMul (.eqRefl _) den).eqTrans (Common.mul_one_right _)) upper

#print axioms cost_zero_of_unit
#print axioms integer_of_unit
#print axioms gram_denominator_one
#print axioms gram_natural_bounds

end LeanProofs.IPRA.Analysis.RationalGraphColumns
