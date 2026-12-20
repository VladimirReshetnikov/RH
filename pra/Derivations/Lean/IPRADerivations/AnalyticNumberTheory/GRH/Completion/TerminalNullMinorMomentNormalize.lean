import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentWeighted

/-! Extract the common adjustment from all monomial columns at
once, then cancel it against the determinant mass. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open Primes (prime)
open RationalSumLinearity (scaledSum sum_homogeneous)
open MinorLift (adjust adjust_mul)
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem extract_adjustment (T P k l c X : PTm 1) :
    (weighted a T P k l c X ≐ multiply (adjust c (Blend.mass a T))
      (response a (succ P) k l X)) ∈ theory M x := by
  let h := adjust c (Blend.mass a T)
  have eq : (weighted a T P k l c X ≐
      scaledSum (responseBody a (succ P) k l X) (codeCount a) h (var 0)) ∈ theory M x := by
    refine Blend.sum_in_model _ _ _ _ _ ?_
    intro i _hi
    exact of_derivation .nil
      (weighted_at a T P k l c X i)
  exact of_derivation (ipra_uses [eq]) (Prf.hyp0.eqTrans (sum_homogeneous _ _ _ _))

theorem normalize_combination (T P k l c X : PTm 1)
    (hp : prime a.p ∈ theory M x) (nz : nonzero (Blend.mass a T) ∈ theory M x) :
    (multiply (Blend.mass a T) (weighted a T P k l c X) ≐
      natCode (c * transformed a (succ P) k l X)) ∈ theory M x := by
  refine of_derivation (ipra_uses [nz, extract_adjustment (M := M) (x := x) a T P k l c X,
    response_value a (succ P) k l X hp]) ?_
  refine (multiply_congr (.eqRefl _) Prf.hyp1).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans ?_)
  exact (multiply_congr ((multiply_commutative _ _).eqTrans (adjust_mul c _ Prf.hyp0))
    Prf.hyp2).eqTrans (natCode_multiply _ _)

#print axioms extract_adjustment
#print axioms normalize_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
