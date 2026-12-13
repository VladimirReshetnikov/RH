import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentWeighted

/-! Extract the common adjustment from all monomial columns at
once, then cancel it against the determinant mass. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalFiniteFubini (column subst_column)
open RationalSumLinearity (scaledSum scaledBody scaled_term sum_homogeneous)
open TerminalJetChain (first)
open MinorLift (adjust adjust_mul)
open RationalPrimeValuation (nonzero)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalArithmetic (subst_multiply)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem extract_adjustment (g : Generated M x) (T P k l c X : PTm 1) :
    (weighted a T P k l c X ≐ multiply (adjust c (Blend.mass a T))
      (response a (succ P) k l X)) ∈ theory M x := by
  let h := adjust c (Blend.mass a T)
  have eq : (weighted a T P k l c X ≐
      scaledSum (responseBody a (succ P) k l X) (codeCount a) h (var 0)) ∈ theory M x := by
    refine Blend.sum_in_model g _ _ _ _ _ ?_
    intro i _hi
    exact close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
      (weighted_at a T P k l c X i)
  have ctx := prepend eq (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (sum_homogeneous _ _ _ _))

theorem normalize_combination (g : Generated M x) (T P k l c X : PTm 1)
    (hp : prime a.p ∈ theory M x) (nz : nonzero (Blend.mass a T) ∈ theory M x) :
    (multiply (Blend.mass a T) (weighted a T P k l c X) ≐
      natCode (c * transformed a (succ P) k l X)) ∈ theory M x := by
  have use := prepend nz (prepend (extract_adjustment a g T P k l c X) (prepend
    (response_value a g (succ P) k l X hp) (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) use
  refine (multiply_congr (.eqRefl _) (item use 1)).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans ?_)
  exact (multiply_congr ((multiply_commutative _ _).eqTrans (adjust_mul c _ (item use 0)))
    (item use 2)).eqTrans (natCode_multiply _ _)

#print axioms extract_adjustment
#print axioms normalize_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
