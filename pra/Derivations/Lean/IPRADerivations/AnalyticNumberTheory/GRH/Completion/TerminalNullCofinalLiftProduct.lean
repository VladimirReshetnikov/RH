import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalRowReading
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeProductCollision

/-! # One coefficient for all lifts of a selected summand

The same prime and the same choice of route govern all factors.
A summand using the auxiliary route includes one power of the prime
in its coefficient, even if individual factors vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff mem_or_iff)
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv)
open RationalPrimeMatrixReplay (weightedProduct weighted_integral weighted_collision)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalFiniteProduct (product)
open RationalPrimeValuation (ratio)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalOriginalPrimeExponent (SourceData)

variable {M : PRAModel} {x : M.V}

def coefficient (z : SourceData) (p c : PTm 1) : LiftRoute → PTm 1
  | auxiliary => multiply c (ratio p (ceilDiv (two*z.lifts*units z) p) zero)
  | _ => c

def summand (Ω : Set (Fm PTm 1)) (z : SourceData) (p y : PTm 1) (route : LiftRoute) : Prop :=
  ∃ (f : PTm 2) (d c : PTm 1), integral p c ∈ Ω ∧
    rationalEq y (multiply (route.coefficient z p c) (product f z.lifts d)) ∈ Ω ∧
    ∀ j : PTm 1, lt j z.lifts ∈ Ω → route.factor Ω z p j (inst2 f j d)

theorem weighted (gen : Generated M x) (s : Inputs) (u t B P p y : PTm 1)
    (route : LiftRoute) (cfg : activeData s u t B P p ∈ theory M x) :
    let z := data s u t B P
    route.applies z p ∈ theory M x →
    route.summand (theory M x) z p y →
    weightedProduct (theory M x) p z.lifts y (z.primeThreshold p) := by
  intro z mode term
  obtain ⟨f,d,c,hc,eq,rows⟩ := term
  have hp := (mem_and_iff.mp (ipra_fact [cfg] => fixed_prime_cases s u t B P p cfg)).1
  have bound (j : PTm 1) (hj : lt j z.lifts ∈ theory M x) :=
    factor_floor gen s u t B P p j (inst2 f j d) route cfg hj mode (rows j hj)
  cases route with
  | auxiliary => exact weighted_collision f p z.lifts y d c (units z) _ hp hc eq bound
  | _ => exact weighted_integral f p z.lifts y d c _ hp eq hc bound

/-- Choose the main route before supplying any sum, product or row. -/
theorem choose (s : Inputs) (u t B P p : PTm 1)
    (cfg : activeData s u t B P p ∈ theory M x) :
    ∃ route : LiftRoute, route ≠ auxiliary ∧ route.applies (data s u t B P) p ∈ theory M x := by
  have sides := (mem_and_iff.mp (ipra_fact [cfg] => fixed_prime_cases s u t B P p cfg)).2
  rw [mem_or_iff, mem_or_iff] at sides
  rcases sides with ram | normal | short
  · exact ⟨ramified,(fun h => nomatch h), ram⟩
  · exact ⟨ordinary,(fun h => nomatch h), normal⟩
  exact ⟨marked,(fun h => nomatch h), short⟩

#print axioms weighted
#print axioms choose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
