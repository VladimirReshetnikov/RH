import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalRowReading
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeProductCollision

/-! # One coefficient for all lifts of a selected summand

The same prime and the same choice of route govern all factors.
A factor can be represented by a sample agreeing to the precision
of its own threshold, including the auxiliary credit.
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
open RationalPrimeDivisibility (agreesAt agree_self atLeast_of_scaled_agreement)
open RationalPrimeSumFloor (atLeast)
open RationalSignedInteger (natCode)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalOriginalPrimeExponent (SourceData)

variable {M : PRAModel} {x : M.V}

def coefficient (z : SourceData) (p c : PTm 1) : LiftRoute → PTm 1
  | auxiliary => multiply c (ratio p (ceilDiv (two*z.lifts*units z) p) zero)
  | _ => c

/-- The sample is read in the same route, with the orbit correction already applied. -/
def sampledFactor (Ω : Set (Fm PTm 1)) (z : SourceData) (p j y : PTm 1) (route : LiftRoute) : Prop :=
  let K := route.target z p
  let m := natCode (pw p K.neg)
  ∃ w : PTm 1, route.factor Ω z p j w ∧ agreesAt p K.pos (multiply m y) (multiply m w) ∈ Ω

theorem sampled_of_factor (z : SourceData) (p j y : PTm 1) (route : LiftRoute)
    (hp : Primes.prime p ∈ theory M x) (row : route.factor (theory M x) z p j y) :
    route.sampledFactor (theory M x) z p j y := by
  refine ⟨y,row,?_⟩
  ipra_derive [hp]
  exact agree_self _ _ _ hp

theorem sampled_floor (gen : Generated M x) (s : Inputs) (u t B P p j y : PTm 1)
    (route : LiftRoute) (cfg : activeData s u t B P p ∈ theory M x)
    (hj : lt j (data s u t B P).lifts ∈ theory M x) :
    let z := data s u t B P
    route.applies z p ∈ theory M x →
    route.sampledFactor (theory M x) z p j y →
    atLeast p (route.target z p) y ∈ theory M x := by
  intro z mode sample
  obtain ⟨w,row,eq⟩ := sample
  have hp := (mem_and_iff.mp (ipra_fact [cfg] => fixed_prime_cases s u t B P p cfg)).1
  have bound := factor_floor gen s u t B P p j w route cfg hj mode row
  ipra_derive [hp,eq,bound]
  exact atLeast_of_scaled_agreement (k := route.target z p) hp eq bound

def summand (Ω : Set (Fm PTm 1)) (z : SourceData) (p y : PTm 1) (route : LiftRoute) : Prop :=
  ∃ (f : PTm 2) (d c : PTm 1), integral p c ∈ Ω ∧
    rationalEq y (multiply (route.coefficient z p c) (product f z.lifts d)) ∈ Ω ∧
    ∀ j : PTm 1, lt j z.lifts ∈ Ω → route.sampledFactor Ω z p j (inst2 f j d)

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
    sampled_floor gen s u t B P p j (inst2 f j d) route cfg hj mode (rows j hj)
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

#print axioms sampled_of_factor
#print axioms sampled_floor
#print axioms weighted
#print axioms choose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
