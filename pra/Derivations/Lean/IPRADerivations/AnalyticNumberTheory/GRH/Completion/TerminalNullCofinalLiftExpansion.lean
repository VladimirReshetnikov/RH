import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalLiftProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplay

/-! # A normalized sum of lift products

Each main summand uses the fixed choice for the prime. At an inert
prime the same sum may also contain auxiliary terms paid for by
a power of the prime. This works for rectangular arrays of lifted
entries as well as for a square transformation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated mem_and_iff)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalNormalForm (wellFormed)
open RationalDeterminantPrimeIntegral (integral)
open RationalPrimeMatrixReplay (productEntry replay_of_products replay_integral)
open RationalPrimeValuation (ratio)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalDeterminantProduct (liftExpansion)

variable {M : PRAModel} {x : M.V}

def expansion (Ω : Set (Fm PTm 1)) (z : SourceData) (p y : PTm 1) (route : LiftRoute) : Prop :=
  let K := ZT.ofNat z.lifts*z.primeThreshold p
  ∃ (f : PTm 2) (N d : PTm 1),
    rationalEq y (multiply (ratio p K.neg K.pos) (RationalFiniteSum.sum f N d)) ∈ Ω ∧
    ∀ l : PTm 1, lt l N ∈ Ω →
      route.summand Ω z p (inst2 f l d) ∨
        (auxiliary.applies z p ∈ Ω ∧ auxiliary.summand Ω z p (inst2 f l d))

theorem product_entry (gen : Generated M x) (s : Inputs) (u t B P p y : PTm 1)
    (route : LiftRoute) (cfg : activeData s u t B P p ∈ theory M x) :
    let z := data s u t B P
    route.applies z p ∈ theory M x →
    route.expansion (theory M x) z p y →
    productEntry (theory M x) p z.lifts y (z.primeThreshold p) := by
  intro z mode series
  obtain ⟨f,N,d,eq,terms⟩ := series
  refine ⟨f,N,d,eq,fun l hl => ?_⟩
  rcases terms l hl with main | ⟨inert,aux⟩
  · exact weighted gen s u t B P p _ route cfg mode main
  exact weighted gen s u t B P p _ auxiliary cfg inert aux

theorem expansion_integral (gen : Generated M x) (s : Inputs) (u t B P p y : PTm 1)
    (route : LiftRoute) (cfg : activeData s u t B P p ∈ theory M x)
    (hy : wellFormed y ∈ theory M x) :
    let z := data s u t B P
    route.applies z p ∈ theory M x →
    route.expansion (theory M x) z p y →
    integral p y ∈ theory M x := by
  intro z mode series
  have hp := (mem_and_iff.mp (ipra_fact [cfg] => fixed_prime_cases s u t B P p cfg)).1
  have entry := product_entry gen s u t B P p y route cfg mode series
  exact replay_integral gen p y _ hp hy (replay_of_products gen p z.lifts y _ hp entry)

theorem matrix_expansion (gen : Generated M x) (s : Inputs) (u t B P p D J V m r : PTm 1)
    (cfg : activeData s u t B P p ∈ theory M x) :
    let z := data s u t B P
    let mul := RationalMatrixProductDeterminant.product
    let A := mul (mul D J m) V m
    (∀ route : LiftRoute, route ≠ auxiliary → route.applies z p ∈ theory M x →
      ∀ i j : PTm 1, lt i m ∈ theory M x → lt j m ∈ theory M x →
        (lt j r ∈ theory M x → route.expansion (theory M x) z p (cell A i j)) ∧
        (le r j ∈ theory M x → integral p (cell A i j) ∈ theory M x)) →
    liftExpansion (theory M x) z p D J V m r := by
  intro z mul A supply
  obtain ⟨route,main,mode⟩ := choose s u t B P p cfg
  intro i j hi hj
  obtain ⟨selected,rest⟩ := supply route main mode i j hi hj
  exact ⟨fun h => product_entry gen s u t B P p _ route cfg mode (selected h),rest⟩

#print axioms product_entry
#print axioms expansion_integral
#print axioms matrix_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
