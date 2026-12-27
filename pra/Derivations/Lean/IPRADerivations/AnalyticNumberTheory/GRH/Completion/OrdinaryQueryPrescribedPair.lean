import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceLift

/-! # One pair meeting the local tests and the lift volume estimate

Construct the lift at the first admissible samples. Divide the prescribed
product by this nonzero lift to choose the Gram factor. The prime tests
survive the division even at primes dividing the new denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelCofinalPower (piPrecision)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (multiply recode_equal)
open RationalDivision (divide multiply_divide_cancel)
open RationalPrimeValuation (nonzero nonzero_left nonzero_iff_of_rationalEq)
open TerminalJoinNearBound (rankFraction)
open TerminalRateJetCenter (precision)

variable {D : PRAModel} {x : D.V} (q : Request) (r v e M N : PTm 1)

def chosenLift :=
  let j := precision cutoffCoordinate
  sourceLift q v e (piPrecision q.movingInputs cutoffCoordinate) j (unit j) (num 192)

def chosenGram := divide (sampleProduct q r v e M N) (chosenLift q v e)

def chosenProjector :=
  let H := traceIndex q
  fixedProjector q e (H*twistInteger q) (H*levelGroup q q.tailOrder)

theorem chosen_pair {Γ : List (Fm PTm 1)} (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] le one v) :
    let g := chosenGram q r v e M N
    let y := chosenLift q v e
    let w := clearingPair q r v e g y
    Γ ⊢[PRAAx] nonzero g ⋏ nonzero y ⋏
      rationalEq (multiply g y) (sampleProduct q r v e M N) ⋏
      w.volumeTest q (w.volumeCeiling q) := by
  intro g y w
  let Q := sampleProduct q r v e M N
  have lift := sourceLift_test q r v e g hN guard he hv
  have eq : Γ ⊢[PRAAx] rationalEq (multiply g y) Q :=
    rationalEq_congr (multiply_divide_cancel Q y lift.andE₁).eqSymm (.eqRefl _) (recode_equal Q)
  have nz := (nonzero_iff_of_rationalEq eq).iffMpr (sample_product_nonzero q r v e M N)
  exact .andI (nonzero_left nz) (.andI lift.andE₁ (.andI eq lift.andE₂))

theorem chosen_arithmetic
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (hr : le one r ∈ theory D x) (rv : le r v ∈ theory D x)
    (rank : rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ theory D x)
    (he : le one e ∈ theory D x) (hm : le one M ∈ theory D x)
    (far : le (principalData q q.tailOrder one).far N ∈ theory D x) :
    let g := chosenGram q r v e M N
    let y := chosenLift q v e
    let w := clearingPair q r v e g y
    clearedArithmetic q r v e g y (chosenProjector q e) (theory D x) ∧
      w.volumeTest q (w.volumeCeiling q) ∈ theory D x := by
  intro g y w
  have data : (nonzero g ⋏ nonzero y ⋏ rationalEq (multiply g y) (sampleProduct q r v e M N) ⋏
      w.volumeTest q (w.volumeCeiling q)) ∈ theory D x := by
    ipra_derive [guard,he,hr,rv]
    exact chosen_pair q r v e M N hN guard he (le_trans hr rv)
  simp only [mem_and_iff] at data
  obtain ⟨hg,hy,eq,vol⟩ := data
  have tests := represented_of_sample_split q r v e M N hN hr rv rank he hm far eq
  have classes := class_tests_of_represented q hN guard tests
  exact ⟨⟨hg,hy,local_of_class_tests q guard classes⟩,vol⟩

#print axioms chosen_pair
#print axioms chosen_arithmetic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
