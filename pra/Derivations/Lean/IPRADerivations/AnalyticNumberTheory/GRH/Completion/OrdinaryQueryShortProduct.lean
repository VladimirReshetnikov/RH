import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrescribedPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramCross

/-! # A product bound with a separate factorization at each prime

Compare the least admissible product with Q by divisibility. After
division by the prescribed lift, a rational bound on Q gives the
Gram estimate for the least product. The factors used to establish
the local inequalities can vary from one prime to another. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalDivision (divide)
open RationalLogarithmRate (under_mono)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (absCross nonzero)
open RationalPrimeValuationOrder (nonzero_divide)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJoinNearBound (rankFraction)

variable {D : PRAModel} {x : D.V} {Γ : List (Fm PTm 1)} (q : Request) (r v e M Q : PTm 1)

def shortProductBound :=
  let u := divide Q (chosenLift q v e)
  le (zabs (numeratorOf u)*frameDen q r v e) (denominatorOf u*frameNum q r v e)

theorem gram_of_short_product (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (nz : Γ ⊢[PRAAx] nonzero Q)
    (he : Γ ⊢[PRAAx] le one e) (hv : Γ ⊢[PRAAx] le one v)
    (cap : Γ ⊢[PRAAx] shortProductBound q r v e Q) :
    let y := chosenLift q v e
    let g := divide (minimumProduct q r v e M Q) y
    let t := divide Q y
    let w := clearingPair q r v e g y
    (Γ ⊢[PRAAx] nonzero g) → (Γ ⊢[PRAAx] nonzero y) →
    (Γ ⊢[PRAAx] le (absCross g t) (absCross t g)) →
    (Γ ⊢[PRAAx] w.factors.gramBound q) := by
  intro y g t w hg hy cmp
  have rate := frame_cap_rate q w hN guard he hv
  have bound := under_mono (A := zabs (numeratorOf t)) (B := denominatorOf t)
    (.andI (nonzero_divide nz hy) (denominator_positive t)) rate cap
  refine w.gram_of_estimate q (w.framePrice q) guard (w.estimate_of_gram_rate q guard ?_)
  exact under_mono (.andI hg (denominator_positive g)) bound
    (le_congr (.eqRefl _) (mul_comm _ _) cmp)

def comparisonRanks (Ω : Set (Fm PTm 1)) : Prop :=
  le one r ∈ Ω ∧ le r v ∈ Ω ∧
  rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ Ω ∧
  le one e ∈ Ω ∧ le one M ∈ Ω

def productComparison (Ω : Set (Fm PTm 1)) : Prop :=
  comparisonRanks q r v e M Ω ∧ nonzero Q ∈ Ω ∧ shortProductBound q r v e Q ∈ Ω ∧
    ∀ p, prime p ∈ Ω → comparisonPrime q r v e M Q p ∈ Ω → splitAt q r v e M Q Ω p

theorem cleared_of_product_comparison (gen : Generated D x)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x)
    (h : productComparison q r v e M Q (theory D x)) :
    let y := chosenLift q v e
    let g := divide (minimumProduct q r v e M Q) y
    let w := clearingPair q r v e g y
    clearedValues q r v e g y (chosenProjector q e) (w.volumeCeiling q) (theory D x) := by
  intro y g w
  obtain ⟨⟨hr,rv,rank,he,hm⟩,nz,cap,tests⟩ := h
  obtain ⟨arith,vol⟩ := chosen_arithmetic q r v e M (comparisonLimit q Q) hN guard hr rv rank he hm
    (of_derivation .nil (le_trans (le_add_right _ _) (le_succ_self _)))
  have hg : nonzero g ∈ theory D x := arith.1
  have hy : nonzero y ∈ theory D x := arith.2.1
  have cmp := minimum_quotient q r v e M Q gen nz hy tests
  refine ⟨arith,?_,vol⟩
  ipra_derive [guard,nz,cap,he,hr,rv,hg,hy,cmp]
  exact gram_of_short_product q r v e M Q hN guard nz he (le_trans hr rv) cap hg hy cmp

def shortProductInputs (u : PTm 1) : Prop :=
  let t := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ r v e M Q, productComparison t r v e M Q (theory D x)

theorem cleared_of_short_products (u : PTm 1) (h : shortProductInputs u) : clearedNorms u := by
  intro D x gen dom
  obtain ⟨r,v,e,m,z,test⟩ := h D x gen dom
  let t := (ordinary u).actual cutoff u
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) t.N := le_add_left _ _
  exact ⟨r,v,e,_,_,_,_,cleared_of_product_comparison t r v e m z gen hN (dom.ordinary_supply u) test⟩

theorem rh_of_short_products_at_cutoff (h : shortProductInputs cutoff) : RHDerivable :=
  rh_of_cleared_at_cutoff (cleared_of_short_products cutoff h)

#print axioms gram_of_short_product
#print axioms cleared_of_product_comparison
#print axioms cleared_of_short_products
#print axioms rh_of_short_products_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
