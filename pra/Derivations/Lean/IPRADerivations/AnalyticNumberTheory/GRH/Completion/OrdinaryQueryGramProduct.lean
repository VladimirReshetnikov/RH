import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBasisProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramScan

/-! # Ordinary products from completed short columns and local scans

Use the same completed basis everywhere. Only the metric and the
marked test can change between the real estimate and a local estimate.
The local bounds are on computed entry costs and the volume correction. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 53500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDivision (rationalEq_refl)
open RationalMatrixProductDeterminant (product)
open RationalOrthogonalBasis (completeBasis)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {D : PRAModel} {t : D.V} (a : MarkedTest) (q : Request) (r v e M H X y : PTm 1)

def MarkedTest.gramTests (Ω : Set (Fm PTm 1)) : Prop :=
  let m := e*v
  let G := product H (a.matrix q) m
  let Y := completeBasis G X m (e*r)
  let Q := multiply (determinant (gramMatrix G Y m) m) y
  comparisonRanks q r v e M Ω ∧ ((markedProjection q a.witness).columns ≐ m) ∈ Ω ∧
    shortBasisBounds q r v e G X y ∈ Ω ∧
    ∀ p, prime p ∈ Ω → comparisonPrime q r v e M Q p ∈ Ω →
      a.scanAt q r v e M H Y y Ω p

theorem product_of_basis_splits (G : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (ranks : comparisonRanks q r v e M (theory D t))
    (basis : shortBasisBounds q r v e G X y ∈ theory D t)
    (tests : let m := e*v
             let Y := completeBasis G X m (e*r)
             let g := determinant (gramMatrix G Y m) m
             nonzero (determinant G m) ∈ theory D t → nonzero (determinant Y m) ∈ theory D t →
             ∀ p, prime p ∈ theory D t → comparisonPrime q r v e M (multiply g y) p ∈ theory D t →
               localSplit q r v e M p g y ∈ theory D t) :
    let m := e*v
    let Y := completeBasis G X m (e*r)
    let Q := multiply (determinant (gramMatrix G Y m) m) y
    productComparison q r v e M Q (theory D t) := by
  intro m Y Q
  have realBound : (nonzero (determinant G m) ⋏ nonzero (determinant Y m) ⋏
      nonzero Q ⋏ shortProductBound q r v e Q) ∈ theory D t := by
    obtain ⟨hr,rv,_,he,_⟩ := ranks
    ipra_derive [guard,he,hr,rv,basis]
    exact product_of_short_basis q r v e G X y hN guard he (le_trans hr rv) basis
  obtain ⟨ha,rest⟩ := mem_and_iff.mp realBound
  obtain ⟨hy,prod⟩ := mem_and_iff.mp rest
  obtain ⟨nz,cap⟩ := mem_and_iff.mp prod
  refine ⟨ranks,nz,cap,?_⟩
  intro p hp key
  exact ⟨determinant (gramMatrix G Y m) m,y,of_derivation .nil (rationalEq_refl _),
    tests ha hy p hp key⟩

theorem MarkedTest.product_of_gram_tests
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (h : a.gramTests q r v e M H X y (theory D t)) :
    let m := e*v
    let G := product H (a.matrix q) m
    let Y := completeBasis G X m (e*r)
    let Q := multiply (determinant (gramMatrix G Y m) m) y
    productComparison q r v e M Q (theory D t) := by
  obtain ⟨ranks,dim,basis,tests⟩ := h
  exact product_of_basis_splits q r v e M X y _ hN guard ranks basis fun ha hy p hp key =>
    a.split_of_scan q r v e M H _ y p guard dim ha hy hp (tests p hp key)

def gramProductInputs (u : PTm 1) : Prop :=
  let s := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
    ∃ (a : MarkedTest) (r v e M H X y : PTm 1), a.gramTests s r v e M H X y (theory D t)

theorem rh_of_gram_products_at_cutoff (h : gramProductInputs cutoff) : RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D t gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨a,r,v,e,M,H,X,y,tests⟩ := h D t gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  exact ⟨r,v,e,M,_,a.product_of_gram_tests s r v e M H X y hN (dom.ordinary_supply cutoff) tests⟩

#print axioms product_of_basis_splits
#print axioms MarkedTest.product_of_gram_tests
#print axioms rh_of_gram_products_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
