import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCorrespondences

/-! # Applying the projected determinant comparison to the ordinary RH criterion

The real estimate uses one marked space and a fixed rational multiplier.
At a relevant prime we may keep this test or choose another marked
space on which to prove the local inequality. In the latter case a
correspondence comparison transports the product back. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 55000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl rationalEq_trans)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

structure MarkedTest where
  witness : RegularWitness
  H : PTm 2
  i : PTm 1
  x : PTm 1

variable {D : PRAModel} {t : D.V} (a b : MarkedTest) (q : Request) (r v e M y : PTm 1)

def MarkedTest.det : PTm 1 :=
  let A := markedProjection q a.witness
  determinant (A.projectedTest a.H a.i a.x) A.columns

def MarkedTest.comparison (Ω : Set (Fm PTm 1)) : Prop :=
  let A := markedProjection q a.witness
  let B := markedProjection q b.witness
  a = b ∨ ∀ k : PTm 1, le k A.columns ∈ Ω →
    correspondenceApproximation q a.witness b.witness Ω
      (A.testOperator a.H a.i a.x) (B.testOperator b.H b.i b.x) k

theorem MarkedTest.same_det (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (h : a.comparison b q (theory D t)) : rationalEq (a.det q) (b.det q) ∈ theory D t := by
  rcases h with rfl | rows
  · exact of_derivation .nil (rationalEq_refl _)
  exact (mem_and_iff.mp (query_determinants_of_correspondences q a.witness b.witness
    a.H b.H a.i b.i a.x b.x guard rows)).2

def MarkedTest.localTests (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ p, prime p ∈ Ω → comparisonPrime q r v e M (multiply (a.det q) y) p ∈ Ω →
    ∃ c : MarkedTest, c.comparison a q Ω ∧ splitAt q r v e M (multiply (c.det q) y) Ω p

theorem MarkedTest.transfer (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (tests : a.localTests q r v e M y (theory D t)) (p : PTm 1) (hp : prime p ∈ theory D t)
    (key : comparisonPrime q r v e M (multiply (a.det q) y) p ∈ theory D t) :
    splitAt q r v e M (multiply (a.det q) y) (theory D t) p := by
  obtain ⟨c,cmp,g,z,eq,localBound⟩ := tests p hp key
  have same := c.same_det a q guard cmp
  refine ⟨g,z,?_,localBound⟩
  ipra_derive [eq,same]
  exact rationalEq_trans eq (rationalEq_multiply_congr same (rationalEq_refl y))

def MarkedTest.productTests (Ω : Set (Fm PTm 1)) : Prop :=
  let Q := multiply (a.det q) y
  comparisonRanks q r v e M Ω ∧ nonzero Q ∈ Ω ∧ shortProductBound q r v e Q ∈ Ω ∧
    a.localTests q r v e M y Ω

def projectedProductInputs (u : PTm 1) : Prop :=
  let s := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
    ∃ (a : MarkedTest) (r v e M y : PTm 1), a.productTests s r v e M y (theory D t)

theorem short_products_of_projected (u : PTm 1) (h : projectedProductInputs u) :
    shortProductInputs u := by
  intro D t gen dom
  obtain ⟨a,r,v,e,m,z,ranks,nz,cap,tests⟩ := h D t gen dom
  exact ⟨r,v,e,m,_,ranks,nz,cap,a.transfer _ r v e m z (dom.ordinary_supply u) tests⟩

theorem rh_of_projected_products_at_cutoff (h : projectedProductInputs cutoff) : RHDerivable :=
  rh_of_short_products_at_cutoff (short_products_of_projected cutoff h)

#print axioms MarkedTest.same_det
#print axioms MarkedTest.transfer
#print axioms short_products_of_projected
#print axioms rh_of_projected_products_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
