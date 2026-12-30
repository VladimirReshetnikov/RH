import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramePrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramProduct

/-! # A comparison product from one ordinary kernel table

The real estimate is on short columns for the Gram form of WᵀV.
The same basis completion is used at all primes. The local tests
involve W, its modular factorizations and the volume of the
original columns in this basis. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalOrthogonalBasis (completeBasis)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable (q : Request) (w : RegularWitness) (r v e M X y : PTm 1)

def frameTests (Ω : Set (Fm PTm 1)) : Prop :=
  let m := e*v
  let G := frameMetric q w
  let Y := completeBasis G X m (e*r)
  let Q := multiply (determinant (gramMatrix G Y m) m) y
  comparisonRanks q r v e M Ω ∧ ((markedProjection q w).columns ≐ m) ∈ Ω ∧
    shortBasisBounds q r v e G X y ∈ Ω ∧
    ∀ p, prime p ∈ Ω → comparisonPrime q r v e M Q p ∈ Ω → framePrime q w r v e M Y y p Ω

theorem rh_of_frame_tests_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
           ∃ w r v e M X y, frameTests s w r v e M X y (theory D t)) :
    RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D t gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨w,r,v,e,M,X,y,ranks,dim,basis,tests⟩ := h D t gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  have guard := dom.ordinary_supply cutoff
  exact ⟨r,v,e,M,_,product_of_basis_splits s r v e M X y (frameMetric s w) hN guard ranks basis
    fun _ hy p hp key => split_of_frame_prime s w r v e M _ y p guard dim hy hp (tests p hp key)⟩

#print axioms rh_of_frame_tests_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
