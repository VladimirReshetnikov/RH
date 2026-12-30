import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeFloor

/-! # Integral matrix tests for the local factors of an ordinary query

At a prime p choose a marked representative B and two nonsingular
matrices D and V. Integrality of D B V at p shifts the entire local
cost to the determinants of the two outside matrices and the fixed
multiplier. In particular the test does not ask for the valuation of
the projected determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeFloor (two_sided_nonnegative)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalDivision (rationalEq_refl)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_left value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {Γ : List (Fm PTm 1)} {D : PRAModel} {t : D.V}
  (a : MarkedTest) (q : Request) (r v e M y : PTm 1)

def MarkedTest.integralChange (p U V : PTm 1) :=
  let A := markedProjection q a.witness
  let m := A.columns
  let B := A.projectedTest a.H a.i a.x
  nonzero (determinant U m) ⋏ nonzero (determinant V m) ⋏
    integralMatrix p (product (product U B m) V m) m ⋏
    zle (requiredOrder q r v e M p + value p (determinant U m) + value p (determinant V m))
      (value p y)

theorem MarkedTest.split_of_integral (p U V : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (a.det q))
    (h : Γ ⊢[PRAAx] a.integralChange q r v e M y p U V) :
    Γ ⊢[PRAAx] localSplit q r v e M p (a.det q) y := by
  let A := markedProjection q a.witness
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p (determinant U A.columns) + value p (a.det q) + value p (determinant V A.columns)) :=
    two_sided_nonnegative p U (A.projectedTest a.H a.i a.x) V A.columns
      hp h.andE₁ nz h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  have cost : Γ ⊢[PRAAx] zle
      (requiredOrder q r v e M p + value p (determinant U A.columns) + value p (determinant V A.columns))
      (value p y) := h.andE₂.andE₂.andE₂
  unfold localSplit
  ipra_zle zsl bound + zsl cost

def MarkedTest.primeChanges (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ p, prime p ∈ Ω → comparisonPrime q r v e M (multiply (a.det q) y) p ∈ Ω →
    ∃ (b : MarkedTest) (U V : PTm 1),
      b.comparison a q Ω ∧ b.integralChange q r v e M y p U V ∈ Ω

theorem MarkedTest.tests_of_changes (guard : q.supplyGuard q.tailOrder ∈ theory D t)
    (nz : nonzero (multiply (a.det q) y) ∈ theory D t)
    (h : a.primeChanges q r v e M y (theory D t)) :
    a.localTests q r v e M y (theory D t) := by
  intro p hp key
  obtain ⟨b,U,V,cmp,cert⟩ := h p hp key
  have same := b.same_det a q guard cmp
  refine ⟨b,cmp,b.det q,y,?_,?_⟩
  · exact of_derivation .nil (rationalEq_refl _)
  ipra_derive [hp,nz,same,cert]
  exact b.split_of_integral q r v e M y p U V hp
    ((nonzero_iff_of_rationalEq same).iffMpr (nonzero_left nz)) cert

def integralProductInputs (u : PTm 1) : Prop :=
  let s := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (t : D.V), Generated D t → dominates D t →
    ∃ (b : MarkedTest) (r v e M y : PTm 1) (weights : PTm 2) (L Y p : PTm 1),
      comparisonRanks s r v e M (theory D t) ∧
      b.realFrame s r v e y weights L Y p ∈ theory D t ∧ b.primeChanges s r v e M y (theory D t)

theorem rh_of_integral_products_at_cutoff (h : integralProductInputs cutoff) : RHDerivable := by
  apply rh_of_framed_products_at_cutoff
  intro D t gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨b,r,v,e,m,z,weights,L,Y,p,ranks,frame,tests⟩ := h D t gen dom
  exact ⟨b,r,v,e,m,z,weights,L,Y,p,ranks,frame,
    fun nz => b.tests_of_changes s r v e m z (dom.ordinary_supply cutoff) nz tests⟩

#print axioms MarkedTest.split_of_integral
#print axioms MarkedTest.tests_of_changes
#print axioms rh_of_integral_products_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
