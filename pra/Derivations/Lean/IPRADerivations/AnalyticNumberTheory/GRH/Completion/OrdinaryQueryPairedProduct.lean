import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedShortBlock

/-! # Ordinary comparison via prime-dependent proportional pairings

The metric G and multiplier y are fixed before choosing p. At a
comparison prime use a lift Z with form D, check proportionality on
the common source, and test Z on the initial short columns. Neither
the auxiliary columns nor a local inverse enters this test. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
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
open RationalDivision (divide)
open RationalLiftCompression (pairing multiplier paired_short_test)
open RationalLocalClearing (restrictionCost)
open RationalLocalDefect (optCarryGain)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul integralRect)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (completeBasis)
open RationalPrimeValuation (nonzero value ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {L : PRAModel} {t : L.V} (q : Request) (r v e M H V U m X R p : PTm 1)

def pairedPrime (Ω : Set (Fm PTm 1)) : Prop :=
  let k := e*v
  let u := e*r
  ∃ (D Z b ρ j : PTm 1) (s : ZT 1),
    nonzero ρ ∈ Ω ∧
    matEq (metricGram D Z b k) (scaleMat ρ (pairing H V U m k) k k) k k ∈ Ω ∧
    integralRect p (scaleMat (ratio p j zero) Z b k) b k ∈ Ω ∧
    zle (requiredOrder q r v e M p + ZT.ofNat (restrictionCost p D Z b b k) +
        ZT.ofNat (two * (PTm.monus k u * j)))
      (ZT.ofNat two * optCarryGain p (matMul Z X b k u) b u s + ZT.ofNat k * value p (divide R ρ)) ∈ Ω

theorem split_of_paired_prime
    (basis : shortBasisBounds q r v e (metricGram H V m (e*v)) X
      (multiplier H V U m (e*v) R) ∈ theory L t)
    (hg : nonzero (determinant (metricGram H V m (e*v)) (e*v)) ∈ theory L t)
    (ha : nonzero (determinant (pairing H V U m (e*v)) (e*v)) ∈ theory L t)
    (hR : nonzero R ∈ theory L t)
    (hp : prime p ∈ theory L t)
    (test : pairedPrime q r v e M H V U m X R p (theory L t)) :
    let k := e*v
    let G := metricGram H V m k
    let g := determinant (gramMatrix G (completeBasis G X k (e*r)) k) k
    localSplit q r v e M p g (multiplier H V U m k R) ∈ theory L t := by
  intro k G g
  obtain ⟨D,Z,b,ρ,j,s,hr,eq,int,bound⟩ := test
  ipra_derive [hp,hg,ha,hR,hr,eq,basis,int,bound]
  have cols := basis.andE₁
  exact paired_short_test hp hg ha hR hr eq cols.andE₁ cols.andE₂.andE₁
    cols.andE₂.andE₂.andE₁ int s (requiredOrder q r v e M p) bound

def pairedTests (Ω : Set (Fm PTm 1)) : Prop :=
  let k := e*v
  let G := metricGram H V m k
  let y := multiplier H V U m k R
  let Y := completeBasis G X k (e*r)
  let Q := multiply (determinant (gramMatrix G Y k) k) y
  comparisonRanks q r v e M Ω ∧ nonzero (determinant (pairing H V U m k) k) ∈ Ω ∧
    nonzero R ∈ Ω ∧ shortBasisBounds q r v e G X y ∈ Ω ∧
    ∀ p, prime p ∈ Ω → comparisonPrime q r v e M Q p ∈ Ω →
      pairedPrime q r v e M H V U m X R p Ω

theorem rh_of_paired_tests_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
           ∃ r v e M H V U m X R, pairedTests s r v e M H V U m X R (theory D x)) :
    RHDerivable := by
  apply rh_of_short_products_at_cutoff
  intro D x gen dom
  let s := (ordinary cutoff).actual cutoff cutoff
  obtain ⟨r,v,e,M,H,V,U,m,X,R,ranks,ha,hR,basis,tests⟩ := h D x gen dom
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) s.N := le_add_left _ _
  exact ⟨r,v,e,M,_,product_of_basis_splits s r v e M X (multiplier H V U m (e*v) R)
    (metricGram H V m (e*v)) hN (dom.ordinary_supply cutoff) ranks basis fun hg _ p hp key =>
      split_of_paired_prime s r v e M H V U m X R p basis hg ha hR hp (tests p hp key)⟩

#print axioms split_of_paired_prime
#print axioms rh_of_paired_tests_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
