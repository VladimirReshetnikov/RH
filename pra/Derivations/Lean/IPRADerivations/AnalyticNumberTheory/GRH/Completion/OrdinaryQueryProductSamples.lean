import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFiniteSamples

/-! # Test one product before choosing its Gram and lift factors

The sampled test uses only the sum of the two valuations. The precision
for the dyadic lift can change with the split, but the three source
parameters in the local error are independent of that precision. Pass
to all primes before splitting so that denominators of the new factors
need no extra tests. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero value congr_value nonzero_left nonzero_right value_multiply one_value)
open RHEndpointUnit (cutoff)

variable {D : PRAModel} {x : D.V} (q : Request) {r v e Q g y M : PTm 1}

theorem sampled_of_product {Γ : List (Fm PTm 1)} {p d l : PTm 1}
    (hp : Γ ⊢[PRAAx] prime p) (nz : Γ ⊢[PRAAx] nonzero Q)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply g y) Q)
    (h : Γ ⊢[PRAAx] (clearingPair q r v e Q scalarOne).sampledValue q M d l p) :
    Γ ⊢[PRAAx] (clearingPair q r v e g y).sampledValue q M d l p := by
  have prod := congr_value p _ _ hp nz eq
  have pair := value_multiply p g y hp (nonzero_left prod.andE₁) (nonzero_right prod.andE₁)
  have vals : ZT.toZ Γ (value p Q + value p scalarOne) = ZT.toZ Γ (value p g + value p y) := by
    rw [ZT.toZ_add, ZT.toZ_eq (one_value p hp).andE₂, ← ZT.toZ_eq prod.andE₂, ZT.toZ_eq pair.andE₂]
    simp only [ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.add_zero]
  dsimp only [NormPair.sampledValue,NormPair.localAt] at h ⊢
  rw [clearing_error_eq q r v e Q scalarOne] at h
  rw [clearing_error_eq q r v e g y]
  dsimp only [NormPair.factors,NormFactors.power,clearingPair] at h ⊢
  refine IntOrder.zle_congr ?_ rfl h
  simp only [ZT.toZ_mul,ZT.toZ_sub,vals]

theorem represented_of_product
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (nz : nonzero Q ∈ theory D x)
    (tests : finiteSamples q r v e Q scalarOne M (theory D x))
    (eq : rationalEq (multiply g y) Q ∈ theory D x) :
    representedTests q r v e g y M D x := by
  obtain ⟨hr,rv,rank,he,hm,all⟩ := represented_of_finite q hN tests
  refine ⟨hr,rv,rank,he,hm,?_⟩
  intro p hp
  obtain ⟨a,b,c,cls,test⟩ := all p hp
  refine ⟨a,b,c,cls,?_⟩
  ipra_derive [hp,nz,eq,test]
  exact sampled_of_product q hp nz eq test

def productSampleInputs (u : PTm 1) :=
  let t := (ordinary u).actual cutoff u
  ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
    ∃ r v e Q M, nonzero Q ∈ theory D x ∧ finiteSamples t r v e Q scalarOne M (theory D x) ∧
      ∃ g y, rationalEq (multiply g y) Q ∈ theory D x ∧
        realInputs t (clearingPair t r v e g y) (theory D x)

theorem represented_of_product_inputs (u : PTm 1) (h : productSampleInputs u) :
    representedInputs u := by
  intro D x gen dom
  obtain ⟨r,v,e,Q,M,nz,tests,g,y,eq,real⟩ := h D x gen dom
  exact ⟨r,v,e,g,y,M,represented_of_product _ (le_add_left _ _) nz tests eq,real⟩

theorem rh_of_product_samples_at_cutoff (h : productSampleInputs cutoff) : RHDerivable :=
  rh_of_represented_inputs_at_cutoff (represented_of_product_inputs cutoff h)

#print axioms sampled_of_product
#print axioms represented_of_product
#print axioms represented_of_product_inputs
#print axioms rh_of_product_samples_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
