import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPairedPrimeFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCombinedModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin

/-! # Charging a two-sided pairing to the three rows of the common chart

Sum the rounded fees over embeddings first. The index occurs twice,
the auxiliary charge once per auxiliary column and the volume once. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalDeterminantPrimeFloor (pairedCost paired_floor)
open RationalPrimeValuation (value)
open TerminalEmbeddingCost (at_prime at_embedding)
open TerminalEmbeddingSource (fees)
open TerminalGainCofinalSource (data)
open TerminalGainPrice (at_variable)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V} (a : Chart)

def chartCost (p Q P J V m : PTm 1) (gain : ZT 1) :=
  let fee (R : ZB) := (fees R one a.degree).val p (var 0)
  pairedCost p Q P J V m gain (fee a.index) (ZT.ofNat a.auxiliary*fee a.gamma) (fee a.volume)

def chartPair (p Q P J V m : PTm 1) (gain : ZT 1) :=
  let mul := RationalMatrixProductDeterminant.product
  chartCost a p Q P J V m gain ⋏ RationalDeterminantPrimeIntegral.integralMatrix p (mul (mul P J m) V m) m

theorem chart_paired_floor (p Q P J V m : PTm 1) (gain : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p) (test : Γ ⊢[PRAAx] chartPair a p Q P J V m gain) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two*gain - a.combined.val p (var 0)) (value p Q) := by
  have left := at_prime (Γ := Γ) a.index a.gamma a.volume a.auxiliary a.degree one p (var 0)
  have right := at_embedding (Γ := Γ) (fees a.index one a.degree) (fees a.gamma one a.degree)
    (fees a.volume one a.degree) a.auxiliary p (var 0)
  rw [at_variable] at right
  dsimp only [chartPair,chartCost] at test
  refine IntOrder.zle_congr ?_ rfl (paired_floor hp test.andE₁ test.andE₂)
  rw [ZT.toZ_sub,ZT.toZ_sub]
  exact congrArg (ZT.toZ Γ (ZT.ofNat two*gain) - ·) ((ZT.toZ_eq left).trans (ZT.toZ_eq right)).symm

theorem local_stacks_of_chart_pairings (s : Inputs) (n t B P Q r N : PTm 1)
    (srcF : source s.leftModulus s.twist ∈ theory M x)
    (srcG : source s.rightModulus s.twist ∈ theory M x)
    (large : le (cutoffWithPlaces s t) n ∈ theory M x) (hB : le one B ∈ theory M x) :
    let z := data s n t B P
    (∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      (smallNonsplit z.twist p z.far ≐ one) ∈ theory M x →
      ∃ U J V m : PTm 1, chartPair a p Q U J V m
        (ZT.ofNat (a.clearing*r)*stackThreshold z p) ∈ theory M x) →
    inactiveChecks z Q a.clearing r N a.combined (theory M x) →
    localStacks z Q a.clearing r N (combinedRow z a.clearing r a.combined) (theory M x) := by
  intro z pairs inactive
  refine local_stacks_of_combined z Q a.clearing r N a.combined ?_ ?_ ?_ inactive
  · ipra_derive [srcF,srcG,large,hB]
    exact (cofinal_margin s n t B P srcF srcG large hB).andE₁
  · ipra_derive []
    exact pw_one_le Common.one_le_two _
  intro p hi hp on
  obtain ⟨U,J,V,m,test⟩ := pairs p hi hp on
  ipra_derive [hp,test]
  exact chart_paired_floor a p Q U J V m _ hp test

#print axioms chart_paired_floor
#print axioms local_stacks_of_chart_pairings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
