import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramReplay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Replay at the common threshold and the projected index cap -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalGainCofinalSource (data)
open TerminalOriginalPrimeExponent (SourceData)

variable {M : PRAModel} {x : M.V}

/-- At each prime d counts the columns needing the index allowance.
Only the h*r main columns have to earn the common threshold. -/
def thresholdReplay (z : SourceData) (H m h r N : PTm 1) (U : ZB) (Ω : Set (Fm PTm 1))
    (expand : PTm 1 → PTm 1 → PTm 1 → Prop) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
    ∃ (D V d : PTm 1) (t g : ZT 1),
      nonzero (determinant D m) ∈ Ω ∧ nonzero (determinant V m) ∈ Ω ∧
      expand p D V ∧
      zle g (value p (determinant H m)) ∈ Ω ∧
      zle (value p (determinant D m)) t ∈ Ω ∧
      zle (value p (determinant V m))
        (ZT.ofNat (carryCap z p d) - ZT.ofNat (h*r)*stackThreshold z p) ∈ Ω ∧
      stackReserve z p h r d t g (U.val p (var 0)) ∈ Ω

theorem local_stacks_of_threshold (gen : Generated M x) (z : SourceData)
    (H B m h r N : PTm 1) (U : ZB)
    (hL : le one z.lifts ∈ theory M x) (hZ : le one z.baseLogDen ∈ theory M x)
    (hH : nonzero (determinant H m) ∈ theory M x)
    (hB : nonzero (determinant B m) ∈ theory M x)
    (rows : thresholdReplay z H m h r N U (theory M x)
      (fun p D V => columnReplay (theory M x) p D B V m (h*r) (stackThreshold z p))) :
    localStacks z (determinant (gramMatrix H B m) m) h r N U (theory M x) := by
  apply local_stacks_of_replay gen z H B m h r N U hH hB
  intro p hi hp
  obtain ⟨D,V,d,t,g,hD,hV,replay,hg,ht,he,reserve⟩ := rows p hi hp
  refine ⟨D,V,stackThreshold z p,ZT.ofNat (carryCap z p d),t,g,hD,hV,replay,hg,ht,he,?_⟩
  have room : stackReserve z p h r d t g (U.val p (var 0)) ∈ theory M x := reserve
  ipra_derive [hL,hZ,room]
  exact stack_fee_at_source z p h r d t g _ hL hZ room

/-- Both positivity conditions hold identically for the cofinal source. -/
theorem local_stacks_at_cofinal_threshold (gen : Generated M x) (s : Inputs)
    (a t b P H B m h r N : PTm 1) (U : ZB)
    (hH : nonzero (determinant H m) ∈ theory M x)
    (hB : nonzero (determinant B m) ∈ theory M x)
    (rows : thresholdReplay (data s a t b P) H m h r N U (theory M x)
      (fun p D V => liftExpansion (theory M x) (data s a t b P) p D B V m (h*r))) :
    localStacks (data s a t b P) (determinant (gramMatrix H B m) m) h r N U (theory M x) := by
  refine local_stacks_of_threshold gen (data s a t b P) H B m h r N U ?_ ?_ hH hB ?_
  · ipra_derive []
    exact pw_one_le Common.one_le_two _
  · ipra_derive []
    exact GammaEulerMesh.factorial_positive _
  intro p hi hp
  obtain ⟨D,V,d,t',g,hD,hV,expansion,rest⟩ := rows p hi hp
  exact ⟨D,V,d,t',g,hD,hV,replay_of_lifts gen (data s a t b P) p D B V m (h*r) hp expansion,rest⟩

#print axioms local_stacks_of_threshold
#print axioms local_stacks_at_cofinal_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
