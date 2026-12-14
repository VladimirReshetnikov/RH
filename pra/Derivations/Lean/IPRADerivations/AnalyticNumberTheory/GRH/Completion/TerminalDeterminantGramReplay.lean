import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantReplay

/-! # Certify the common Gram determinant by a single replay matrix at each prime -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalModelNumerals (Generated)
open RationalDeterminantGramMatrix (gramMatrix)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)

variable {M : PRAModel} {x : M.V}

/-- The first h*r columns are scaled at the common gain k. The fee for V
uses exactly this multiplicity and gain. Both the metric and the basis are
fixed for all primes. -/
theorem local_stacks_of_replay (gen : Generated M x) (z : SourceData) (H B m h r N : PTm 1) (U : ZB)
    (hH : nonzero (determinant H m) ∈ theory M x)
    (hB : nonzero (determinant B m) ∈ theory M x)
    (rows : ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      ∃ (D V : PTm 1) (k e t g : ZT 1),
        nonzero (determinant D m) ∈ theory M x ∧ nonzero (determinant V m) ∈ theory M x ∧
        columnReplay (theory M x) p D B V m (h*r) k ∧
        zle g (value p (determinant H m)) ∈ theory M x ∧
        zle (value p (determinant D m)) t ∈ theory M x ∧
        zle (value p (determinant V m)) (e-ZT.ofNat (h*r)*k) ∈ theory M x ∧
        zle (stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
          (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0)) k e t g)
          (U.val p (var 0)) ∈ theory M x) :
    localStacks z (determinant (gramMatrix H B m) m) h r N U (theory M x) := by
  apply local_stacks_of_gram z H B m h r N U hH hB
  intro p hi hp
  obtain ⟨D,V,k,e,t,g,hD,hV,replay,hg,ht,he,fee⟩ := rows p hi hp
  exact ⟨D,V,k,e,t,g,hD,hV,replay_matrix gen p D B V m (h*r) k hp replay,hg,ht,he,fee⟩

#print axioms local_stacks_of_replay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
