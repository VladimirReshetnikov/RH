import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendNormalize

/-! Sum the corrected real weights against each accepted word, before taking prime congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalFiniteFubini (column)
open TerminalJetChain (first)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open GaussianRationalSyntheticBounds (natCode)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)
open MinorLift (fullData square)
open MinorAxis (factors)
open RationalGaussianRealPart (realBody real_sum)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem adjusted_sum (T d m h c v : PTm 1)
    (norm : (multiply h (fstT (factors T a.records a.Q)) ≐ natCode c) ∈ theory M x)
    (fit : a.fullFits v ∈ theory M x) :
    let R := retained T a.records a.Q (grid m a.Q)
    let W := adjusted d a.degree a.Q h
    (inst2 (averaged R W (pw m a.Q)) v (var 0) ≐
      multiply (natCode c) (fstT (expansion d a.records a.fullBase v m a.Q a.degree))) ∈ theory M x := by
  intro R W
  let A := realBody (GaussianRationalFubini.columnSumBody square)
  let y := pairT (pw a.degree a.Q) (fullData d a.records a.fullBase v m a.Q)
  rw [averaged_at,slot_inst]
  have eq : (column (first W R) v (pw m a.Q) (var 0) ≐
      scaledSum A (pw m a.Q) (natCode c) y) ∈ theory M x := by
    refine sum_in_model _ _ _ _ _ ?_
    intro u _hu
    exact of_derivation (ipra_uses [norm, fit]) ((normalized_term a T d m h c v u
      Prf.hyp0 Prf.hyp1).eqTrans (scaled_term _ _ _ _).eqSymm)
  exact of_derivation (ipra_uses [eq]) (Prf.hyp0.eqTrans ((sum_homogeneous _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (real_sum _ _ _).eqSymm)))

#print axioms adjusted_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
