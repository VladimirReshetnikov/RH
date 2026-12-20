import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendRecords

/-! It suffices to check the original local determinants and selected label weights, independent of the interpolation grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open MinorSource (repeatSite records)
open MinorSite (count)
open MinorSubst (factorProduct)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def blocks (V G C : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ s : PTm 1, lt s a.Q ∈ Ω → ∀ j : PTm 1, lt j (count a.records s) ∈ Ω →
    block G C s (entry (entry V s) j) Ω

theorem mass_nonzero (E V G C m b : PTm 1)
    (h : blocks a V G C (theory M x)) :
    nonzero (mass a (records a.records E V G C m a.Q b)) ∈ theory M x := by
  let T := records a.records E V G C m a.Q b
  have all : realNonzero (MinorAxis.factors T a.records a.Q) ∈ theory M x := by
    refine product_in_model _ _ _ ?_
    intro s hs
    let r := count a.records s
    have localFactor : realNonzero (factorProduct G C (repeatSite s r) (entry V s) r) ∈ theory M x := by
      refine product_in_model _ _ _ ?_
      intro j hj
      exact of_derivation (ipra_uses [hj, block_product _ _ _ _ (h s hs j hj)]) (realNonzero_congr
        (repeated_factor G C s (entry V s) r j Prf.hyp0) Prf.hyp1)
    exact of_derivation (ipra_uses [hs, localFactor]) (realNonzero_congr ((MinorAxis.factor_at T a.records zero s).eqTrans
      (record_factor a.records E V G C m a.Q b s Prf.hyp0)) Prf.hyp1)
  exact all.2

#print axioms mass_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
