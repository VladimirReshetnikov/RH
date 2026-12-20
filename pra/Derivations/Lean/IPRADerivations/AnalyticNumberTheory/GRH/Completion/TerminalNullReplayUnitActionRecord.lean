import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionFields

/-! Compute the local site value at an arbitrary scalar argument, with
the actual address dimensions and the single label table read from the
record. This does not require a separate vector of grid samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open MinorSubst (powerSites subst_powerSites)
open MinorAxis (setup sField vField)
open MinorSource (records record_address active)
open MinorSite (count radix diagram siteValues subst_siteValues)
open MinorSubst (minorProd subst_minorProd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_value (D E V G C m Q b s u z y : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    let T := records D E V G C m Q b
    let t := entry T s
    Γ ⊢[PRAAx] MinorSite.value (entry (active T D Q u z) s) (diagram D s) (radix D s) (count D s) y ≐
      minorProd (powerSites u z Q b m) (siteValues (entry E s) (radix D s) m Q y)
        m (sField t) (vField t) (count D s) := by
  intro T t
  refine (SourceEvaluation.sample_product T D Q u z s y shape ok hs).eqTrans ?_
  have a := record_address D E V G C m Q b s hs
  have e := (record_fields D E V G C m Q b s hs).andE₁
  unfold MinorSource.source
  ipra_rw [a.andE₁,a.andE₂.andE₁,a.andE₂.andE₂.andE₁,e] using
    [subst_minorProd,subst_powerSites,subst_siteValues]

#print axioms record_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
