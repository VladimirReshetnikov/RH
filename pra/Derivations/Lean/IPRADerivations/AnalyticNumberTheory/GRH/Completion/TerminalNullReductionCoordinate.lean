import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionVisible
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! Read a single coordinate of a straightened site as the residue of the weighted natural sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weighted_vector_at coordinateBody coordinate_body_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H s v t : PTm 1)

def siteParameters :=
  let f := a.family s
  let W := replayTable a.p a.degree a.S H a.m a.J a.directions a.marks a.counts
    a.forward a.inverse a.edges a.N a.r s
  transportData a.p a.degree a.S H W (a.localWeights H s (digit a.fullBase v s))
    f.diagram f.marking f.fibres f.count f.size

def siteTerms := pairT (a.siteParameters H s v) (digit a.degree t s)

def siteTotal :=
  ap2 (sumF (coordinateBody rowProductWeight transportBody)) (a.family s).size
    (a.siteTerms H s v t)

theorem site_total_at (hd : Γ ⊢[PRAAx] lt (digit a.degree t s) a.degree) :
    Γ ⊢[PRAAx] entry (a.expansionAt H s (digit a.fullBase v s)) (digit a.degree t s) ≐
      rem (a.siteTotal H s v t) (pw a.p (succ H)) :=
  weighted_vector_at _ _ _ _ _ _ _ hd

theorem site_coordinate_at (i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (coordinateBody rowProductWeight transportBody) i (a.siteTerms H s v t) ≐
      entry (a.localWeights H s (digit a.fullBase v s)) i *
        entry (inst3 (a.replayFactors H) s i (var 0)) (digit a.degree t s) := by
  simp only [replay_factor_at,slot_inst]
  refine (coordinate_body_at _ _ _ _ _).eqTrans ?_
  exact congrMul (transport_weight _ _ _ _ _ _ _ _ _ _ _ _)
    (entry_congr (transport_body _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _))

#print axioms site_total_at
#print axioms site_coordinate_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
