import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionSites

/-! Use all the original marked product readings at once, including words outside the support of the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalFubini (column)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H b l : PTm 1)

def outputWeights :=
  projectionWeights a.p a.degree a.S H a.Q (a.commonFactor H b) l

def markedSamples (M : FamilyNetwork 1) (k : PTm 1) :=
  coordinateSamples M.degree (M.replayFactors k)

def coordinateValue (i : PTm 1) :=
  projectedSum a.p a.degree a.S H a.Q (a.commonFactor H b) (entry (a.factors H) i) l

theorem value_column (i : PTm 1) (hi : Γ ⊢[PRAAx] lt i a.words) :
    Γ ⊢[PRAAx] visibleNat (a.coordinateValue H b l i) ≐
      column (samples a.base a.Q (a.outputWeights H b l) (a.markedSamples H)) i
        (pw a.degree a.Q) (var 0) := by
  have h := visible_column (Γ := Γ) a.p a.degree a.S H a.Q (a.commonFactor H b) l a.base
    (a.replayFactors H) (entry (a.factors H) i) i (var 0 : PTm 1)
    (by simpa only [slot_inst] using a.replay_factors_read H i hi)
  simp only [slot_inst] at h
  exact h

#print axioms value_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
