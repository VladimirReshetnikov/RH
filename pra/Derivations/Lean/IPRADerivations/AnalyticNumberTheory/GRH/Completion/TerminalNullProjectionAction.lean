import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionMatrix

/-! Apply the transposed basis matrix to a projected reading of all marked products. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def projected (W : PTm 2) (Y : PTm 3) (v T : PTm 1) :=
  GaussianRationalFiniteSum.sum
    (sampleValues a.base a.Q W (qmul Y (fixedFactors (wordFactor a.records a.fullBase v))))
    T (var 0 : PTm 1)

theorem pivot_projection (f : ZB) (y v T : PTm 1) (W : PTm 2) (Y : PTm 3)
    (read : Γ ⊢[PRAAx] projectedReads a.base a.Q W Y (atPoint (integerLiftBody f) y) T (var 0)) :
    Γ ⊢[PRAAx] embed (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0)) ≐
      a.projected W Y v T := by
  have h := matrix_projection (Γ := Γ) a.records a.Q a.base a.fullBase v
    (atPoint (integerLiftBody f) y) W Y T (var 0 : PTm 1) read
  simp only [slot_inst] at h
  unfold schurPolynomial
  rw [column_action_at,slot_inst]
  exact h

#print axioms pivot_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
