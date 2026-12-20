import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeContraction

/-! Use the computed transpose in the network pairing. A scalar
product of evaluations is changed by acting separately at each site. -/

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

def pivotMatrix := basisMatrix a.records a.Q a.base a.fullBase

theorem pivot_at (i v : PTm 1) :
    inst3 a.pivotMatrix i v (var 0) =
      fstT (changeProduct a.records a.Q a.base a.fullBase i v) := by
  simp only [pivotMatrix,basis_matrix_at,slot_inst]

theorem pivot_scalar_product (f : ZB) (y v : PTm 1) (Y : PTm 3)
    (read : Γ ⊢[PRAAx] productReads (atPoint (integerLiftBody f) y) Y a.base a.Q (var 0)) :
    Γ ⊢[PRAAx] embed (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0)) ≐
      GaussianRationalTupleExpansion.rowProduct (qmul Y (wordFactor a.records a.fullBase v))
        a.base a.Q (var 0) := by
  have h := matrix_choice_sum (Γ := Γ) a.records a.Q a.base a.fullBase v
    (atPoint (integerLiftBody f) y) Y (var 0 : PTm 1) (by simpa only [slot_inst] using read)
  simp only [slot_inst] at h
  unfold schurPolynomial
  rw [column_action_at,slot_inst]
  exact h

#print axioms pivot_at
#print axioms pivot_scalar_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
