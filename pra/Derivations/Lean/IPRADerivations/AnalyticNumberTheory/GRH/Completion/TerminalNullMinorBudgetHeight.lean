import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetCompare

/-! The frame cost is multiplied by the multiplicity of the height,
which may be smaller than the recorded allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frame (a : FamilyNetwork n) (s h : PTm n) :=
  networkFrame a.p a.degree a.S a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges
    a.N a.r s h

def net (a : FamilyNetwork n) :=
  networkData a.p a.degree a.S a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges a.N a.r

variable (a : FamilyNetwork n)

theorem frame_entry (s h : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB networkMatrix) h (pairT s (net a)) ≐
      frame a s h * entry (entry a.counts s) h :=
  network_at a.p a.degree a.S a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges
    a.N a.r s h

theorem charge_height (L I s h t V r : PTm n)
    (localRate : Γ ⊢[PRAAx] le (L * entry t h) (I * frame a s h))
    (num : Γ ⊢[PRAAx] le (multiplicity V r h) (entry (entry a.counts s) h)) :
    Γ ⊢[PRAAx] le (L * inst2 (oB priceMatrix) h (pairT r (pairT t V)))
      (I * inst2 (rowB networkMatrix) h (pairT s (net a))) := by
  refine le_congr ?_ ?_ (Common.mul_le_mul localRate num)
  · exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (price_height _ _ _ _).eqSymm)
  · exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (frame_entry a s h).eqSymm)

variable {M : PRAModel} {x : M.V}

theorem charge_site (a : FamilyNetwork 1) (L I s t V r : PTm 1)
    (size : bounded V r a.N ∈ theory M x)
    (rate : ∀ h : PTm 1, lt h a.N ∈ theory M x → le (L * entry t h) (I * frame a s h) ∈ theory M x)
    (num : ∀ h : PTm 1, lt h a.N ∈ theory M x →
      le (multiplicity V r h) (entry (entry a.counts s) h) ∈ theory M x) :
    le (L * localSum detBody t V r)
      (I * inst2 (oB networkMatrix) s (pairT a.N (net a))) ∈ theory M x := by
  have bill := sum_le_model (oB priceMatrix) (rowB networkMatrix) L I a.N
    (pairT r (pairT t V)) (pairT s (net a)) (by
      intro h hh
      exact of_derivation (ipra_uses [rate h hh, num h hh]) (charge_height a L I s h t V r Prf.hyp0 Prf.hyp1))
  exact of_derivation (ipra_uses [size, bill]) (le_congr
    (congrMul (.eqRefl L) (regroup t V r a.N Prf.hyp0).eqSymm)
    (congrMul (.eqRefl I) (oB_at networkMatrix s a.N (net a)).eqSymm) Prf.hyp1)

#print axioms frame_entry
#print axioms charge_height
#print axioms charge_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
