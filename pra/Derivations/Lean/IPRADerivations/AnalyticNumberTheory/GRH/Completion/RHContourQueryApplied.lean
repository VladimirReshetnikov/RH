import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryIntegrals
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete

/-! The ordinary schedule stores its parameters directly as unary
programs. Read both vertex quantifiers at
the identity argument. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryApplied

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianRationalMetric (bounded)
open RHContourMellinExplicitCompare (cost)
open RHContourQueryIntegralClocks (barrier)
open RHContourQueryReserve (reserve)

variable {Γ : List (Fm PTm 1)}

theorem parts (q d b e J t C E K κ m A H : PTm 1)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hK : Γ ⊢[PRAAx] bounded K A one) (hκ : Γ ⊢[PRAAx] bounded κ H one)
    (he : Γ ⊢[PRAAx] le (reserve q b m) e) (ht : Γ ⊢[PRAAx] le (barrier q b m) t) :
    Γ ⊢[PRAAx] RHContourQueryVertices.integrals q d b (succ m) e (var 0) J t C E K κ m
      (cost A H) := by
  have h := RHContourQueryIntegrals.integrals (Γ := Γ) q d b (succ m) e (var 0) J t C E K κ m A H
  simp only [scalarAt_var] at h
  exact h hb hE hC hK hκ (.eqRefl _) he ht

#print axioms parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryApplied
