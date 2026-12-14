import IPRADerivations.Algebra.DividedPowers.OrdinaryPoint
import IPRADerivations.Algebra.FiniteSeries.RescaleIteration
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear

/-! # Recover both components of a polynomial action

If X = U(Y) and an outer polynomial g sends Y to its value
at speed r, substituting g into U also represents the first
coordinate at r. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem point_of_action (X Y U r g : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y U)
    (act : Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) r Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y g) :
    Γ ⊢[PRAAx] representsPoint c.q c.F c.R c.S c.N X Y r
      (evalJet c.q c.F c.R c.S c.N (succ c.N) g U) g := by
  refine .andI (.eqSymm ?_) act.eqSymm
  refine (jet_rescale_congr _ _ _ _ _ (.eqRefl _) recover).eqTrans ?_
  refine (jet_rescale_eval _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans ?_
  exact (eval_jet_congr _ _ _ _ _ _ act (.eqRefl _)).eqTrans
    (eval_jet_comp_same _ _ _ _ _ _ _ _ c.hq c.hF c.hR low).eqSymm

#print axioms point_of_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
