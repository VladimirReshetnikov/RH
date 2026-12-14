import IPRADerivations.Algebra.FiniteSeries.GapOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSquare

/-! The half-square and the remaining gap terms have the same lower
bound on their order before reduction to characteristic p. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem head_half_order (q F R S N A a : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (headHalf q F R S N A) (a+a) := by
  have h := jet_vanish_power q F R S N A a two hA
  have e : Γ ⊢[PRAAx] a*two ≐ a+a := by ipra_ring
  ipra_rw [e] at h using [subst_jetVanish]
  exact jet_vanish_scale _ _ _ _ _ _ h

theorem ramified_order (q F R S N A p t a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (ramifiedSeries q F R S N A p t) (a+a) := by
  have gap := gap_row_order q F R S N A p one (succ t) zero a hp hA
  have tail := diagonal_tail_order q F R S N A p t a hp hA
  exact jet_vanish_add _ _ _ _ _ _ (head_half_order q F R S N A a hA)
    (jet_vanish_add _ _ _ _ _ _ (jet_vanish_add _ _ _ _ _ _ gap gap) tail)

#print axioms head_half_order
#print axioms ramified_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
