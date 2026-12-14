import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDifferentials
import IPRADerivations.Algebra.FiniteSeries.CongruenceLeading

/-! # Leading coefficient of the signed differential χ

The factor ω has constant term one. Since p − 1 is the least
degree of its residue class, the degree-(p − 1) coefficient of χ
is the negative of that coefficient of the outer polynomial L. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_chi_leading (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (gap : Γ ⊢[PRAAx] lt (pred p) I) (live : Γ ⊢[PRAAx] lt (pred p) (succ d)) :
    Γ ⊢[PRAAx] entry (projectedChi q p D I R S d a E) (pred p) ≐
      coeffScale q D (pred q) (entry (projectedX q D R S d a E) (pred p)) := by
  refine (jet_scale_at _ _ _ _ _ _ live).eqTrans (scalar_right_congr _ _ _ ?_)
  exact congruence_part_mul_leading _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hD gap live
    (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR)
    (projected_omega_initial _ _ _ _ _ _ _ _ hq hD hR hd he)

#print axioms projected_chi_leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
