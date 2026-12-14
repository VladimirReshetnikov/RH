import IPRADerivations.Algebra.FiniteSeries.CongruenceZeroLeading
import IPRADerivations.Algebra.FiniteSeries.LogWeightLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedDifferentials
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector

/-! # The signed differential for period p−1

The selected part of the horizontal coordinate has zero constant
coefficient. Its product with the inverse velocity therefore starts
in degree I, where only the constant term of the latter contributes. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_chi_initial (q p D I R S d a E : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] entry (projectedChi q p D I R S d a E) zero ≐ coeffZero q D := by
  let X := projectedX q D R S d a E
  let W := projectedOmega q D I R S d a E
  have start := jet_vanish_of_constant q D (succ d) X (projected_x_initial _ _ _ _ _ _ _ hq he)
  have low := congruence_part_vanish q D (succ d) I (pred p) X one start
  have prod := jet_vanish_mul q D R S (succ d) _ W one zero low (jet_vanish_trivial _ _ _ _)
  exact jet_vanish_at _ _ _ _ _ _ (jet_vanish_scale _ _ _ (pred q) _ _ prod)
    (Common.one_le_succ d) (le_congr (.eqRefl _) (add_zero one).eqSymm (le_refl one))

theorem ramified_chi_support (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hI : Γ ⊢[PRAAx] le one I)
    (period : Γ ⊢[PRAAx] I ≐ pred p) :
    Γ ⊢[PRAAx] congruenceSupport q D (succ d) I zero (projectedChi q p D I R S d a E) :=
  congruence_support_residue _ _ _ _ _ _ _
    ((congrAp2 remF period.eqSymm (.eqRefl _)).eqTrans (period_rem_zero _ hI))
    (projected_chi_support _ _ _ _ _ _ _ _ _ hq hD hR hI)

theorem ramified_chi_vanish (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hI : Γ ⊢[PRAAx] le one I)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (period : Γ ⊢[PRAAx] I ≐ pred p) :
    Γ ⊢[PRAAx] jetVanish q D (succ d) (projectedChi q p D I R S d a E) I :=
  congruence_zero_vanish _ _ _ _ _ (ramified_chi_support _ _ _ _ _ _ _ _ _ hq hD hR hI period)
    (projected_chi_initial _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) he)

theorem ramified_chi_leading (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (period : Γ ⊢[PRAAx] I ≐ pred p) (live : Γ ⊢[PRAAx] lt I (succ d)) :
    Γ ⊢[PRAAx] entry (projectedChi q p D I R S d a E) I ≐
      scalarVector q D (pred q) (entry (projectedX q D R S d a E) I) := by
  have pos := le_trans Common.one_le_two hq
  have eq := (congrAp2 remF period.eqSymm (.eqRefl _)).eqTrans (period_rem_zero _ hI)
  refine (jet_scale_at _ _ _ _ _ _ live).eqTrans (scalar_right_congr _ _ _ ?_)
  refine (entry_congr (jet_mul_congr _ _ _ _ _
    (congruence_part_residue _ _ _ _ _ _ _ eq) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  exact congruence_part_mul_period _ _ _ _ _ _ _ _ pos hD hI live
    (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR) (projected_x_initial _ _ _ _ _ _ _ pos he)
    (projected_omega_initial _ _ _ _ _ _ _ _ hq hD hR hd he)

theorem project_ramified_chi_leading (q p D I R S U V d a E : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two)
    (period : Γ ⊢[PRAAx] I ≐ pred p) (live : Γ ⊢[PRAAx] lt I (succ d)) :
    Γ ⊢[PRAAx] scalarVector p I one (entry (projectedChi q p D I R S d a E) I) ≐
      scalarVector p I (pred p) (entry (projectedX q D R S d a E) I) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,hdiv,hI,hID,hD2,hR,_,_,_⟩
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  refine (scalar_right_congr _ _ _ (ramified_chi_leading _ _ _ _ _ _ _ _ _ hq
    (le_trans Common.one_le_two hD2) hR hd hI he period live)).eqTrans ?_
  refine (project_scale _ _ _ _ _ _ pos big hdiv hID).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]
  exact coeff_scale_residue _ _ _ _ _ pos (rem_pred_multiple _ _ pos big hdiv)

#print axioms projected_chi_initial
#print axioms ramified_chi_support
#print axioms ramified_chi_vanish
#print axioms ramified_chi_leading
#print axioms project_ramified_chi_leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
