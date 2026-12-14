import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvenShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMapMonicEval
import IPRADerivations.Algebra.FiniteSeries.TwistDescent

/-! # A retraction of the embedding X ↦ γ² + 1

The primitive recursive program evaluates the even part at X − 1.
This gives a left inverse on normalized base vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem even_retraction (f : PTm 2) (q D R S r s x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (MonicBasis.basis q D one) x ≐
      shiftedSquare q (two*D) r s (MonicBasis.basis q (two*D) one)) :
    Γ ⊢[PRAAx] coeffRetraction f evenRetraction q D x (evenShiftData q D R S) := by
  have pos := le_trans Common.one_le_two hq
  refine monic_retract _ _ _ _ _ _ _ _ _ _ _ hq hD hR
    (Common.one_le_two_mul D (le_trans Common.one_le_two hD)) hr hom
    (even_additive _ _ _ _ _ pos) (even_scale _ _ _ _ _ pos) ?_
  unfold monicPowerRead
  ipra_enter [hi] with [hq,hD,hR,hr,hx] using [subst_monicPower,subst_inst2,subst_evenShiftData,
    MonicBasis.subst_basis,subst_shiftedSquare,pw]
  exact (congrInst2 evenRetraction (coeff_power_congr _ _ _ _ hx (.eqRefl _)) (.eqRefl _)).eqTrans
    (even_shifted_power _ _ _ _ _ _ _ hq hD hR hr hi)

theorem even_split (f : PTm 2) (q D R S r s x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q (two*D) r s x)
    (hx : Γ ⊢[PRAAx] inst2 f (MonicBasis.basis q D one) x ≐
      shiftedSquare q (two*D) r s (MonicBasis.basis q (two*D) one)) :
    Γ ⊢[PRAAx] splitCoeffMap f evenRetraction q D R S (two*D) r s x (evenShiftData q D R S) := by
  refine .andI (Common.one_le_two_mul D (le_trans Common.one_le_two hD)) (.andI hr (.andI hom ?_))
  exact .andI (even_retraction _ _ _ _ _ _ _ _ hq hD hR hr hom hx)
    (even_scale _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms even_retraction
#print axioms even_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
