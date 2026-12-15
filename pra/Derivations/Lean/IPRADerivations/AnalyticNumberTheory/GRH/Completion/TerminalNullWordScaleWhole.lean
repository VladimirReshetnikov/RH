import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockSelection

/-! Compute the whole root exponent before taking its quotient. Unused degree contributes W per unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_whole_exact (p W D J A m d g u : PTm n)
    (hdeg : Γ ⊢[PRAAx] le ((p+one)*m) d)
    (hfee : Γ ⊢[PRAAx] mass p J A m + u ≐ g) :
    Γ ⊢[PRAAx] powerWhole p W D J A m (W*monus d ((p+one)*m) + u) ≐
      quo (W*d + g) (W*D) := by
  unfold powerWhole exponentialGrade
  unfold mass at hfee
  refine congrAp2 quoF ?_ (.eqRefl _)
  ipra_lc natEq hfee - 𝔞 W * natEq (eq_add_of_le hdeg)

#print axioms power_whole_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
