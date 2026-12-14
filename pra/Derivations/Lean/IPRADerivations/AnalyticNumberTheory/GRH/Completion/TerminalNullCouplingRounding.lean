import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleBalanceChoice

/-! The shifts chosen for `scale_room` leave strictly less than one
step of size D, on either side of the degree threshold. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDescentClockArithmetic (ceiling_upper ceiling_least)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_strict (p D d L : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (d + D * scaleDebit p D d L) ((p+one)*L + D * scaleCredit p D d L + D) := by
  ipra_cases (le_total d ((p+one)*L)) as [below,above] with [hD]
  · have upper := ceiling_upper (monus ((p+one)*L) d) D hD
    unfold scaleDebit
    ipra_le sl upper + 𝔞 (D * scaleCredit p D d L) with
      natEq (eq_add_of_le below) + natEq (Common.pos_of_one_le hD)
  have debit : _ ⊢[PRAAx] scaleDebit p D d L ≐ zero :=
    le_antisymm (ceiling_least _ D zero hD
      (le_congr above.eqSymm (.eqRefl _) (zero_le _))) (zero_le _)
  have next := Division.lt_mul_succ_quo (x := monus d ((p+one)*L)) (Common.pos_of_one_le hD)
  ipra_rw [debit,mul_zero,add_zero]
  unfold scaleCredit
  ipra_le sl next with -natEq (eq_add_of_le above)

#print axioms scale_strict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
