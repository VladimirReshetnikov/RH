import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleBalance
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianDescentClockArithmetic
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula

/-! Round a shortfall upward and a surplus downward. These shifts also cover edges of exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDescentClockArithmetic (ceiling subst_ceiling ceiling_lower)
open private monus_balance from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleDebit (p D d m : PTm n) := ceiling (monus ((p+one)*m) d) D
def scaleCredit (p D d m : PTm n) := quo (monus d ((p+one)*m)) D

ipra_subst scaleDebit [subst_ceiling]
ipra_subst scaleCredit

theorem scale_room (p W D d m : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] scaleRoom p W D d m (scaleDebit p D d m) (scaleCredit p D d m) := by
  have debit := ceiling_lower (monus ((p+one)*m) d) D hD
  have credit := Division.mul_quo_le (x := monus d ((p+one)*m)) (Common.pos_of_one_le hD)
  have balance := monus_balance (Γ := Γ) ((p+one)*m) d
  have room := le_trans (le_congr (.eqRefl _) balance (add_le_add_left _ credit))
    (add_le_add_left _ debit)
  unfold scaleRoom scaleDebit scaleCredit
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left W room)

#print axioms scale_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
