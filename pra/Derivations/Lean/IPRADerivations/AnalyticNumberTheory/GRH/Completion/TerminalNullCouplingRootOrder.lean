import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRounding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleOptimal

/-! Identify the exact integral order after clearing a homogeneous coefficient, including exponents below the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1410000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDescentClockArithmetic (ceiling ceiling_lower ceiling_least subst_ceiling)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Lower bound for the order of an integral numerator after clearing
a degree-d coefficient by p^d. Orders are measured in units of 1/D. -/
def rootHeight (p D d L : PTm n) := monus D one * d + (p+one)*L
ipra_subst rootHeight

def rootOrder (p D d L : PTm n) := ceiling (rootHeight p D d L) D
ipra_subst rootOrder [subst_ceiling,subst_rootHeight]

theorem root_order_balance (p D d L : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rootOrder p D d L + scaleCredit p D d L ≐ d + scaleDebit p D d L := by
  have left := scale_room p one D d L hD
  unfold scaleRoom at left
  have upper := ceiling_least (rootHeight p D d L + D*scaleCredit p D d L) D
    (d + scaleDebit p D d L) hD (by
      unfold rootHeight
      ipra_le sl left with 𝔞 d * natEq (eq_add_of_le hD))
  refine le_antisymm (le_congr ?_ (.eqRefl _) upper) ?_
  · unfold rootOrder ceiling
    exact (congrAp2 quoF (by ipra_ring) (.eqRefl _)).eqTrans
      (Division.div_mod_add_mul (Common.pos_of_one_le hD)).andE₁
  · have low := ceiling_lower (rootHeight p D d L) D hD
    have best := scale_optimal p one D d L (rootOrder p D d L) d (le_refl _) hD (by
      unfold scaleRoom rootOrder
      unfold rootHeight at low ⊢
      ipra_le sl low with -𝔞 d * natEq (eq_add_of_le hD))
    exact le_congr (add_comm _ _) (add_comm _ _) best

theorem root_order_strict (p D d L : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (D*rootOrder p D d L) (rootHeight p D d L + D) := by
  have upper := scale_strict p D d L hD
  have eq := root_order_balance p D d L hD
  unfold rootHeight
  ipra_le sl upper with -𝔞 D * natEq eq - 𝔞 d * natEq (eq_add_of_le hD)

#print axioms root_order_balance
#print axioms root_order_strict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
