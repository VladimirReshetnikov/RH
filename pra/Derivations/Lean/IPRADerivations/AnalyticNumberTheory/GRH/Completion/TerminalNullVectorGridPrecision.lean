import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetEstimate

/-! Precision for reading coefficients from evaluations at powers of a prime.
At index i, the node has valuation depth k N (i+1). The terms above i
disappear at the precision needed to read coefficient i, and the earlier
coefficients are already known to at least that precision. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq
  rem_of_balanced_add rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def depth (k N i : PTm n) := k * pw (succ N) (monus N i)
ipra_subst depth []

theorem depth_lower (k N i : PTm n) : Γ ⊢[PRAAx] le k (depth k N i) :=
  le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left k (pw_one_le (Common.one_le_succ N) (monus N i)))

theorem depth_antitone (k N i j : PTm n) (h : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] le (depth k N i) (depth k N j) :=
  mul_le_mul_left _ (pw_le_pw_exp (Common.one_le_succ _)
    (Order.monus_le_of_le_add (le_trans (Common.le_add_monus N j) (add_le_add_right _ h))))

theorem depth_step (k N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (depth k N (succ i) * succ i) (depth k N i) := by
  have e : Γ ⊢[PRAAx] depth k N i ≐ depth k N (succ i) * succ N := by
    unfold depth
    ipra_rw [Common.monus_succ_of_lt hi, pw_succ]
    ipra_ring
  exact le_congr (.eqRefl _) e.eqSymm
    (mul_le_mul_left _ (le_trans hi (le_succ_self N)))

#print axioms depth_lower
#print axioms depth_antitone
#print axioms depth_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
