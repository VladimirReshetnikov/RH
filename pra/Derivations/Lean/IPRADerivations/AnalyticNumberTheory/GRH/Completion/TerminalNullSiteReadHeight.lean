import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBlock

/-! Sum the individual minor degree bounds in the same order as the raw replay product. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight : PTm 2 := sndT (entry (fstT (var 1)) (var 0)) * sndT (var 1)

theorem weight_at (V B j : PTm n) :
    Γ ⊢[PRAAx] inst2 weight j (pairT V B) ≐ sndT (entry V j)*B := by
  ipra_eval [weight,subst_entry]

theorem height_sum (V B D : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF weight) D (pairT V B) ≐ traceHeightSum V D D * B := by
  refine (sum_scale_bounded weight forwardHeightBody D B V (pairT V B) ?_).eqTrans
    ((mul_comm _ _).eqTrans (congrMul (full_trace_height_sum V D).eqSymm (.eqRefl B)))
  ipra_enter [_hj] using [subst_pairT]
  refine (weight_at _ _ _).eqTrans ?_
  simp only [forwardHeightBody,inst2,subst_entry,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact mul_comm _ _

theorem height_lt (V B D F j : PTm n)
    (size : Γ ⊢[PRAAx] lt (traceHeightSum V D D * B) F) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] lt (sndT (entry V j) * B) F :=
  lt_of_le_of_lt (le_congr (weight_at V B j) (height_sum V B D)
    (sum_term_le weight (x := pairT V B) hj)) size

#print axioms weight_at
#print axioms height_sum
#print axioms height_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
