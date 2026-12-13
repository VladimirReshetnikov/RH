import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceChargeTotal

/-! Expose the row histogram of a filling one marked index at a time.
The first occurrence of an index adds its full row count. Every later
occurrence adds zero, so the marked list need not be injective. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open LeanProofs.IPRA.Pigeonhole (cnt cnt_succ)
open TerminalNullFrame (weight_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstMark (J r : PTm n) := eqb (cnt weightBody r (entry J r) J) zero
ipra_subst firstMark [cnt]

private theorem mark_next (u : PTm n) :
    Γ ⊢[PRAAx] marked (u+one) ≐ marked u+eqb u zero := by
  have nz := OrderTactics.ne_zero_of_one_le (le_add_left (Γ := Γ) one u)
  unfold marked
  ipra_rw [eqb_of_ne nz,monus_zero]
  exact eq_add_of_le (Common.eqb_le_one _ _) |>.eqTrans (add_comm _ _)

theorem marked_count_succ (J r v : PTm n) :
    Γ ⊢[PRAAx] marked (cnt weightBody (succ r) v J) ≐
      marked (cnt weightBody r v J)+firstMark J r*eqb (entry J r) v := by
  ipra_rw [cnt_succ]
  rw [weight_at]
  ipra_by_cases hit : entry J r ≐ v
  · ipra_rw [eqb_of_eq hit,Common.mul_one_right]
    refine (mark_next _).eqTrans (congrAdd (.eqRefl _) ?_)
    exact Common.congrEqb (congrAp3 _ (.eqRefl _) hit.eqSymm (.eqRefl _)) (.eqRefl _)
  ipra_rw [eqb_of_ne hit,mul_zero,add_zero,add_zero]

theorem marked_rows_zero (F J h : PTm n) :
    Γ ⊢[PRAAx] markedRows F J zero h ≐ zero := by
  unfold markedRows
  ipra_sum_zero [_hi]
  ipra_rw [marked_rows_at,sum2_zero]
  unfold marked
  ipra_rw [eqb_of_eq (.eqRefl zero),monus_self]

theorem marked_rows_succ (F J r h : PTm n) :
    Γ ⊢[PRAAx] markedRows F J (succ r) h ≐
      markedRows F J r h+firstMark J r*cnt weightBody h (entry J r) F := by
  unfold markedRows cnt
  ipra_sum_lin on h [_hi] using [subst_firstMark]
  rw [Permutation.inst3_mB,weight_at]
  ipra_rw [marked_rows_at,marked_rows_at,marked_count_succ]
  exact congrAdd (.eqRefl _) (congrMul (.eqRefl _) (EulerProduct.eqb_comm' _ _))

#print axioms marked_count_succ
#print axioms marked_rows_zero
#print axioms marked_rows_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
