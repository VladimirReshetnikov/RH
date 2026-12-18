import IPRADerivations.Algebra.FiniteSeries.CoefficientBlocks
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Evaluation at a nilpotent element

If `X^I = 0`, the evaluation at `X` of a vector of scalars reads only its
first `I` entries (`packed_eval_nilpotent`). The remaining terms carry a power
`X^(I+i) = X^I·X^i`. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Evaluation at an element whose `I`-th power is zero ignores the entries from `I` on. -/
theorem packed_eval_nilpotent (q J r s X I e A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (nil : Γ ⊢[PRAAx] coeffPower q J r s X I ≐ coeffZero q J) :
    Γ ⊢[PRAAx] packedEval q J r s X (I+e) A ≐ packedEval q J r s X I A := by
  have pos := le_trans Common.one_le_two hq
  unfold packedEval
  refine (fold_split packedEvalTerm q J _ I e pos).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (fold_zero (offB packedEvalTerm) q J e _ ?_)).eqTrans
    ((add_comm_vec _ _ _ _).eqTrans (empty_add_fold _ _ _ _ _ pos))
  ipra_enter [_hi] with [hq,hJ,hr,nil] using [subst_crossData,subst_pairT,subst_coeffZero,
    subst_coeffPower]
  refine (inst2_offB_pair packedEvalTerm _ _ _).eqTrans ?_
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((coeff_power_add _ _ _ _ _ _ _ hq hJ hr).eqTrans
    ((mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)))).eqTrans ?_
  exact scalar_zero_vec _ _ _

#print axioms packed_eval_nilpotent

end LeanProofs.IPRA.Algebra.FiniteSeries
