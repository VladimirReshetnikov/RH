import IPRADerivations.Algebra.FiniteSeries.ScalarPowerExchange
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation

/-! # Evaluating an ascending sequence of coefficients

Entry i of the stored sequence multiplies the ith power. Both programs
use the same finite sum, including at length zero. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_power_sum_eq_packed_eval (r : PTm 2) (q F R S W k x : PTm n) :
    Γ ⊢[PRAAx] scalarPowerSum r q F R S W k x ≐ packedEval q F R S W k (sequence r k x) := by
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_productData,subst_crossData,subst_sequence]
  ipra_rw [scalar_power_body_at,monic_eval_term,sequence_decode r (x := Syn.shift x) hi]
    using [subst_coeffScale]

#print axioms scalar_power_sum_eq_packed_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
