import IPRADerivations.Algebra.FiniteSeries.JetEulerDilation
import IPRADerivations.Algebra.FiniteSeries.Monomial

/-! # A monomial changes only its own second Euler row

This remains true after dilation and a coefficient action, even when
the two input series have not been reduced coefficientwise. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_euler_second_act_dilation_add_monomial (q F R S N p C H e V j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hj : Γ ⊢[PRAAx] lt j N) (miss : Γ ⊢[PRAAx] neg (e ≐ j)) :
    let L A := jetAct q F R S N C (jetDilation q F N p A)
    let E := jetEuler q F N
    let row A := entry (E (jetAdd q F N (E (L A)) (jetScale q F N (pred q) (L A)))) j
    Γ ⊢[PRAAx] row (jetAdd q F N H (jetMonomial q F N e V)) ≐ row H := by
  have read := (jet_add_at q F N H (jetMonomial q F N e V) j hj).eqTrans
    (sum_congr _ _ (.eqRefl _) (jet_monomial_miss _ _ _ _ _ _ hj miss))
  refine (jet_euler_second_act_dilation _ _ _ _ _ _ _ _ _ hq hF hj).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_euler_second_act_dilation _ _ _ _ _ _ _ _ _ hq hF hj).eqSymm
  refine scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) read).eqTrans ?_)
  refine (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (empty_product _ _ _ _ _)).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans (zero_add_product _ _ _ _ _ _ hq)

#print axioms jet_euler_second_act_dilation_add_monomial

end LeanProofs.IPRA.Algebra.FiniteSeries
