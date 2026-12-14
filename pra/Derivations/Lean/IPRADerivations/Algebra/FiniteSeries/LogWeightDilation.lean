import IPRADerivations.Algebra.FiniteSeries.JetDilationSum
import IPRADerivations.Algebra.FiniteSeries.LogWeightSums

/-! # Dilating the outer logarithmic integral

The rectangular sum is a polynomial in Y. Dilating Y therefore
dilates the whole sum, with no condition on its constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_outer_dilation (p h F R S N d U Y χ ω t : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p h)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F)) :
    let D := jetDilation (pw p h) F N t
    Γ ⊢[PRAAx] D (logOuterSum p h F R S N d U Y χ ω) ≐
      logOuterSum p h F R S N d U (D Y) χ ω := by
  refine jet_dilation_sum logOuterBody logOuterBody _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [_hi] with [hq,hF,hR] using [pw,subst_logOuterData,subst_jetDilation,subst_inst2]
  refine (jet_dilation_congr _ _ _ _ (log_outer_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (log_outer_at _ _ _ _ _ _ _ _ _ _ _ _).eqSymm
  exact jet_dilation_monomial_power _ _ _ _ _ _ _ _ _ hq hF hR

#print axioms log_outer_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
