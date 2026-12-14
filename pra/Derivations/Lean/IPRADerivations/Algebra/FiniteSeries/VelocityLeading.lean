import IPRADerivations.Algebra.FiniteSeries.EvaluationClassZero
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # The first correction of a parameter with scalar tangent

In the velocity equation T' = p B(T), row I sees only the tangent
of T and coefficient I of B when B is supported at multiples of I.
The explicit unit action allows unreduced coefficient representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem velocity_leading (q F R S p d I T B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hI : Γ ⊢[PRAAx] le one I)
    (hd : Γ ⊢[PRAAx] le I d) (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (tangent : Γ ⊢[PRAAx] entry T one ≐ coeffScale q F p (coeffUnit q F R S))
    (supp : Γ ⊢[PRAAx] congruenceSupport q F (succ d) I zero B)
    (step : Γ ⊢[PRAAx] coeffScale q F (succ I) (entry T (succ I)) ≐
      coeffScale q F p (entry (evalJet q F R S d (succ d) T B) I)) :
    Γ ⊢[PRAAx] coeffScale q F (pw p (succ I))
      (coeffMul q F R S (coeffUnit q F R S) (entry B I)) ≐
      coeffScale q F (succ I) (entry T (succ I)) := by
  have pos := le_trans Common.one_le_two hq
  have lead := eval_jet_class_zero_leading q F R S d (succ d) T B I pos low supp hI hd
    (Common.lt_succ_of_le hd)
  refine Prf.eqSymm (step.eqTrans ?_)
  ipra_rw [lead,tangent,coeff_power_scaled_unit _ _ _ _ _ _ hq hF hR,
    coeff_scalar_right _ _ _ _ _ _ _ pos hF,scale_mul _ _ _ _ _ pos,pw_succ]
    using [subst_coeffScale,subst_coeffMul,subst_coeffPower]
  ipra_rw [mul_comm p (pw p I),coeff_mul_comm _ _ _ _ (entry B I) _ pos hF]
    using [subst_coeffScale]

#print axioms velocity_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
