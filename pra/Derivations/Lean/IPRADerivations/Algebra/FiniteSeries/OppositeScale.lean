import IPRADerivations.Algebra.FiniteSeries.TaylorDilation
import IPRADerivations.Algebra.FiniteSeries.ModularScale
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Opposite multiples of a jet cancel modulo q -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem jet_opposite_scale (q F N m A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetScale q F N m A)
      (jetScale q F N m (jetScale q F N (pred q) A)) ≐ jetZero q F N := by
  have eq : Γ ⊢[PRAAx] m + m * pred q ≐ m * q := by
    refine (add_comm _ _).eqTrans ?_
    exact (mul_succ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) (Common.pos_of_one_le hq).eqSymm)
  refine (jet_add_congr _ _ _ (.eqRefl _) (jet_scale_comp _ _ _ _ _ _ hq)).eqTrans ?_
  refine (jet_scale_add _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (jet_scale_congr _ _ _ eq (.eqRefl _)).eqTrans (Prf.eqTrans (jet_scale_comp _ _ _ _ _ _ hq).eqSymm ?_)
  exact (jet_scale_congr _ _ _ (.eqRefl _) (jet_scale_modulus _ _ _ _ hq)).eqTrans
    (jet_scale_zero_series _ _ _ _)

#print axioms jet_opposite_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
