import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleSplit
import IPRADerivations.Algebra.FiniteSeries.EvaluationHalf

/-! # Normalization and the tangent after shifted rescaling

Every entry is a product. The linear coefficient is preserved when
it is a natural multiple of the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_rescale_normal (q F R S N X a T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let A := offsetRescale q F R S N X a T
    Γ ⊢[PRAAx] jetScale q F N one A ≐ A := by
  have fixed := offset_rescale_unit_action q F R S N X a T hq hF hR
  exact (jet_scale_congr _ _ _ (.eqRefl _) fixed.eqSymm).eqTrans
    ((scale_one_action _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans fixed)

theorem offset_rescale_initial (q F R S N X a T c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] lt a N)
    (init : Γ ⊢[PRAAx] entry T a ≐ coeffScale q F c (coeffUnit q F R S)) :
    Γ ⊢[PRAAx] entry (offsetRescale q F R S N X a T) a ≐ coeffScale q F c (coeffUnit q F R S) := by
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ ha).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ ((coeff_power_congr _ _ _ _ (.eqRefl _) (monus_self a)).eqTrans
    (coeff_power_zero _ _ _ _ _)) init).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR))

#print axioms offset_rescale_normal
#print axioms offset_rescale_initial

end LeanProofs.IPRA.Algebra.FiniteSeries
