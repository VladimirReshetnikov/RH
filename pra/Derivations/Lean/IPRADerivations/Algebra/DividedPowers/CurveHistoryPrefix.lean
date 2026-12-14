import IPRADerivations.Algebra.DividedPowers.CurveHistory
import IPRADerivations.Algebra.DividedPowers.CurvePrefix

/-! # Extending the curve history preserves every previously computed row -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceHistory (history_prefix)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_history_through (q F R S a b d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] sameThrough (curveHistory q F R S a b d) (curveHistory q F R S a b m) m := by
  unfold sameThrough
  ipra_enter [hj] with [hm] using [subst_curveHistory,subst_entry]
  exact (history_prefix _ _ _ _ _ _ hm hj).eqSymm

theorem curve_history_prefix (q F R S a b d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (curveHistory q F R S a b d) m ≐ entry (curveHistory q F R S a b m) m :=
  same_through_at (curve_history_through q F R S a b d m hm) (le_refl m)

theorem curve_x_prefix (q F R S a b d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] inst2 readX m (curveHistory q F R S a b d) ≐ inst2 readX m (curveHistory q F R S a b m) := by
  have rows := readX_through (curve_history_through q F R S a b d m hm)
  ipra_elim rows at m with [le_refl m] using [subst_inst2]

theorem curve_y_prefix (q F R S a b d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] inst2 readY m (curveHistory q F R S a b d) ≐ inst2 readY m (curveHistory q F R S a b m) := by
  have rows := readY_through (curve_history_through q F R S a b d m hm)
  ipra_elim rows at m with [le_refl m] using [subst_inst2]

theorem curve_v_prefix (q F R S a b d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] inst2 readV m (curveHistory q F R S a b d) ≐ inst2 readV m (curveHistory q F R S a b m) := by
  have rows := readV_through (curve_history_through q F R S a b d m hm)
  ipra_elim rows at m with [le_refl m] using [subst_inst2]

theorem curve_t_prefix (q F R S a b d m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] inst2 readT m (curveHistory q F R S a b d) ≐ inst2 readT m (curveHistory q F R S a b m) := by
  have rows := readT_through (curve_history_through q F R S a b d m hm)
  ipra_elim rows at m with [le_refl m] using [subst_inst2]

#print axioms curve_history_through
#print axioms curve_history_prefix
#print axioms curve_x_prefix
#print axioms curve_y_prefix
#print axioms curve_v_prefix
#print axioms curve_t_prefix

end LeanProofs.IPRA.Algebra.DividedPowers
