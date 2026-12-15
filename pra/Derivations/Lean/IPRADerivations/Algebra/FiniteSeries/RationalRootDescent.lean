import IPRADerivations.Algebra.FiniteSeries.RationalRootFold
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Retract a scaled rational coefficient from an extension

The forward map respects powers and natural scalars. The reverse map
only has to undo it on normalized coefficients. The scalar in a
scaled rational entry already normalizes the power. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_entry_retract (f g : PTm 2) (p k F R S X J r s Y x y i u a : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p k) F R S (pw p k) J r s x)
    (scal : Γ ⊢[PRAAx] homNatScale f (pw p k) F (pw p k) J x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g (pw p k) F x y)
    (gen : Γ ⊢[PRAAx] inst2 f X x ≐ Y)
    (h : Γ ⊢[PRAAx] scaledEntry p k J r s Y i u a) :
    Γ ⊢[PRAAx] scaledEntry p k F R S X i u (inst2 g a y) := by
  refine .andI h.andE₁ ?_
  have image : Γ ⊢[PRAAx] inst2 f (scaledRationalAt p k F R S X i u) x ≐ a := by
    refine Prf.eqTrans ?_ h.andE₂.eqSymm
    unfold scaledRationalAt
    refine (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ _ scal)).eqTrans ?_
    exact scalar_right_congr _ _ _ ((coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (coeff_power_congr _ _ _ _ gen (.eqRefl _)))
  refine (congrInst2 g image.eqSymm (.eqRefl _)).eqTrans (coeff_retraction_at _ _ _ _ _ _ _ ret ?_)
  unfold scaledRationalAt
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

#print axioms scaled_entry_retract

end LeanProofs.IPRA.Algebra.FiniteSeries
