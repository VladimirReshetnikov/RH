import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction

/-! # Prescribe the power of a shifted square

The relation word may be evaluated in a different presentation.
Only the even powers below degree 2D must agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_scaled (q F b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F b A) ≐ coeffScale q F b A := by
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [one_mul] using [subst_coeffScale]

theorem one_row (q F R S A B D d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (row q F R S A B D d) ≐ row q F R S A B D d := by
  ipra_induct_upto d using [subst_row,subst_coeffScale]
  · unfold row
    ipra_rw [coeff_sum_zero] using [subst_coeffScale]
    exact scalar_zero_vec _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_row,subst_coeffScale]
    ipra_rw [row_succ,scalar_sum_vec _ _ _ _ _ hq,ih] using [subst_coeffScale,subst_coeffAdd]
    exact sum_congr _ _ (.eqRefl _) (one_scaled _ _ _ _ hq)

variable [ModularCoefficients]

/-- Prescribe the top power by subtracting a previously computed row.
The auxiliary row may use a different presentation of the algebra. -/
theorem square_sum_root (q D R S r s Y A B C Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one (two*D))
    (hR : Γ ⊢[PRAAx] lt R (pw q (two*D)))
    (same : let F := two*D
      Γ ⊢[PRAAx] row q F R S (coeffPower q F R S Y two) A D D ≐ row q F r s B C D D)
    (fixed : Γ ⊢[PRAAx] coeffScale q (two*D) one Z ≐ Z)
    (top : let F := two*D
      Γ ⊢[PRAAx] coeffPower q F R S Y F ≐ coeffScale q F one
        (coeffAdd q F Z (coeffScale q F (pred q) (row q F r s B C D D)))) :
    let F := two*D
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F (coeffPower q F R S Y two) A) D ≐ Z := by
  have pos := le_trans Common.one_le_two hq
  refine (square_sum_power _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  refine (sum_congr _ _ top same).eqTrans ?_
  refine coeff_add_of_sub _ _ _ _ _ pos (one_row _ _ _ _ _ _ _ _ pos) fixed ?_
  exact (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ fixed (one_scaled _ _ _ _ pos))

theorem shifted_square_root (q D R S r s Y y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one (two*D))
    (hR : Γ ⊢[PRAAx] lt R (pw q (two*D))) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (low : Γ ⊢[PRAAx] evenAgreement q (two*D) R S r s Y y D)
    (fixed : Γ ⊢[PRAAx] coeffScale q (two*D) one Z ≐ Z)
    (top : let F := two*D
      Γ ⊢[PRAAx] coeffPower q F R S Y F ≐ coeffScale q F one
        (coeffAdd q F Z (coeffScale q F (pred q) (shiftedLower q F r s y D)))) :
    Γ ⊢[PRAAx] coeffPower q (two*D) R S (shiftedSquare q (two*D) R S Y) D ≐ Z :=
  square_sum_root q D R S r s Y _ _ _ Z hq hF hR
    (shifted_row_congr _ _ _ _ _ _ _ _ _ _ hq hF hR hr low) fixed top

#print axioms one_scaled
#print axioms one_row
#print axioms square_sum_root
#print axioms shifted_square_root

end LeanProofs.IPRA.Algebra.FiniteSeries
