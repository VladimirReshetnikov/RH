import IPRADerivations.Algebra.FiniteSeries.ScalarShift
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot
import IPRADerivations.Algebra.FiniteSeries.ShiftedPowers

/-! # Prescribing the Dth power of Y² + δ

Agreement of the even powers through degree 2D − 2 suffices both
to compute the required top relation and to compare lower powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_powers_agree (q F R S r s Y y δ D i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (h : Γ ⊢[PRAAx] evenAgreement q F R S r s Y y D) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] coeffPower q F R S (translatedSquare q F R S Y δ) i ≐
      coeffPower q F r s (translatedSquare q F r s y δ) i := by
  refine (square_sum_power _ _ _ _ _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (square_sum_power _ _ _ _ _ _ _ hq hF hr).eqSymm)
  refine sum_congr _ _ (translated_row_congr _ _ _ _ _ _ _ _ _ _ _ hq hF hR hr ?_)
    (even_agreement_at _ _ _ _ _ _ _ _ _ _ h hi)
  unfold evenAgreement at *
  ipra_enter [hj] with [hi] using [subst_coeffPower]
  exact h.allOpen.wk.impE (lt_of_lt_of_le hj (le_of_lt hi))

variable [ModularCoefficients]

theorem translated_square_root (q D R S r s Y y δ Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one (two*D))
    (hR : Γ ⊢[PRAAx] lt R (pw q (two*D))) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D)))
    (low : Γ ⊢[PRAAx] evenAgreement q (two*D) R S r s Y y D)
    (fixed : Γ ⊢[PRAAx] coeffScale q (two*D) one Z ≐ Z)
    (top : let F := two*D
      Γ ⊢[PRAAx] coeffPower q F R S Y F ≐ coeffScale q F one
        (coeffAdd q F Z (coeffScale q F (pred q) (translatedLower q F r s y δ D)))) :
    Γ ⊢[PRAAx] coeffPower q (two*D) R S (translatedSquare q (two*D) R S Y δ) D ≐ Z :=
  square_sum_root q D R S r s Y _ _ _ Z hq hF hR
    (translated_row_congr _ _ _ _ _ _ _ _ _ _ _ hq hF hR hr low) fixed top

#print axioms translated_powers_agree
#print axioms translated_square_root

end LeanProofs.IPRA.Algebra.FiniteSeries
