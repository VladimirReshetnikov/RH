import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # Translating a square by a scalar

The coefficient of Y^(2i) in (Y² + δ)^D is binom(D,i) δ^(D−i).
Consequently the lower terms can be computed before choosing the
relation in degree 2D, even for a scalar given by an open term. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def translatedSquare (q F R S Y δ : PTm n) :=
  coeffAdd q F (coeffPower q F R S Y two) (coeffScalar q F R S δ)
omit [Coefficients] in
ipra_subst translatedSquare [subst_coeffAdd, subst_coeffPower, subst_coeffScalar]

def translatedLower (q F R S Y δ D : PTm n) :=
  row q F R S (coeffPower q F R S Y two) (coeffScalar q F R S δ) D D
omit [Coefficients] in
ipra_subst translatedLower [subst_row, subst_coeffPower, subst_coeffScalar]

theorem cell_with_scalar (q F R S U δ D i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cell q F R S U (coeffScalar q F R S δ) D i ≐
      coeffScale q F (binom D i * pw δ (monus D i)) (coeffPower q F R S U i) := by
  have pos := le_trans Common.one_le_two hq
  unfold cell powerPair
  refine Prf.eqTrans (scalar_right_congr _ _ _ ?_) (scale_mul _ _ _ _ _ pos)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_scalar_power _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_power_unit _ _ _ _ _ _ hq hF hR)

theorem translated_cell (q F R S Y δ D i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cell q F R S (coeffPower q F R S Y two) (coeffScalar q F R S δ) D i ≐
      coeffScale q F (binom D i * pw δ (monus D i)) (coeffPower q F R S Y (two*i)) :=
  (cell_with_scalar _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm)

theorem translated_row_congr (q F R S r s Y y δ D d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (low : Γ ⊢[PRAAx] evenAgreement q F R S r s Y y d) :
    Γ ⊢[PRAAx] row q F R S (coeffPower q F R S Y two) (coeffScalar q F R S δ) D d ≐
      row q F r s (coeffPower q F r s y two) (coeffScalar q F r s δ) D d := by
  unfold evenAgreement at low
  ipra_induct_upto d using [subst_row,subst_coeffPower,subst_coeffScalar]
  · exact (coeff_sum_zero _ _ _ _).eqTrans (coeff_sum_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq,hF,hR,hr] using [subst_row,subst_coeffPower,subst_coeffScalar,pw]
    refine (row_succ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_succ _ _ _ _ _ _ _ _).eqSymm)
    refine sum_congr _ _ ih ?_
    refine (translated_cell _ _ _ _ _ _ _ _ hq hF hR).eqTrans
      (Prf.eqTrans ?_ (translated_cell _ _ _ _ _ _ _ _ hq hF hr).eqSymm)
    exact scalar_right_congr _ _ _ (low.allOpen.wk2.impE hi)

#print axioms subst_translatedSquare
#print axioms subst_translatedLower
#print axioms cell_with_scalar
#print axioms translated_cell
#print axioms translated_row_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
