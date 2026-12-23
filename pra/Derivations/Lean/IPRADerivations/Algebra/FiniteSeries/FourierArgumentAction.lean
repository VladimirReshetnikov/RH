import IPRADerivations.Algebra.FiniteSeries.MatrixArgumentAction
import IPRADerivations.Algebra.FiniteSeries.RationalFourierCopies
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # Cancel the common denominator of a repeated Fourier matrix

A congruence on the scalar multiplier controls all rows, even for
a rectangular prefix or zero copies. No order hypothesis on Z is
needed to change the argument of a jet. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero select_one)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem act_fourier_copy (q F R S Q H Z K w a b c i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (res : Γ ⊢[PRAAx] rem (c*a) q ≐ rem b q)
    (hi : Γ ⊢[PRAAx] lt i (w*H)) (hj : Γ ⊢[PRAAx] lt j (Q*w)) :
    let A := fourierTable q F R S Q H Z K a
    let B := fourierTable q F R S Q H Z K b
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScalar q F R S c)
      (entry (entry (copyMatrix q F Q H w A) i) j) ≐ entry (entry (copyMatrix q F Q H w B) i) j := by
  intro A B
  have hh := (rectangle_bounds H w i (lt_congr (.eqRefl _) (mul_comm _ _) hi)).andE₁
  have hu := (rectangle_bounds Q w j hj).andE₁
  have scalar := (coeff_scalar_mul q F R S c a hq hF hR).eqTrans
    (coeff_scalar_congr q F R S _ _ (le_trans Common.one_le_two hq) res)
  have cell : Γ ⊢[PRAAx] coeffMul q F R S (coeffScalar q F R S c)
      (entry (entry A (quo i w)) (quo j w)) ≐ entry (entry B (quo i w)) (quo j w) := by
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) (character_entry _ _ _ _ _ _ _ _ _ _ hh hu)).eqTrans ?_
    refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
    exact (mul_pair_congr _ _ _ _ scalar (.eqRefl _)).eqTrans
      (character_entry _ _ _ _ _ _ _ _ _ _ hh hu).eqSymm
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (copy_matrix_entry q F Q H w A i j hi hj)).eqTrans ?_
  refine Prf.eqTrans ?_ (copy_matrix_entry q F Q H w B i j hi hj).eqSymm
  ipra_cases (eq_or_ne (rem j w) (rem i w)) as [same,other] with [cell]
  · have hit := eqb_of_eq same
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (select_one _ _ _ hit)).eqTrans
      (cell.eqTrans (select_one _ _ _ hit).eqSymm)
  · have miss := eqb_of_ne other
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (select_zero _ _ _ miss)).eqTrans
      ((empty_product _ _ _ _ _).eqTrans (select_zero _ _ _ miss).eqSymm)

theorem fourier_product_argument (q F R S d L Q H Z K w a b c T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fit : Γ ⊢[PRAAx] le L (Q*w)) (res : Γ ⊢[PRAAx] rem (c*a) q ≐ rem b q) :
    let M := fun s => copyMatrix q F Q H w (fourierTable q F R S Q H Z K s)
    let P := matrixProduct q F R S d L (w*H)
    Γ ⊢[PRAAx] P (M a) (jetRescale q F R S (succ d) (coeffScalar q F R S c) T) ≐ P (M b) T := by
  dsimp only
  refine matrix_product_rescale_of_rows _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [hi] with [hq,hF,hR,fit,res] using
    [subst_copyMatrix,subst_fourierTable,subst_coeffScalar,pw,rem]
  refine linear_form_action _ _ _ _ _ _ _ _ _ _ hq hF hR ?_
  ipra_enter [hj] with [hq,hF,hR,fit,res,hi] using
    [subst_copyMatrix,subst_fourierTable,subst_entry,subst_coeffScalar,pw,rem]
  exact act_fourier_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR res hi (lt_of_lt_of_le hj fit)

#print axioms act_fourier_copy
#print axioms fourier_product_argument

end LeanProofs.IPRA.Algebra.FiniteSeries
