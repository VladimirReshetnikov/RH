import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.DividedPowers.CurveNormalization
import IPRADerivations.Algebra.DividedPowers.SepticSquareResidue

/-! # The inert raw derivative criterion at 3

The packed unit acts by scaling by one. This fixes the computed
ordinate, so the constant-table identity returns an equality of codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open Coefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

def primeSquareOrdinate (p k D R S a : PTm n) :=
  let q := pw p k
  inst2 readY (p*p) (curveHistory q D R S a (coeffZero q D) (p*p))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
ipra_subst primeSquareOrdinate [subst_inst2,subst_curveHistory,subst_coeffZero,pw]

theorem septic_square_residue_three (k D R S a : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) D))
    (ha : let c : TableContext Γ := ⟨pw (num 3) k, D, R, S, one,
      le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk), hD, hR⟩
      constantTable c a ^ 4 = 63) :
    Γ ⊢[PRAAx] primeSquareResidue (num 3) k D (primeSquareOrdinate (num 3) k D R S a)
      (coeffScalar (pw (num 3) k) D R S two) := by
  let q := pw (num 3) k
  let A := primeSquareOrdinate (num 3) k D R S a
  let z := coeffZero q D
  let m := (num 3 : PTm n) * num 3
  have hq : Γ ⊢[PRAAx] le two q := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let c : TableContext Γ := ⟨q, D, R, S, one, hq, hD, hR⟩
  have fixed : Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) A ≐ A :=
    (MonicCoefficients.monic_unit_action q D R S A hq hD hR).eqTrans
      (curve_y_normal hq hD hR (curve_history_equations q D R S a z m) (le_refl _))
  refine prime_square_residue_numeral 3 2 2159 k D R S A hq hD hR fixed ?_
  have value : constantTable c A = 174825 := septic_ninth_value c a z ha
  change constantTable c A + ((3 : ℕ) : Carrier c)^3 * (2 : ℕ) =
    ((3 : ℕ) : Carrier c)^(3+1) * (2159 : ℕ)
  rw [value]
  norm_num

#print axioms subst_primeSquareOrdinate
#print axioms septic_square_residue_three

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
