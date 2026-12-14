import IPRADerivations.Algebra.DividedPowers.CurveNinth
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareResidue
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # The prime-square residue at 3 for a⁴ = 63

The raw ordinate has ninth derivative 174825. With the positive
scalar b = 2 the required signed sum is 174825 + 27 · 2 = 81 · 2159.
The quotient 2159 gives the divisibility witness at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_square_residue_numeral (p b v : ℕ) (k F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw (num p) k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p) k) F))
    (fixed : let q := pw (num p) k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ A)
    (eq : let c : TableContext Γ := ⟨pw (num p) k, F, R, S, one, hq, hF, hR⟩
      constantTable c A + (p : Carrier c)^p * b = (p : Carrier c)^(p+1) * v) :
    Γ ⊢[PRAAx] primeSquareResidue (num p) k F A (coeffScalar (pw (num p) k) F R S (num b)) := by
  let q := pw (num p) k
  let c : TableContext Γ := ⟨q, F, R, S, one, hq, hF, hR⟩
  let unit := coeffMul q F R S (coeffUnit q F R S)
  have pos := le_trans Common.one_le_two hq
  have fixScale (t w : PTm n) :
      Γ ⊢[PRAAx] unit (coeffScale q F t (coeffScalar q F R S w)) ≐
        coeffScale q F t (coeffScalar q F R S w) :=
    (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
      (scalar_right_congr _ _ _ (scalar_unit_fixed _ _ _ _ _ hq hF hR))
  refine coeff_divisible_of_scale _ _ _ _ (coeffScalar q F R S (num v)) ?_
  refine of_table_const_exact c (le_refl _)
    ((mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ fixed (fixScale _ _))) (fixScale _ _) ?_
  have scale (e a : ℕ) :
      constantTable c (coeffScale q F (pw (num p) (num e)) (coeffScalar q F R S (num a))) =
        (p : Carrier c)^e * a := by
    have r : Γ ⊢[PRAAx] coeffScale q F (pw (num p) (num e)) (coeffScalar q F R S (num a)) ≐
        coeffScale q F (num (p^e)) (coeffScalar q F R S (num a)) := by
      ipra_rw [pw_numeral p e] using [subst_coeffScale]
    rw [constant_table_congr c r]
    change constantTable c (coeffScale c.q c.F (num (p^e)) (coeffScale c.q c.F (num a)
      (coeffUnit c.q c.F c.R c.S))) = _
    rw [constant_table_scale_num,constant_table_scale_num,constant_table_one,_root_.mul_one,Nat.cast_pow]
  change constantTable c (coeffAdd c.q c.F A
    (coeffScale q F (pw (num p) (num p)) (coeffScalar q F R S (num b)))) =
      constantTable c (coeffScale q F (pw (num p) (num (p+1))) (coeffScalar q F R S (num v)))
  rw [constant_table_add,scale,scale]
  exact eq

theorem septic_ninth_value (c : TableContext Γ) (a b : PTm n)
    (ha : constantTable c a ^ 4 = 63) :
    let m := (num 3 : PTm n) * num 3
    let H := curveHistory c.q c.F c.R c.S a b m
    constantTable c (inst2 readY m H) = 174825 := by
  let m := (num 3 : PTm n) * num 3
  let H := curveHistory c.q c.F c.R c.S a b m
  have h : Γ ⊢[PRAAx] m ≐ num 9 := num_mul 3 3
  have live : Γ ⊢[PRAAx] le (num 9) m := le_congr h (.eqRefl _) (le_refl _)
  refine (constant_table_congr c (congrInst2 readY h (.eqRefl H))).trans ?_
  refine (curve_ninth_rows c a b m live).2.trans ?_
  rw [show constantTable c a ^ 8 = (constantTable c a ^ 4)^2 by ring,ha]
  norm_num

#print axioms prime_square_residue_numeral
#print axioms septic_ninth_value

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
