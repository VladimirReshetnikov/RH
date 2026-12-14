import IPRADerivations.Algebra.DividedPowers.TableAffineRows
import IPRADerivations.Algebra.DividedPowers.SepticCertificate
import IPRADerivations.Algebra.DividedPowers.SepticThetaValues
import IPRADerivations.Foundations.NumeralPrimes
import Mathlib.Tactic.IntervalCases

/-! # Explicit tables for the original degree-seven map

The horizontal numerator uses −K, the denominator and its square
root use K. For the velocity numerator, multiply each row of an
affine table by i. All three action tables run through degree twelve. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt subst_num)
open LeanProofs.IPRA.PTm (num)
open Coefficients RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

private def rowsA : ℕ → ℕ × ℤ
  | 1 => (0, -7)
  | 2 => (14, 0)
  | 3 => (0, -77)
  | 4 => (30, 0)
  | 5 => (0, -42)
  | 6 => (4, 0)
  | 7 => (0, -1)
  | _ => (0, 0)

private def rowsB : ℕ → ℕ × ℤ
  | 0 => (0, 1)
  | 1 => (4, 0)
  | 2 => (0, 42)
  | 3 => (30, 0)
  | 4 => (0, 77)
  | 5 => (14, 0)
  | 6 => (0, 7)
  | _ => (0, 0)

private def rowsC : ℕ → ℕ × ℤ
  | 0 | 12 => (1, 0)
  | 1 | 11 => (0, 28)
  | 2 | 10 => (47, 0)
  | 3 | 9 => (0, 316)
  | 4 | 8 => (201, 0)
  | 5 | 7 => (0, 668)
  | 6 => (267, 0)
  | _ => (0, 0)

private def rowsP : ℕ → ℕ × ℤ
  | 0 => (0, 1)
  | 1 => (2, 0)
  | 2 => (0, 7)
  | 3 => (1, 0)
  | _ => (0, 0)

def septicTableA (q F R S K : PTm n) :=
  affineTable q F R S (coeffScale q F (pred q) K) rowsA 12
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicTableA [subst_affineTable,subst_coeffScale]

def septicTableB (q F R S K : PTm n) := affineTable q F R S K rowsB 12
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicTableB [subst_affineTable]

def septicTableC (q F R S i K : PTm n) :=
  jetAct q F R S (num 13) i (affineTable q F R S K rowsC 12)
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicTableC [subst_jetAct,subst_affineTable,subst_num]

def septicTableP (q F R S K : PTm n) := affineTable q F R S K rowsP 3
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicTableP [subst_affineTable]

omit [ModularCoefficients] in
theorem septic_table_a_initial (q F R S K : PTm n) :
    Γ ⊢[PRAAx] entry (septicTableA q F R S K) zero ≐ coeffZero q F :=
  affine_zero_at_zero q F R S _ rowsA 12 rfl

omit [ModularCoefficients] in
theorem septic_table_b_initial (q F R S K : PTm n) :
    Γ ⊢[PRAAx] entry (septicTableB q F R S K) zero ≐ coeffUnit q F R S :=
  affine_unit_at_zero q F R S K rowsB 12 rfl

omit [ModularCoefficients] in
theorem septic_table_p_initial (q F R S K : PTm n) :
    Γ ⊢[PRAAx] entry (septicTableP q F R S K) zero ≐ coeffUnit q F R S :=
  affine_unit_at_zero q F R S K rowsP 3 rfl

theorem rowValue_act (N i A : PTm n) (j : ℕ) (hj : Γ ⊢[PRAAx] lt (num j) N) :
    rowValue c (jetAct c.q c.F c.R c.S N i A) j = constantTable c i * rowValue c A j :=
  (constant_table_congr c (jet_act_at _ _ _ _ _ _ _ _ hj)).trans (constant_table_mul c _ _)

theorem septic_table_a (K : PTm n) (j : ℕ) (hj : j ≤ 12) :
    rowValue c (septicTableA c.q c.F c.R c.S K) j = septicRowA (constantTable c K) j := by
  have neg : constantTable c (coeffScale c.q c.F (pred c.q) K) = -constantTable c K :=
    of_table_const_neg c K
  refine (affine_row_value c _ rowsA _ j hj).trans ?_
  rw [neg]
  interval_cases j <;> norm_num [rowsA,septicRowA]

theorem septic_table_b (K : PTm n) (j : ℕ) (hj : j ≤ 12) :
    rowValue c (septicTableB c.q c.F c.R c.S K) j = septicRowB (constantTable c K) j := by
  refine (affine_row_value c K rowsB _ j hj).trans ?_
  interval_cases j <;> norm_num [rowsB,septicRowB]

theorem septic_table_c (i K : PTm n) (j : ℕ) (hj : j ≤ 12) :
    rowValue c (septicTableC c.q c.F c.R c.S i K) j =
      septicRowC (constantTable c i) (constantTable c K) j := by
  unfold septicTableC
  rw [rowValue_act c _ _ _ _ (num_lt (a := j) (b := 13) (Nat.lt_succ_of_le hj)),
    affine_row_value c K rowsC _ j hj]
  interval_cases j <;> norm_num [rowsC,septicRowC]

theorem septic_table_p (K : PTm n) (j : ℕ) (hj : j ≤ 3) :
    rowValue c (septicTableP c.q c.F c.R c.S K) j = septicRowP (constantTable c K) j := by
  refine (affine_row_value c K rowsP _ j hj).trans ?_
  interval_cases j <;> norm_num [rowsP,septicRowP]

#print axioms subst_septicTableA
#print axioms subst_septicTableB
#print axioms subst_septicTableC
#print axioms subst_septicTableP
#print axioms septic_table_a_initial
#print axioms septic_table_b_initial
#print axioms septic_table_p_initial
#print axioms rowValue_act
#print axioms septic_table_a
#print axioms septic_table_b
#print axioms septic_table_c
#print axioms septic_table_p

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
