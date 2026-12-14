import IPRADerivations.Algebra.DividedPowers.TableAffineRows
import IPRADerivations.Algebra.DividedPowers.DescendedSepticCertificate
import IPRADerivations.Algebra.DividedPowers.DescendedSepticThetaValues
import Mathlib.Tactic.IntervalCases

/-! # Coefficient programs for the descended degree-seven action

All entries are affine in the single input W. The three rational
map tables include padding through degree twelve. The denominator
square root P requires only four entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

open RationalMap

private def rowsA : ℕ → ℕ × ℤ
  | 1 => (0, -7)
  | 2 => (0, -14)
  | 3 => (14, -21)
  | 4 => (18, -16)
  | 5 => (11, 5)
  | 6 => (2, 6)
  | 7 => (0, 1)
  | _ => (0, 0)

def descendedTableA (q F R S W : PTm n) : PTm n :=
  affineTable q F R S W rowsA 12
omit [Coefficients] [ModularCoefficients] in
ipra_subst descendedTableA [subst_affineTable]

private def rowsB : ℕ → ℕ × ℤ
  | 0 => (0, 1)
  | 1 => (2, 6)
  | 2 => (11, 5)
  | 3 => (18, -16)
  | 4 => (14, -21)
  | 5 => (0, -14)
  | 6 => (0, -7)
  | _ => (0, 0)

def descendedTableB (q F R S W : PTm n) : PTm n :=
  affineTable q F R S W rowsB 12
omit [Coefficients] [ModularCoefficients] in
ipra_subst descendedTableB [subst_affineTable]

private def rowsC : ℕ → ℕ × ℤ
  | 0 | 12 => (2, -1)
  | 1 | 11 => (8, -4)
  | 2 | 10 => (19, 36)
  | 3 | 9 => (120, 172)
  | 4 | 8 => (312, 309)
  | 5 | 7 => (412, 304)
  | 6 => (369, 302)
  | _ => (0, 0)

def descendedTableC (q F R S W : PTm n) : PTm n :=
  affineTable q F R S W rowsC 12
omit [Coefficients] [ModularCoefficients] in
ipra_subst descendedTableC [subst_affineTable]

private def rowsP : ℕ → ℕ × ℤ
  | 0 => (0, 1)
  | 1 => (1, 3)
  | 2 => (2, -1)
  | 3 => (2, -1)
  | _ => (0, 0)

def descendedTableP (q F R S W : PTm n) : PTm n :=
  affineTable q F R S W rowsP 3
omit [Coefficients] [ModularCoefficients] in
ipra_subst descendedTableP [subst_affineTable]

omit [ModularCoefficients] in
theorem descended_table_a_initial (q F R S W : PTm n) :
    Γ ⊢[PRAAx] entry (descendedTableA q F R S W) zero ≐ coeffZero q F :=
  affine_zero_at_zero q F R S W rowsA 12 rfl

omit [ModularCoefficients] in
theorem descended_table_b_initial (q F R S W : PTm n) :
    Γ ⊢[PRAAx] entry (descendedTableB q F R S W) zero ≐ coeffUnit q F R S :=
  affine_unit_at_zero q F R S W rowsB 12 rfl

omit [ModularCoefficients] in
theorem descended_table_p_initial (q F R S W : PTm n) :
    Γ ⊢[PRAAx] entry (descendedTableP q F R S W) zero ≐ coeffUnit q F R S :=
  affine_unit_at_zero q F R S W rowsP 3 rfl

theorem descended_table_a (W : PTm n) (j : ℕ) (hj : j ≤ 12) :
    rowValue c (descendedTableA c.q c.F c.R c.S W) j = descendedRowA (constantTable c W) j := by
  refine (affine_row_value c W rowsA _ j hj).trans ?_
  interval_cases j <;> norm_num [rowsA, descendedRowA] <;> ring

theorem descended_table_b (W : PTm n) (j : ℕ) (hj : j ≤ 12) :
    rowValue c (descendedTableB c.q c.F c.R c.S W) j = descendedRowB (constantTable c W) j := by
  refine (affine_row_value c W rowsB _ j hj).trans ?_
  interval_cases j <;> norm_num [rowsB, descendedRowB] <;> ring

theorem descended_table_c (W : PTm n) (j : ℕ) (hj : j ≤ 12) :
    rowValue c (descendedTableC c.q c.F c.R c.S W) j = descendedRowC (constantTable c W) j := by
  refine (affine_row_value c W rowsC _ j hj).trans ?_
  interval_cases j <;> norm_num [rowsC, descendedRowC] <;> ring

theorem descended_table_p (W : PTm n) (j : ℕ) (hj : j ≤ 3) :
    rowValue c (descendedTableP c.q c.F c.R c.S W) j = descendedRowP (constantTable c W) j := by
  refine (affine_row_value c W rowsP _ j hj).trans ?_
  interval_cases j <;> norm_num [rowsP, descendedRowP] <;> ring

#print axioms subst_descendedTableA
#print axioms subst_descendedTableB
#print axioms subst_descendedTableC
#print axioms subst_descendedTableP
#print axioms descended_table_a_initial
#print axioms descended_table_b_initial
#print axioms descended_table_p_initial
#print axioms descended_table_a
#print axioms descended_table_b
#print axioms descended_table_c
#print axioms descended_table_p

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
