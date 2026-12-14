import IPRADerivations.Algebra.DividedPowers.FifthRoot

/-! # A unit difference for a fifth root

The inverse of 1 − w is (4 + 3w + 2w² + w³)/5. Use the
cyclotomic identity before returning from the constant table
to the coefficient code. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def fifthGap (q F R S W : PTm n) :=
  coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) W)
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthGap [subst_coeffAdd,subst_coeffUnit,subst_coeffScale]

def fifthGapInverse (q F R S W j : PTm n) :=
  let B := coeffAdd q F (coeffScale q F (num 4) (coeffUnit q F R S)) (coeffScale q F (num 3) W)
  let C := coeffAdd q F (coeffScale q F (num 2) (coeffPower q F R S W (num 2)))
    (coeffPower q F R S W (num 3))
  coeffScale q F j (coeffAdd q F B C)
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthGapInverse [subst_coeffScale,subst_coeffAdd,subst_coeffUnit,subst_coeffPower]

theorem fifth_separation (W j : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (fixed : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) W ≐ W)
    (inv : Γ ⊢[PRAAx] rem (j * num 5) c.q ≐ one)
    (h : let w := constantTable c W
      1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0) :
    let A := fifthGap c.q c.F c.R c.S W
    let B := fifthGapInverse c.q c.F c.R c.S W j
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S A B ≐ coeffUnit c.q c.F c.R c.S := by
  intro A B
  let U := coeffUnit c.q c.F c.R c.S
  have square := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  have hA : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S U A ≐ A :=
    (mul_add_vec _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans
      (sum_congr _ _ square ((coeff_scalar_right _ _ _ _ _ _ _ (table_modulus_pos c)
        c.hF).eqTrans (scalar_right_congr _ _ _ fixed)))
  refine of_table_const_exact c hn ((coeff_mul_assoc _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ hA (.eqRefl _))) square ?_
  change constantTable c (coeffMul c.q c.F c.R c.S A B) = constantTable c U
  have hx := table_scalar_inverse c _ _ inv
  rw [table_scalar_num] at hx
  norm_num at hx
  unfold A B U fifthGap fifthGapInverse
  rw [constant_table_mul,constant_table_add,constant_negative_scale,constant_table_one,
    constant_table_scale,constant_table_add,constant_table_add,constant_table_add,
    constant_table_scale_num,constant_table_scale_num,constant_table_scale_num,
    constant_table_power_num,constant_table_power_num,constant_table_one]
  norm_num
  dsimp only at h
  linear_combination hx - tableScalar c j * h

#print axioms fifth_separation

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
