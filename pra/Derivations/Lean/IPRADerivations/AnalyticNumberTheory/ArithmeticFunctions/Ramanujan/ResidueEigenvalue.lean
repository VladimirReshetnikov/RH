import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitivePower
import IPRADerivations.Algebra.FiniteSeries.PowerCombination

/-! # The Ramanujan matrix at finite precision

Represent a signed integer a−b modulo q by a+(q−1)b. The power row
at a primitive Dth root acts on each column with eigenvalue D. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open ShiftedDivisors (modSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q F R S W D j : PTm n}

/-- The parameters store column, precision modulus and period in that order. -/
def negativeColumn : PTm 2 :=
  let j := fstT (var 1)
  let q := fstT (sndT (var 1))
  let D := sndT (sndT (var 1))
  pred q * inst2 (shiftedPart false) (var 0) (pairT D j)

def residueColumn : PTm 2 :=
  let j := fstT (var 1)
  let D := sndT (sndT (var 1))
  inst2 (shiftedPart true) (var 0) (pairT D j) + inst2 negativeColumn (var 0) (var 1)

theorem negative_column_at (q D j i : PTm n) :
    Γ ⊢[PRAAx] inst2 negativeColumn i (pairT j (pairT q D)) ≐
      pred q * inst2 (shiftedPart false) i (pairT D j) := by
  ipra_rw [shifted_part_at]
  ipra_eval! [negativeColumn,subst_inst2,subst_pairT]

theorem residue_column_at (q D j i : PTm n) :
    Γ ⊢[PRAAx] inst2 residueColumn i (pairT j (pairT q D)) ≐
      inst2 (shiftedPart true) i (pairT D j) + inst2 negativeColumn i (pairT j (pairT q D)) := by
  ipra_rw [negative_column_at,shifted_part_at true,shifted_part_at false]
  ipra_eval! [residueColumn,subst_inst2,subst_pairT]

theorem residue_column_read (q D j i : PTm n) :
    Γ ⊢[PRAAx] inst2 residueColumn i (pairT j (pairT q D)) ≐
      part true D (modSub D j i) + pred q * part false D (modSub D j i) :=
  (residue_column_at q D j i).eqTrans (congrAdd (shifted_part_at _ _ _ _)
    ((negative_column_at q D j i).eqTrans (congrMul (.eqRefl _) (shifted_part_at _ _ _ _))))

variable [Coefficients] [ModularCoefficients]

theorem residue_eigenvalue (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D)
    (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D) :
    Γ ⊢[PRAAx] scalarPowerSum residueColumn q F R S W D (pairT j (pairT q D)) ≐
      coeffScale q F D (coeffPower q F R S W j) := by
  have pos := le_trans Common.one_le_two hq
  have parts := primitive_power_ramanujan hq hF hR hD hj sep
  have e : Γ ⊢[PRAAx] scalarPowerSum negativeColumn q F R S W D (pairT j (pairT q D)) ≐
      coeffZero q F := by
    refine (scalar_power_scale (a := pred q) (f := shiftedPart false) (x := pairT D j)
      F R S W pos ?_).eqSymm.eqTrans ?_
    · ipra_enter [_hi] using [subst_pairT]
      exact (negative_column_at _ _ _ _).eqSymm
    exact (scalar_right_congr _ _ _ parts.andE₂).eqTrans (scalar_zero_vec _ _ _)
  refine (scalar_power_add (f := shiftedPart true) (x := pairT D j)
    (g := negativeColumn) (y := pairT j (pairT q D)) F R S W pos ?_).eqTrans ?_
  · ipra_enter [_hi] using [subst_pairT]
    exact residue_column_at _ _ _ _
  exact (sum_congr _ _ parts.andE₁ e).eqTrans
    ((add_comm_vec _ _ _ _).eqTrans (empty_add_scale _ _ _ pos))

#print axioms negative_column_at
#print axioms residue_column_at
#print axioms residue_column_read
#print axioms residue_eigenvalue

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
