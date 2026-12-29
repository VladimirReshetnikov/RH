import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteTriangle
import IPRADerivations.Core.LogicTactics

/-! # Summing pointwise errors of rational observations

The two rows and their error bounds may use different parameters
and denominators. The sum of the bounds controls the absolute
difference of the two sums, including for an empty row. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open RationalAbsoluteProduct (abs_add abs_sub_le)
open RationalAlgebra (add_congr add_shuffle negative_add)
open RationalArgmin (rationalLE subst_rationalLE eq_le transitive)
open RationalArithmetic (add)
open RationalDivision (subtract subst_subtract rationalEq_add_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalGaussianRealPart (rational_sum_zero)
open RationalOrderLaws (rationalLE_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G E : PTm 2} {N x y z i : PTm n}

def errorRow (F G E : PTm 2) (N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rationalLE
    (scalarAbs (subtract (inst2 F (var 0) (Syn.shift x)) (inst2 G (var 0) (Syn.shift y))))
    (inst2 E (var 0) (Syn.shift z)))

ipra_subst errorRow [Syn.subst_shift,Syn.shift_subst,subst_rationalLE,subst_scalarAbs,
  subst_subtract,subst_inst2]

theorem errorRow.atIndex (h : Γ ⊢[PRAAx] errorRow F G E N x y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (inst2 F i x) (inst2 G i y))) (inst2 E i z) := by
  ipra_elim h at i with [hi] using [errorRow,subst_rationalLE,subst_scalarAbs,subst_subtract,subst_inst2]

theorem add_error_bounds {a b c d r s : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract a b)) r)
    (g : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract c d)) s) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (add a c) (add b d))) (add r s) := by
  have e : Γ ⊢[PRAAx] subtract (add a c) (add b d) ≐ add (subtract a b) (subtract c d) :=
    (add_congr (.eqRefl (add a c)) (negative_add b d)).eqTrans (add_shuffle _ _ _ _)
  ipra_rw [e] using [subst_rationalLE,subst_scalarAbs]
  exact transitive (abs_add _ _) (rationalLE_add_nonneg h g)

theorem errorRow.bound (h : Γ ⊢[PRAAx] errorRow F G E N x y z) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract (sum F N x) (sum G N y))) (sum E N z) := by
  ipra_induct_upto N (le_QF _ _) using [subst_rationalLE,subst_scalarAbs,subst_subtract,subst_sum]
  · ipra_rw [rational_sum_zero F x,rational_sum_zero G y,rational_sum_zero E z]
      using [subst_rationalLE,subst_scalarAbs,subst_subtract]
    have e := eq_le (rationalEq_add_zero_right (Γ := Γ) (scalarZero : PTm n)).eqSymm
    exact abs_sub_le e e
  ipra_step [ih,hi] with [h] using
    [subst_errorRow,subst_rationalLE,subst_scalarAbs,subst_subtract,subst_sum]
  ipra_scope j _ _ shifting [x,y,z]
  ipra_rw [sum_succ F j x',sum_succ G j y',sum_succ E j z']
    using [subst_rationalLE,subst_scalarAbs,subst_subtract]
  exact add_error_bounds ih (errorRow.atIndex h hi)

#print axioms errorRow.atIndex
#print axioms add_error_bounds
#print axioms errorRow.bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
