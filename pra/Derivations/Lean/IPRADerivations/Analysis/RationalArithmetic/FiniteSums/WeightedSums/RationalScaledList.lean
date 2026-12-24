import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.Descent

/-! # Scaling list entries without changing their parameter

The scalar and the list read the same parameter. This lets the scaled
list participate directly in a sum alongside other lists at that point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

def scaleRows (G : PTm 2) (t : PTm 1) : PTm 2 := multiply (inst1 t (var 1)) G

theorem scaleRows_read {n : ℕ} (G : PTm 2) (t : PTm 1) (i x : PTm n) :
    term (scaleRows G t) i x = multiply (inst1 t x) (term G i x) := by
  simp only [term, inst2, scaleRows, subst_multiply, subst_inst1, Syn.subst_var, Matrix.cons_val_one,
    Matrix.cons_val_zero]

theorem scaleRows_at (G : PTm 2) (t i : PTm 1) :
    inst2 (scaleRows G t) i (var 0) = multiply t (inst2 G i (var 0)) := by
  simpa only [term, inst1_var] using scaleRows_read G t i (var 0)

theorem sum_scaleRows_at {n : ℕ} {Γ : List (Fm PTm n)} (G : PTm 2) (t : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (scaleRows G t) N x ≐ multiply (inst1 t x) (sum G N x) := by
  refine (sum_ext _ (scaledBody G) N x (pairT (inst1 t x) x) ?_).eqTrans
    (sum_homogeneous G N (inst1 t x) x)
  unfold termwiseEq
  ipra_enter [_hi] using [subst_rationalEq, subst_term, subst_pairT, subst_inst1]
  rw [scaleRows_read]
  exact rationalEq_of_eq (scaled_term G _ _ _).eqSymm

theorem sum_scaleRows {Γ : List (Fm PTm 1)} (G : PTm 2) (t N : PTm 1) :
    Γ ⊢[PRAAx] sum (scaleRows G t) N (var 0) ≐ multiply t (sum G N (var 0)) := by
  simpa only [inst1_var] using sum_scaleRows_at (Γ := Γ) G t N (var 0)

#print axioms scaleRows_read
#print axioms scaleRows_at
#print axioms sum_scaleRows_at
#print axioms sum_scaleRows

end LeanProofs.IPRA.Analysis.RationalFiniteSum
