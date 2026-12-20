import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Rectangular matrix expressions with transpose and subtraction

Use the same quotient as `ipra_mat_mul`. Moving transposes to the leaves and
distributing products over differences exposes the factors in a retraction
or a bilinear form. Neither the row count nor the column count needs to be
a numeral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixQuotient

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right transpose_identityMat transpose_zeroMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalMatrixTraceAndProjectors
  (matSub matSub_congr_matEq matSub_self matSub_zero_right matMul_sub_left matMul_sub_right transpose_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M K N : PTm n}

local infixl:70 " ◆ " => mul

def transposed : Rect Γ M N → Rect Γ N M :=
  Quotient.map (fun A => transpose A M N) fun _ _ h => transpose_congr_matEq h

def diff : Rect Γ M N → Rect Γ M N → Rect Γ M N :=
  Quotient.map₂ (fun A B => matSub A B M N) fun _ _ h _ _ k => matSub_congr_matEq h k

theorem view_transpose (A M N : PTm n) :
    view Γ N M (transpose A M N) = transposed (view Γ M N A) := rfl

theorem view_sub (A B M N : PTm n) :
    view Γ M N (matSub A B M N) = diff (view Γ M N A) (view Γ M N B) := rfl

theorem transposed_twice (x : Rect Γ M N) : transposed (transposed x) = x := by
  induction x using ind
  exact sound (transpose_transpose _ _ _)

theorem transposed_mul (x : Rect Γ M K) (y : Rect Γ K N) :
    transposed (x ◆ y) = transposed y ◆ transposed x := by
  induction x using ind
  induction y using ind
  exact sound (transpose_matMul _ _ _ _ _)

theorem transposed_diff (x y : Rect Γ M N) :
    transposed (diff x y) = diff (transposed x) (transposed y) := by
  induction x using ind
  induction y using ind
  exact sound (transpose_matSub _ _ _ _)

theorem transposed_unit (M : PTm n) : transposed (unit Γ M) = unit Γ M :=
  sound (transpose_identityMat M)

theorem transposed_zero (M N : PTm n) :
    transposed (view Γ M N (zeroMat M N)) = view Γ N M (zeroMat N M) :=
  sound (transpose_zeroMat M N)

theorem mul_diff (x : Rect Γ M K) (y z : Rect Γ K N) :
    x ◆ diff y z = diff (x ◆ y) (x ◆ z) := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact sound (matMul_sub_right _ _ _ _ _ _)

theorem diff_mul (x y : Rect Γ M K) (z : Rect Γ K N) :
    diff x y ◆ z = diff (x ◆ z) (y ◆ z) := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact sound (matMul_sub_left _ _ _ _ _ _)

theorem rect_zero_mul (x : Rect Γ K N) :
    view Γ M K (zeroMat M K) ◆ x = view Γ M N (zeroMat M N) := by
  induction x using ind
  exact sound (matMul_zero_left _ _ _ _)

theorem rect_mul_zero (x : Rect Γ M K) :
    x ◆ view Γ K N (zeroMat K N) = view Γ M N (zeroMat M N) := by
  induction x using ind
  exact sound (matMul_zero_right _ _ _ _)

theorem diff_zero (x : Rect Γ M N) : diff x (view Γ M N (zeroMat M N)) = x := by
  induction x using ind
  exact sound (matSub_zero_right _ _ _)

theorem diff_self (x : Rect Γ M N) : diff x x = view Γ M N (zeroMat M N) := by
  induction x using ind
  exact sound (matSub_self _ _ _)

open Lean Elab Tactic

/-- Like `ipra_mat_mul`, also pushing transposes through products and differences,
distributing multiplication over subtraction, and eliminating zero terms.
Use `transpose_congr_matEq h` to supply the transposed form of a hypothesis.
For products alone, `ipra_mat_mul` avoids expanding differences. -/
syntax "ipra_mat_expr" (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_mat_expr $[[$hs,*]]?) => do
    let afterRules : Array Term := #[← `(rect_zero_mul), ← `(rect_mul_zero), ← `(diff_zero), ← `(diff_self)]
    let laws : Array Term := #[← `(view_mul), ← `(view_unit), ← `(view_transpose), ← `(view_sub),
      ← `(transposed_mul), ← `(transposed_diff), ← `(transposed_unit), ← `(transposed_zero),
      ← `(transposed_twice), ← `(diff_mul), ← `(mul_diff), ← `(assoc), ← `(unit_mul)]
    MatrixProductTactic.prove (← `(post)) (← `(tactic| apply derive_of_post))
      (laws ++ afterRules) (hs.map (·.getElems) |>.getD #[]) afterRules

end LeanProofs.IPRA.Analysis.RationalMatrixQuotient
