import Mathlib.Tactic.Abel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Signed sums of rectangular matrix products

For each fixed shape the quotient by derivable `matEq` is an additive
commutative group. Expand products and push transposes inward before
letting `abel1` collect terms. The order of matrix factors is preserved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open RationalBlockTriangular (matAdd matNeg subst_matAdd subst_matNeg)

variable {n : ℕ}

/-- Matrix difference `A - B := A + (-B)` of two `M × N` rational matrices. -/
def matSub (A B M N : PTm n) : PTm n := matAdd A (matNeg B M N) M N

ipra_subst matSub [subst_matAdd, subst_matNeg]

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra (integralRect wellFormedRect)
open RationalBlockTriangular (integralRect_matAdd integralRect_matNeg wellFormedRect_matAdd)

variable {Γ : List (Fm PTm n)}

theorem integralRect_matSub {p A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matSub A B M N) M N :=
  integralRect_matAdd p A (matNeg B M N) M N hp hA (integralRect_matNeg p B M N hp hB)

theorem wellFormedRect_matSub (A B M N : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (matSub A B M N) M N :=
  wellFormedRect_matAdd A (matNeg B M N) M N

#print axioms integralRect_matSub
#print axioms wellFormedRect_matSub

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

namespace LeanProofs.IPRA.Analysis.RationalMatrixQuotient

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (zeroMat matAdd matNeg matAdd_congr_matEq matNeg_congr_matEq
  matAdd_assoc matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm
  matMul_zero_left matMul_zero_right transpose_zeroMat)
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul transpose_transpose transpose_identityMat
  transpose_diagMat)
open RationalMatrixDistributivity (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right
  transpose_matAdd transpose_matNeg)
open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scaleMat scalarMat constVec scaleMat_eq_mul_left scaleMat_eq_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M K N : PTm n}

local infixl:70 " ◆ " => mul

instance : Zero (Rect Γ M N) := ⟨view Γ M N (zeroMat M N)⟩
instance : Add (Rect Γ M N) :=
  ⟨Quotient.map₂ (fun A B => matAdd A B M N) fun _ _ h _ _ k => matAdd_congr_matEq h k⟩
instance : Neg (Rect Γ M N) :=
  ⟨Quotient.map (fun A => matNeg A M N) fun _ _ h => matNeg_congr_matEq h⟩

instance instAddCommGroup : AddCommGroup (Rect Γ M N) where
  add_assoc x y z := by
    induction x using ind
    induction y using ind
    induction z using ind
    exact sound (matAdd_assoc _ _ _ _ _)
  zero_add x := by
    induction x using ind
    exact sound (matAdd_zero_left _ _ _)
  add_zero x := by
    induction x using ind
    exact sound (matAdd_zero_right _ _ _)
  add_comm x y := by
    induction x using ind
    induction y using ind
    exact sound (matAdd_comm _ _ _ _)
  neg_add_cancel x := by
    induction x using ind with | h A =>
    exact sound (RationalMatrixAlgebra.matEq_trans (matAdd_comm (matNeg A M N) A M N)
      (matAdd_neg_cancel A M N))
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem view_zero (M N : PTm n) : view Γ M N (zeroMat M N) = 0 := rfl

theorem view_add (A B M N : PTm n) :
    view Γ M N (matAdd A B M N) = view Γ M N A + view Γ M N B := rfl

theorem view_neg (A M N : PTm n) :
    view Γ M N (matNeg A M N) = -view Γ M N A := rfl

def transposed : Rect Γ M N → Rect Γ N M :=
  Quotient.map (fun A => transpose A M N) fun _ _ h => transpose_congr_matEq h

def diff (x y : Rect Γ M N) := x - y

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

theorem transposed_add (x y : Rect Γ M N) :
    transposed (x + y) = transposed x + transposed y := by
  induction x using ind
  induction y using ind
  exact sound (transpose_matAdd _ _ _ _)

theorem transposed_neg (x : Rect Γ M N) : transposed (-x) = -transposed x := by
  induction x using ind
  exact sound (transpose_matNeg _ _ _)

theorem transposed_diff (x y : Rect Γ M N) :
    transposed (diff x y) = diff (transposed x) (transposed y) := by
  simp only [diff, sub_eq_add_neg, transposed_add, transposed_neg]

theorem transposed_unit (M : PTm n) : transposed (unit Γ M) = unit Γ M :=
  sound (transpose_identityMat M)

theorem transposed_zero (M N : PTm n) :
    transposed (view Γ M N (zeroMat M N)) = view Γ N M (zeroMat N M) :=
  sound (transpose_zeroMat M N)

theorem mul_sum (x : Rect Γ M K) (y z : Rect Γ K N) :
    x ◆ (y + z) = x ◆ y + x ◆ z := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact sound (matMul_add_right _ _ _ _ _ _)

theorem sum_mul (x y : Rect Γ M K) (z : Rect Γ K N) :
    (x + y) ◆ z = x ◆ z + y ◆ z := by
  induction x using ind
  induction y using ind
  induction z using ind
  exact sound (matMul_add_left _ _ _ _ _ _)

theorem mul_opposite (x : Rect Γ M K) (y : Rect Γ K N) : x ◆ (-y) = -(x ◆ y) := by
  induction x using ind
  induction y using ind
  exact sound (matMul_neg_right _ _ _ _ _)

theorem opposite_mul (x : Rect Γ M K) (y : Rect Γ K N) : (-x) ◆ y = -(x ◆ y) := by
  induction x using ind
  induction y using ind
  exact sound (matMul_neg_left _ _ _ _ _)

theorem mul_diff (x : Rect Γ M K) (y z : Rect Γ K N) :
    x ◆ diff y z = diff (x ◆ y) (x ◆ z) := by
  simp only [diff, sub_eq_add_neg, mul_sum, mul_opposite]

theorem diff_mul (x y : Rect Γ M K) (z : Rect Γ K N) :
    diff x y ◆ z = diff (x ◆ z) (y ◆ z) := by
  simp only [diff, sub_eq_add_neg, sum_mul, opposite_mul]

theorem rect_zero_mul (x : Rect Γ K N) :
    view Γ M K (zeroMat M K) ◆ x = view Γ M N (zeroMat M N) := by
  induction x using ind
  exact sound (matMul_zero_left _ _ _ _)

theorem rect_mul_zero (x : Rect Γ M K) :
    x ◆ view Γ K N (zeroMat K N) = view Γ M N (zeroMat M N) := by
  induction x using ind
  exact sound (matMul_zero_right _ _ _ _)

theorem diff_zero (x : Rect Γ M N) : diff x (view Γ M N (zeroMat M N)) = x :=
  sub_zero x

theorem diff_self (x : Rect Γ M N) : diff x x = view Γ M N (zeroMat M N) :=
  sub_self x

/-- Scalar multiplication acts by a diagonal matrix on either side. This
lets us reuse the product laws, including for rectangular matrices. -/
def scaled (s : PTm n) (x : Rect Γ M N) := view Γ M M (scalarMat s M) ◆ x

theorem view_scale (s A M N : PTm n) :
    view Γ M N (scaleMat s A M N) = scaled s (view Γ M N A) :=
  sound (scaleMat_eq_mul_left s A M N)

theorem view_scalar (s M : PTm n) :
    view Γ M M (scalarMat s M) = scaled s (unit Γ M) :=
  (mul_unit _).symm

theorem scaled_right (s : PTm n) (x : Rect Γ M N) :
    scaled s x = x ◆ view Γ N N (scalarMat s N) := by
  induction x using ind with | h A =>
  exact (view_scale s A M N).symm.trans (sound (scaleMat_eq_mul_right s A M N))

theorem scaled_mul (s : PTm n) (x : Rect Γ M K) (y : Rect Γ K N) :
    scaled s x ◆ y = scaled s (x ◆ y) :=
  assoc _ _ _

theorem mul_scaled (s : PTm n) (x : Rect Γ M K) (y : Rect Γ K N) :
    x ◆ scaled s y = scaled s (x ◆ y) := by
  rw [scaled_right, scaled_right, assoc]

theorem scaled_sum (s : PTm n) (x y : Rect Γ M N) :
    scaled s (x + y) = scaled s x + scaled s y :=
  mul_sum _ _ _

theorem scaled_opposite (s : PTm n) (x : Rect Γ M N) :
    scaled s (-x) = -scaled s x :=
  mul_opposite _ _

theorem scaled_zero (s M N : PTm n) :
    scaled s (view Γ M N (zeroMat M N)) = view Γ M N (zeroMat M N) :=
  rect_mul_zero (view Γ M M (scalarMat s M))

theorem transposed_scaled (s : PTm n) (x : Rect Γ M N) :
    transposed (scaled s x) = scaled s (transposed x) := by
  have h : transposed (view Γ M M (scalarMat s M)) = view Γ M M (scalarMat s M) :=
    sound (transpose_diagMat M (constVec s M))
  rw [scaled_right s (transposed x), scaled, transposed_mul, h]

open Lean Elab Tactic

/-- Expand sums, differences, negatives and transposes of rectangular
products. Move scalar factors outside products and through sums, preserving
the order of nested scalings. Apply the given `matEq` rules left to right, then collect like
terms using the additive group of each shape. Use `transpose_congr_matEq h`
for the transposed form of a hypothesis. For products alone, `ipra_mat_mul`
avoids expanding sums. Either tactic also proves equality of the entire
codes when both sides are products with the same output dimensions. -/
syntax "ipra_mat_expr" (" [" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ipra_mat_expr $[[$hs,*]]?) => do
    -- Replacing a product by a negative term can put a new sign between factors.
    let cleanup : Array Term := #[← `(opposite_mul), ← `(mul_opposite), ← `(rect_zero_mul), ← `(rect_mul_zero),
      ← `(scaled_mul), ← `(mul_scaled), ← `(scaled_zero), ← `(scaled_sum), ← `(scaled_opposite)]
    let laws : Array Term := #[← `(view_mul), ← `(view_unit), ← `(view_transpose), ← `(view_sub),
      ← `(view_scale), ← `(view_scalar), ← `(transposed_scaled), ← `(view_add), ← `(view_neg),
      ← `(diff), ← `(sub_eq_add_neg), ← `(transposed_mul),
      ← `(transposed_add), ← `(transposed_neg), ← `(transposed_unit), ← `(transposed_zero),
      ← `(transposed_twice), ← `(sum_mul), ← `(mul_sum),
      ← `(assoc), ← `(unit_mul)]
    MatrixProductTactic.prove (← `(post)) (← `(tactic| apply derive_of_post))
      (laws ++ cleanup) (hs.map (·.getElems) |>.getD #[]) cleanup
      (some (← `(tactic| (simp -failIfUnchanged only [view_zero] <;> abel1))))
      (productCode := some (← `(RationalMatrixAlgebra.product_code)))

end LeanProofs.IPRA.Analysis.RationalMatrixQuotient
