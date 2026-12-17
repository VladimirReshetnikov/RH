import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldFlagBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldTraceTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagCharacter

/-! # A single additive character test at a flag position over a field

Take the retraction of the difference of the two projected maps.
The traces on the associated shear read the rank of this difference
by subtraction. Thus one computed rational multiplier suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockPartitions (upper lower)
open RationalBlockRank (traceTest equal_of_field_trace field_compose upper_field lower_field)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A B u v j h L P : PTm n}

def projectedNext (A S P L d j h : PTm n) :=
  let m := j+h+(j+h)
  matMul (nextRows L A S d j h) P d m m

def testWeight (A B P L u j h : PTm n) :=
  let w := j*h+h
  let X := projectedNext A (upper w w) P L (u*h) (j*h) h
  let Y := projectedNext B (lower w w) P L (u*h) (j*h) h
  traceTest X Y u (j+one+(j+one)) h

def probe (A B P L u j h : PTm n) :=
  let w := j*h+h
  let W := testWeight A B P L u j h
  let U := shearRows (upper w w) P W L (u*h) w
  let V := shearRows (lower w w) P W L (u*h) w
  characterTest A B U V (u*h) (j*h) h

theorem projected_field (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (pos : Γ ⊢[PRAAx] lt (j+one) v) :
    let w := j*h+h
    let k := j+one+(j+one)
    (Γ ⊢[PRAAx] isBlockAlgMat E a k k h P) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a u u h L) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a u k h (projectedNext A (upper w w) P L (u*h) (j*h) h) ⋏
      isBlockAlgMat E a u k h (projectedNext B (lower w w) P L (u*h) (j*h) h)) := by
  intro w k hp hl
  have width : Γ ⊢[PRAAx] w ≐ (j+one)*h := by unfold w; ipra_ring
  have cols : Γ ⊢[PRAAx] w+w ≐ k*h := by unfold w k; ipra_ring
  have alg := (isRatField_comm field).andE₁
  have first := next_field alg ha hl (upper_field alg width width) pos
  have second := next_field alg hb hl (lower_field alg width width) pos
  exact .andI (field_compose alg first hp (.eqRefl _) cols cols)
    (field_compose alg second hp (.eqRefl _) cols cols)

private theorem equal_at_width {X Y m : PTm n}
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a u v h X)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a u v h Y)
    (cols : Γ ⊢[PRAAx] m ≐ v*h) :
    let W := traceTest X Y u v h
    let r := fun Z => matTrace (matMul Z W (u*h) m (u*h)) (u*h)
    (Γ ⊢[PRAAx] RationalArgmin.rationalEq (r X) (r Y)) → (Γ ⊢[PRAAx] matEq X Y (u*h) m) := by
  intro W r eq
  unfold r at eq
  ipra_rw [cols] at eq using [RationalArgmin.subst_rationalEq,subst_matTrace,subst_matMul]
  ipra_rw [cols] using [subst_matEq]
  exact equal_of_field_trace field hx hy eq

theorem equal_of_probe (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a u v h B)
    (pos : Γ ⊢[PRAAx] lt (j+one) v) :
    let w := j*h+h
    let k := j+one+(j+one)
    let X := projectedNext A (upper w w) P L (u*h) (j*h) h
    let Y := projectedNext B (lower w w) P L (u*h) (j*h) h
    (Γ ⊢[PRAAx] isBlockAlgMat E a k k h P) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a u u h L) →
    (Γ ⊢[PRAAx] probe A B P L u j h) →
    (Γ ⊢[PRAAx] matEq X Y (u*h) (w+w)) := by
  intro w k X Y hp hl ok
  let W := testWeight A B P L u j h
  have cols : Γ ⊢[PRAAx] w+w ≐ k*h := by unfold w k; ipra_ring
  have both := projected_field field ha hb pos hp hl
  let U := shearRows (upper w w) P W L (u*h) w
  let V := shearRows (lower w w) P W L (u*h) w
  have tr := traces_of_test (A := A) (B := B) (U := U) (V := V) (d := u*h) (j := j*h) (h := h) ok
  have left := shear_trace (Γ := Γ) A (upper w w) P W L (u*h) (j*h) h
  have right := shear_trace (Γ := Γ) B (lower w w) P W L (u*h) (j*h) h
  have eq := rationalEq_trans (rationalEq_of_eq left)
    (rationalEq_trans tr (rationalEq_of_eq right.eqSymm))
  exact equal_at_width (X := X) (Y := Y) field both.andE₁ both.andE₂ cols eq

#print axioms projected_field
#print axioms equal_of_probe

end LeanProofs.IPRA.Analysis.RationalTailSystem
