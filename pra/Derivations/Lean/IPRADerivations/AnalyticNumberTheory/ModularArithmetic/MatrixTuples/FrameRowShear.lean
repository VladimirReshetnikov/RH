import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineCounts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMixedMeet
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse

/-! # Replacing a coordinate form by a prescribed row

Write X for the i-th basis column and V for its transpose. When U X = 1,
the correction R = U − V kills X. The shear I + X R fixes X, carries V
to U by right multiplication, and has inverse I − X R. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t k i U V X R : PTm n}

/-- The inverse formula holds for any rectangular factors with R X = 0. -/
theorem residual_frameShear (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p t k)) (hz : Γ ⊢[PRAAx] mul p k t k R X ≐ zero) :
    Γ ⊢[PRAAx] mul p t t t (residual p t k X R) (frameShear p t k X R) ≐ unit p t := by
  have h := le_trans Common.one_le_two hp
  refine (mul_frameShear k X R hp (residual_lt t k X R h)).eqTrans ?_
  have fix := residual_fixes X hp hx hz
  exact (add_eq _ _ _ (.eqRefl _) (mul_eq _ _ _ _ fix (.eqRefl R))).eqTrans
    ((add_comm _ _ _ _ h).eqTrans (add_sub_left _ h (unit_lt _ h)))

theorem frameShear_residual (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p t k)) (hz : Γ ⊢[PRAAx] mul p k t k R X ≐ zero) :
    Γ ⊢[PRAAx] mul p t t t (frameShear p t k X R) (residual p t k X R) ≐ unit p t :=
  reverse_inverse hp (frameShear_lt _ _ _ _ (le_trans Common.one_le_two hp))
    (residual_frameShear hp hx hz)

theorem mul_frameShear_sub (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt V (size p k t)) (hu : Γ ⊢[PRAAx] lt U (size p k t))
    (vx : Γ ⊢[PRAAx] mul p k t k V X ≐ unit p k) :
    Γ ⊢[PRAAx] mul p k t t V (frameShear p t k X (sub p k t U V)) ≐ U := by
  have h := le_trans Common.one_le_two hp
  refine (mul_frameShear k X _ hp hv).eqTrans (Prf.eqTrans (add_eq _ _ _ (.eqRefl _) ?_)
    (add_sub_left V h hu))
  exact (mul_eq _ _ _ _ vx (.eqRefl _)).eqTrans (unit_mul hp (sub_lt _ _ _ _ h))

def coordinateRow (p t i : PTm n) := transpose p t one (basisColumn p t i one)

def rowShear (p t i U : PTm n) :=
  frameShear p t one (basisColumn p t i one) (sub p one t U (coordinateRow p t i))

def rowShearInv (p t i U : PTm n) :=
  residual p t one (basisColumn p t i one) (sub p one t U (coordinateRow p t i))

ipra_subst coordinateRow [subst_transpose,subst_basisColumn]
ipra_subst rowShear [subst_frameShear,subst_basisColumn,subst_sub,subst_coordinateRow]
ipra_subst rowShearInv [subst_residual,subst_basisColumn,subst_sub,subst_coordinateRow]

theorem coordinateRow_lt (t i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (coordinateRow p t i) (pw p t) :=
  lt_congr (.eqRefl _) (row_size p t) (transpose_lt _ _ _ hp)

theorem rowShear_lt (t i U : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (rowShear p t i U) (size p t t) :=
  frameShear_lt _ _ _ _ hp

theorem rowShearInv_lt (t i U : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (rowShearInv p t i U) (size p t t) :=
  residual_lt _ _ _ _ hp

theorem coordinateRow_mul_rowShear (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t)) :
    Γ ⊢[PRAAx] mul p one t t (coordinateRow p t i) (rowShear p t i U) ≐ U :=
  mul_frameShear_sub hp (transpose_lt _ _ _ (le_trans Common.one_le_two hp))
    (lt_congr (.eqRefl _) (row_size p t).eqSymm hu) (basisColumn_retraction hp hi)

theorem coordinateRow_shear_image (Z : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t)) :
    Γ ⊢[PRAAx] mul p one t one (coordinateRow p t i) (mul p t t one (rowShear p t i U) Z) ≐
      mul p one t one U Z :=
  (mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqSymm.eqTrans
    (mul_eq _ _ _ _ (coordinateRow_mul_rowShear hp hi hu) (.eqRefl _))

private theorem row_difference_kills (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    Γ ⊢[PRAAx] mul p one t one (sub p one t U (coordinateRow p t i))
      (basisColumn p t i one) ≐ zero :=
  sub_kills (le_trans Common.one_le_two hp) (lt_congr (.eqRefl _) (row_size p t).eqSymm hu)
    ((basisColumn_retraction hp hi).eqTrans hit.eqSymm)

theorem rowShear_fixed (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    let X := basisColumn p t i one
    Γ ⊢[PRAAx] mul p t t one (rowShear p t i U) X ≐ X :=
  frameShear_fixed _ hp (basisColumn_lt _ _ _ (le_trans Common.one_le_two hp))
    (row_difference_kills hp hi hu hit)

theorem rowShear_left (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    Γ ⊢[PRAAx] mul p t t t (rowShearInv p t i U) (rowShear p t i U) ≐ unit p t :=
  residual_frameShear hp (basisColumn_lt _ _ _ (le_trans Common.one_le_two hp))
    (row_difference_kills hp hi hu hit)

theorem rowShear_right (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i t) (hu : Γ ⊢[PRAAx] lt U (pw p t))
    (hit : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    Γ ⊢[PRAAx] mul p t t t (rowShear p t i U) (rowShearInv p t i U) ≐ unit p t :=
  frameShear_residual hp (basisColumn_lt _ _ _ (le_trans Common.one_le_two hp))
    (row_difference_kills hp hi hu hit)

#print axioms residual_frameShear
#print axioms frameShear_residual
#print axioms mul_frameShear_sub
#print axioms coordinateRow_mul_rowShear
#print axioms coordinateRow_shear_image
#print axioms rowShear_fixed
#print axioms rowShear_left
#print axioms rowShear_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
