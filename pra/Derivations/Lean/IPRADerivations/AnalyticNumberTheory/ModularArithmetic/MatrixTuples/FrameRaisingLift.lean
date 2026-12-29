import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameShearLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameScaleReduction

/-! # Explicit raising representatives at a divisible modulus

Scale the chosen line by p, fixing its coordinate complement, and
apply the inverse of the lifted row shear. The line scale reduces
to the corresponding residual, with no prime-power restriction on Q. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i U : PTm n}

def lineScale (Q m i a : PTm n) :=
  frameScale Q m one (basisColumn Q m i one) (coordinateRow Q m i) a

def raisingLift (Q p m i U : PTm n) :=
  mul Q m m m (rowShearInv Q m i (changeBase p Q one m U)) (lineScale Q m i p)

ipra_subst lineScale [subst_frameScale,subst_basisColumn,subst_coordinateRow]
ipra_subst raisingLift [subst_mul,subst_rowShearInv,subst_changeBase,subst_lineScale]

theorem raisingLift_lt (p m i U : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] lt (raisingLift Q p m i U) (size Q m m) :=
  mul_lt _ _ _ _ _ hQ

theorem rowShear_raisingLift (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hu : Γ ⊢[PRAAx] mul p one m one U (basisColumn p m i one) ≐ unit p one) :
    Γ ⊢[PRAAx] mul Q m m m (rowShear Q m i (changeBase p Q one m U))
      (raisingLift Q p m i U) ≐ lineScale Q m i p := by
  have u := le_trans Common.one_le_two hQ
  exact ipra_chain [← mul_assoc _ _ _ _ _ _ _ u,
    mul_eq _ _ _ _ (lift_rowShear_inverse hp hQ hi hu).andE₂ (.eqRefl _),
    unit_mul hQ (frameScale_lt _ _ _ _ _ u)]

theorem changeBase_lineScale (m i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (lineScale Q m i p) ≐
      residual p m one (basisColumn p m i one) (coordinateRow p m i) := by
  unfold lineScale
  refine (changeBase_frameScale_zero _ _ _ _ hp hQ div (dvd_refl p)).eqTrans ?_
  ipra_rw [changeBase_basisColumn m i hp hQ,changeBase_coordinateRow m i hp hQ]
    using [subst_residual]

theorem changeBase_raisingLift (i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (hu : Γ ⊢[PRAAx] lt U (pw p m)) :
    Γ ⊢[PRAAx] changeBase Q p m m (raisingLift Q p m i U) ≐
      mul p m m m (rowShearInv p m i U)
        (residual p m one (basisColumn p m i one) (coordinateRow p m i)) :=
  (changeBase_mul _ _ _ _ _ (le_trans Common.one_le_two hp)
    (le_trans Common.one_le_two hQ) div).eqTrans
    (mul_eq _ _ _ _ (changeBase_rowShearInv i hp hQ div hu) (changeBase_lineScale m i hp hQ div))

#print axioms raisingLift_lt
#print axioms rowShear_raisingLift
#print axioms changeBase_lineScale
#print axioms changeBase_raisingLift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
