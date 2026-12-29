import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRowShear
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualRight

/-! # Residue of a raising representative

If U and V agree on X, the difference R = U − V kills X. Hence
R (I − X V) = R, so applying I − X R to the residual I − X V
changes the defining row from V to U. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k i X U V : PTm n}

theorem residual_change (hp : Γ ⊢[PRAAx] le two p) (hu : Γ ⊢[PRAAx] lt U (size p k m))
    (eq : Γ ⊢[PRAAx] mul p k m k V X ≐ mul p k m k U X) :
    Γ ⊢[PRAAx] mul p m m m (residual p m k X (sub p k m U V)) (residual p m k X V) ≐
      residual p m k X U := by
  have h := le_trans Common.one_le_two hp
  let R := sub p k m U V
  let P := residual p m k X V
  let E := residual p m k X R
  have rp := mul_residual_of_zero V hp (sub_lt k m U V h) (sub_kills h hu eq)
  have split : Γ ⊢[PRAAx] add p m m (mul p m k m X R) (mul p m m m E P) ≐ P :=
    (add_eq _ _ _ (mul_eq _ _ _ _ (.eqRefl X) rp.eqSymm) (.eqRefl _)).eqTrans
      (residual_decompose k X R hp (residual_lt m k X V h))
  have total : Γ ⊢[PRAAx] add p m m (mul p m k m X U) (mul p m m m E P) ≐ unit p m :=
    ipra_chain [add_eq _ _ _ (mul_eq _ _ _ _ (.eqRefl X) (add_sub_left V h hu).eqSymm) (.eqRefl _),
      add_eq _ _ _ (mul_add m k m X V R h) (.eqRefl _),add_assoc _ _ _ _ _ h,
      add_eq _ _ _ (.eqRefl _) split,add_sub_left _ h (unit_lt m h)]
  exact (sub_add_left (mul p m k m X U) h (mul_lt m m m E P h)).eqSymm.eqTrans
    (add_eq p m m total (.eqRefl _))

theorem raising_residue (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i m)
    (hu : Γ ⊢[PRAAx] lt U (size p one m))
    (uv : Γ ⊢[PRAAx] mul p one m one U (basisColumn p m i one) ≐ unit p one) :
    Γ ⊢[PRAAx] mul p m m m (rowShearInv p m i U)
      (residual p m one (basisColumn p m i one) (coordinateRow p m i)) ≐
      residual p m one (basisColumn p m i one) U :=
  residual_change hp hu ((basisColumn_retraction hp hi).eqTrans uv.eqSymm)

#print axioms residual_change
#print axioms raising_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
