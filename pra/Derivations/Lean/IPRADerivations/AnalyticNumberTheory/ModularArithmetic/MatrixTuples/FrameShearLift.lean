import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRowLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedResidualReduction

/-! # Lifting the change of a coordinate form

Use the least representatives of the row entries before taking the
shear. This gives an invertible change of frame even if the larger
modulus has additional prime factors. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i U : PTm n}

theorem lift_rowShear_inverse (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hi : Γ ⊢[PRAAx] lt i m)
    (hu : Γ ⊢[PRAAx] mul p one m one U (basisColumn p m i one) ≐ unit p one) :
    let L := changeBase p Q one m U
    let J := rowShear Q m i L
    let K := rowShearInv Q m i L
    Γ ⊢[PRAAx] mul Q m m m K J ≐ unit Q m ⋏ mul Q m m m J K ≐ unit Q m := by
  have b := lt_congr (.eqRefl _) (row_size Q m)
    (changeBase_lt p one m U (le_trans Common.one_le_two hQ))
  have hit := lift_row_normalized hp hQ hi hu
  exact .andI (rowShear_left hQ hi b hit) (rowShear_right hQ hi b hit)

theorem changeBase_rowShearInv (i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (hu : Γ ⊢[PRAAx] lt U (pw p m)) :
    Γ ⊢[PRAAx] changeBase Q p m m (rowShearInv Q m i (changeBase p Q one m U)) ≐
      rowShearInv p m i U := by
  have h := le_trans Common.one_le_two hp
  have u := le_trans Common.one_le_two hQ
  have b := lt_congr (.eqRefl _) (row_size p m).eqSymm hu
  have sec := changeBase_section h (dvd_le_of_pos div (Common.pos_of_one_le u)) b
  have diff : Γ ⊢[PRAAx] changeBase Q p one m
      (sub Q one m (changeBase p Q one m U) (coordinateRow Q m i)) ≐
      sub p one m U (coordinateRow p m i) := by
    refine (changeBase_sub _ _ h u div).eqTrans ?_
    ipra_rw [sec,changeBase_coordinateRow m i hp hQ] using [subst_sub]
  unfold rowShearInv
  refine (changeBase_residual _ _ _ _ hp hQ div).eqTrans ?_
  ipra_rw [changeBase_basisColumn m i hp hQ,diff] using [subst_residual]

#print axioms lift_rowShear_inverse
#print axioms changeBase_rowShearInv

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
