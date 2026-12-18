import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentYoung
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentRadius

/-! # A second moment with leading coefficient one

For a relative allowance of 9/d, reserve 3/d for the approximate
family. A squared error of at most 1/d² then suffices, including
at d = 1. The normalization need not be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_nonnegative
  natCode_order add_monotone)
open RationalAlgebra (multiply_congr multiply_associative multiply_add)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalEnergyComparison (rescale_upper cancel_scale)
open RationalNaturalProducts (multiply_interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X Y : PTm 2} {s N x y d K : PTm n}

theorem weighted_moment (hd : Γ ⊢[PRAAx] le one d)
    (main : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (secondMoment Y s N y))
      (natCode ((d+num 3)*K)))
    (gap : Γ ⊢[PRAAx] rationalLE (multiply (natCode (d*d))
      (secondMoment (differences X Y) s N (differenceData s x y))) (natCode K)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (secondMoment X s N x))
      (natCode ((d+num 9)*K)) := by
  have scale {a T b : PTm n} (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) T) (natCode b)) :
      Γ ⊢[PRAAx] rationalLE (multiply (natCode a) (multiply (natCode d) T)) (natCode (a*b)) :=
    rationalLE_congr (.eqRefl _) (natCode_multiply a b)
      (multiply_monotone _ _ _ (natCode_nonnegative a) h)
  have err := rationalLE_congr ((multiply_congr (natCode_multiply d d).eqSymm
    (.eqRefl _)).eqTrans (multiply_associative _ _ _)) (.eqRefl _) gap
  have est := multiply_monotone (Γ := Γ) _ _ _ (natCode_nonnegative d) (secondMoment_young X Y s N x y d)
  apply cancel_scale hd
  refine transitive (rationalLE_congr (.eqRefl _) (multiply_add _ _ _) est) ?_
  have left := rationalLE_congr (multiply_interchange _ _ _) (.eqRefl _) (scale (a := d+one) main)
  have right := rationalLE_congr ((multiply_interchange _ _ _).eqTrans
    (multiply_congr (.eqRefl _) ((multiply_interchange _ _ _).eqTrans
      ((multiply_associative _ _ _).eqSymm.eqTrans
        (multiply_congr (natCode_multiply _ _) (.eqRefl _)))))) (.eqRefl _) (scale (a := d+one) err)
  refine transitive (rationalLE_congr (.eqRefl _) (natCode_add _ _)
    (add_monotone _ _ _ _ left right)) ?_
  refine rationalLE_congr (.eqRefl _) (natCode_multiply _ _).eqSymm (natCode_order _ _ ?_)
  ipra_le! with [hd]

theorem weighted_radius (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] levelRadius (differences X Y) s N (differenceData s x y) one (d*succ N)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (d*d))
      (secondMoment (differences X Y) s N (differenceData s x y))) (natCode (s*s)) := by
  have pos : Γ ⊢[PRAAx] le one (d*succ N) := by ipra_le! with [hd]
  exact rescale_upper (by ipra_le! with [pos]) (by ipra_le!) (secondMoment_of_radius pos h)

#print axioms weighted_moment
#print axioms weighted_radius

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
