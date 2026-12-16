import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCrossBound

/-! # Weighted Hilbert–Schmidt triangle inequality for rectangular matrices -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_add)
open RationalArithmetic (add multiply)
open RationalAlgebra (multiply_congr multiply_add add_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalPositiveDefiniteInverse (rationalLE_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H M N A B D R a b : PTm n}

private theorem add_scaled_bounds {X Y c S : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE (multiply c X) (natCode R))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply c Y) (natCode S)) :
    Γ ⊢[PRAAx] rationalLE (multiply c (add X Y)) (natCode (R+S)) :=
  rationalLE_congr (multiply_add _ _ _).eqSymm (natCode_add R S) (rationalLE_add_nonneg ha hb)

theorem weighted_triangle
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H A M N)) (natCode (pw a two*R)))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H B M N)) (natCode (pw b two*R))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (matAdd A B M N) M N))
      (natCode (pw (a+b) two*R)) := by
  have ab := hsInner_of_weighted_bound gs gp hs hp ha hb
  have ba := hsInner_of_weighted_bound gs gp hs hp hb ha
  have total := add_scaled_bounds (add_scaled_bounds ha ab) (add_scaled_bounds ba hb)
  have expand := (hsInner_add_left (Γ := Γ) G H A B (matAdd A B M N) M N).eqTrans
    (add_congr (hsInner_add_right _ _ _ _ _ _ _) (hsInner_add_right _ _ _ _ _ _ _))
  refine rationalLE_congr (multiply_congr (.eqRefl _) expand.eqSymm) (natCode_congr ?_) total
  ipra_rw [Common.pw_two a, Common.pw_two b, Common.pw_two (a+b)]
  ipra_ring

#print axioms weighted_triangle

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
