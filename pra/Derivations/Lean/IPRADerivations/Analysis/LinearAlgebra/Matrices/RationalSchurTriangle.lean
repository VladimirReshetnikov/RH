import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurCrossBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTriangle

/-! # Hilbert–Schmidt triangle inequality with independent Schur weights -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalBlockTriangular (matAdd)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr add_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open private regroup_quad_sum from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open private add_scaled_bounds from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H M N A B D R a b u v : PTm n}

theorem schur_triangle
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H A M N)) (natCode (a*u*R)))
    (hb : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H B M N)) (natCode (b*v*R))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (matAdd A B M N) M N))
      (natCode ((a+b)*(u+v)*R)) := by
  have cross := hsInner_of_schur_bounds gs gp hs hp ha hb
  have total := add_scaled_bounds ha (add_scaled_bounds cross hb)
  have symm := hsInner_symm G H B A M N gs hs (symmetric_positive_nonzero H N hs hp)
  have expand := (hsInner_add_left (Γ := Γ) G H A B (matAdd A B M N) M N).eqTrans
    (add_congr (hsInner_add_right _ _ _ _ _ _ _)
      ((hsInner_add_right _ _ _ _ _ _ _).eqTrans (add_congr symm (.eqRefl _))))
  exact rationalLE_congr
    (multiply_congr (.eqRefl _) (expand.eqTrans (regroup_quad_sum _ _ _)).eqSymm)
    (natCode_congr (by ipra_ring)) total

#print axioms schur_triangle

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
