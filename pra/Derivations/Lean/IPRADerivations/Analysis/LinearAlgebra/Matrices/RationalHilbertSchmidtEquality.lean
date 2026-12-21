import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero

/-! # Equality from the Hilbert–Schmidt pairing

If the mixed pairing dominates both squared norms then the difference
has zero squared norm. This form avoids any division by the norms. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalOrderLaws (diff_nonneg diff_nonpos)
open RationalGaussianEmbedding (scalarZero)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero matSub)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Y m s : PTm n}

/-- Set `D = X − Y`. The assumptions give `⟨D,X⟩ ≤ 0 ≤ ⟨D,Y⟩`, so
`⟨D,D⟩ = ⟨D,X⟩ − ⟨D,Y⟩ ≤ 0`. -/
theorem hs_difference_nonpositive (gs : Γ ⊢[PRAAx] symmetric G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (a : Γ ⊢[PRAAx] rationalLE (hsNormSq G H X m s) (hsInner G H Y X m s))
    (b : Γ ⊢[PRAAx] rationalLE (hsNormSq G H Y m s) (hsInner G H Y X m s)) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H (matSub X Y m s) m s) scalarZero := by
  let D := matSub X Y m s
  have flip := hsInner_symm G H Y X m s gs hs (symmetric_positive_nonzero _ _ hs hp)
  have dx := rationalLE_congr (hsInner_sub_left G H X Y X m s).eqSymm (.eqRefl _) (diff_nonpos a)
  have dy := rationalLE_congr (.eqRefl _) (hsInner_sub_left G H X Y Y m s).eqSymm
    (diff_nonneg (rationalLE_congr (.eqRefl _) flip b))
  exact rationalLE_congr (hsInner_sub_right G H D X Y m s).eqSymm (.eqRefl _)
    (diff_nonpos (transitive dx dy))

theorem matEq_of_hs_bounds
    (a : Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat m) (identityMat s) X m s)
      (hsInner (identityMat m) (identityMat s) Y X m s))
    (b : Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat m) (identityMat s) Y m s)
      (hsInner (identityMat m) (identityMat s) Y X m s)) :
    Γ ⊢[PRAAx] matEq X Y m s :=
  matEq_of_matSub_zero (zero_of_hsNormSq (hs_difference_nonpositive (sym m) (sym s) (pivots s) a b))

#print axioms hs_difference_nonpositive
#print axioms matEq_of_hs_bounds

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
