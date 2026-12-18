import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtZero
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds

/-! # Equality from the Hilbert–Schmidt pairing

If the mixed pairing dominates both squared norms then the difference
has zero squared norm. This form avoids any division by the norms. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalAlgebra (add_commutative)
open RationalArgmin (rationalLE rationalLE_congr eq_le transitive reflexive)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_left)
open RationalDivision (add_zero_right rationalEq_of_eq rationalEq_symm rationalEq_recode rationalEq_trans)
open RationalEnergyComparison (cancel_add)
open RationalGaussianEmbedding (scalarZero)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Y m s : PTm n}

private theorem add_zero_bound (x : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (add x scalarZero) x :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)

theorem hs_difference_nonpositive (gs : Γ ⊢[PRAAx] symmetric G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (a : Γ ⊢[PRAAx] rationalLE (hsNormSq G H X m s) (hsInner G H Y X m s))
    (b : Γ ⊢[PRAAx] rationalLE (hsNormSq G H Y m s) (hsInner G H Y X m s)) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H (matSub X Y m s) m s) scalarZero := by
  let D := matSub X Y m s
  let B (U V : PTm n) := hsInner G H U V m s
  have e := matAdd_sub_cancel (Γ := Γ) X Y m s
  have left (U : PTm n) : Γ ⊢[PRAAx] add (B Y U) (B D U) ≐ B X U :=
    (add_commutative _ _).eqTrans ((hsInner_add_left _ _ _ _ _ _ _).eqSymm.eqTrans
      (hsInner_congr_matEq e (matEq_refl U m s)))
  have right : Γ ⊢[PRAAx] add (B D Y) (B D D) ≐ B D X :=
    (add_commutative _ _).eqTrans ((hsInner_add_right _ _ _ _ _ _ _).eqSymm.eqTrans
      (hsInner_congr_matEq (matEq_refl D m s) e))
  have flip := hsInner_symm G H Y X m s gs hs (symmetric_positive_nonzero _ _ hs hp)
  have dx := cancel_add (rationalLE_congr (left X).eqSymm (.eqRefl _)
    (transitive a (eq_le (rationalEq_symm (add_zero_bound _)))))
  have dy := cancel_add (rationalLE_congr (.eqRefl _) (flip.eqTrans (left Y).eqSymm)
    (transitive (eq_le (add_zero_bound _)) b))
  exact cancel_add (rationalLE_congr right.eqSymm (.eqRefl _)
    (transitive dx (transitive dy (eq_le (rationalEq_symm (add_zero_bound _))))))

theorem matEq_of_hs_bounds
    (a : Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat m) (identityMat s) X m s)
      (hsInner (identityMat m) (identityMat s) Y X m s))
    (b : Γ ⊢[PRAAx] rationalLE (hsNormSq (identityMat m) (identityMat s) Y m s)
      (hsInner (identityMat m) (identityMat s) Y X m s)) :
    Γ ⊢[PRAAx] matEq X Y m s := by
  have z := zero_of_hsNormSq (hs_difference_nonpositive (sym m) (sym s) (pivots s) a b)
  exact matEq_trans (matEq_symm (matAdd_sub_cancel X Y m s))
    (matEq_trans (matAdd_congr_matEq z (matEq_refl _ _ _)) (matAdd_zero_left _ _ _))

#print axioms hs_difference_nonpositive
#print axioms matEq_of_hs_bounds

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
