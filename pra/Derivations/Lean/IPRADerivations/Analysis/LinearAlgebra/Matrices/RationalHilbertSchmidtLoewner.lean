import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtOperator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer

/-! # A rational Loewner bound from the Hilbert–Schmidt norm

If Q² times the squared norm of D is at most P², apply the quadratic
form estimate with multiplier Q/P and return to the scale P/Q.
The comparison holds for an arbitrary matrix D, including when D
is not self-adjoint in the given metric. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalDivision (rationalEq_symm)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegerNormalization (normalize_integer)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra (matMul subst_matMul identityMat matMul_id_left matEq_refl)
open RationalNonnegativePowers (fraction_multiply nat_mul_fraction)
open RationalOrderLaws (cancel_positive_rationalLE rationalLE_of_rationalEq_right)
open RationalPositiveDefiniteEquivalence (loewnerLe quadForm_scaleMat)
open RationalPositiveDefiniteInverse (subst_quadForm)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode natCode_congr natCode_multiply natCode_nonnegative)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H D m P Q x y : PTm n}

private theorem clear_multiplier (a x : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] multiply (natCode Q) (multiply (fraction a Q) x) ≐ multiply (natCode a) x := by
  refine (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr ?_ (.eqRefl _))
  refine (nat_mul_fraction hq (.eqRefl _)).eqTrans ?_
  exact (normalize_integer _ (ZT.ofNat a) _ hq (by ipra_lc)).eqTrans
    (normalize_integer _ _ _ (le_refl one) (by ipra_lc)).eqSymm

private theorem normalized_square (hp : Γ ⊢[PRAAx] le one P)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (Q*Q)) x) (natCode (P*P))) :
    let c := fraction Q P
    Γ ⊢[PRAAx] rationalLE (multiply (multiply c c) x) scalarOne := by
  have pp := Common.one_le_mul P P hp hp
  apply cancel_positive_rationalLE (positive_natCode_of_pos pp)
  refine rationalLE_congr ?_ ?_ bound
  · exact ((multiply_congr (.eqRefl _) (multiply_congr (fraction_multiply Q P Q P hp hp) (.eqRefl x))).eqTrans
      (clear_multiplier (Q*Q) x pp)).eqSymm
  · exact ((natCode_multiply (P*P) one).eqTrans (natCode_congr (Common.mul_one_right _))).eqSymm

private theorem transfer_multiplier (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (fraction Q P) x) y) :
    Γ ⊢[PRAAx] rationalLE x (multiply (fraction P Q) y) := by
  apply cancel_positive_rationalLE (positive_natCode_of_pos hq)
  exact rationalLE_congr (clear_multiplier Q x hp) (clear_multiplier P y hq).eqSymm
    (multiply_monotone _ _ _ (natCode_nonnegative P) bound)

/-- The same metric is used on the domain and codomain of D. -/
theorem loewnerLe_of_hsNormSq (hs : Γ ⊢[PRAAx] symmetric H m)
    (hg : Γ ⊢[PRAAx] positivePivots H m)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (Q*Q)) (hsNormSq H H D m m)) (natCode (P*P))) :
    Γ ⊢[PRAAx] loewnerLe (matMul H D m m m) (scaleMat (fraction P Q) H m m) m := by
  have unit := normalized_square hp bound
  unfold loewnerLe
  ipra_enter with [hs,hg,hp,hq,unit] using [subst_quadForm,subst_matMul,subst_scaleMat,subst_fraction,
    subst_rationalLE,subst_multiply,subst_scalarOne,subst_symmetric,subst_positivePivots,subst_hsNormSq]
  exact rationalLE_of_rationalEq_right (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (transfer_multiplier hp hq (quadForm_hs_bound _ hs hg unit))

theorem loewnerLe_of_hsNormSq_identity (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (Q*Q))
      (hsNormSq (identityMat m) (identityMat m) D m m)) (natCode (P*P))) :
    Γ ⊢[PRAAx] loewnerLe D (scaleMat (fraction P Q) (identityMat m) m m) m :=
  loewnerLe_congr_matEq (matMul_id_left D m m) (matEq_refl _ _ _)
    (loewnerLe_of_hsNormSq (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m) hp hq bound)

#print axioms clear_multiplier
#print axioms normalized_square
#print axioms transfer_multiplier
#print axioms loewnerLe_of_hsNormSq
#print axioms loewnerLe_of_hsNormSq_identity

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
