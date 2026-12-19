import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHilbertSchmidtBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquaredBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Hilbert–Schmidt control of a quadratic form

Pairing D with the rank-one operator v(vᵀG) bounds vᵀGDv in terms of vᵀGv.
This gives an operator estimate without an eigenbasis or square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalEq rationalLE_congr transitive reflexive subst_rationalLE)
open RationalArithmetic (multiply multiply_monotone subst_multiply negative)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl
  rationalEq_trans rationalEq_symm rationalEq_recode subtract_congr subtract_self multiply_one_right)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarOne)
open RationalLocalInversion (scaleMat scaleMat_at scaleMat_mul_left scaleMat_mul_right subst_scaleMat)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricAdjoint_eq_of_self_adjoint matTrace_congr_matEq
  matTrace_mul_cyclic matTrace_sub matTrace_scale matSub_at matSub subst_matSub matSub_congr_matEq
  matMul_sub_left matMul_sub_right)
open RationalNaturalProducts (multiply_interchange multiply_shuffle)
open RationalOrthogonalBasis (matTrace_one matMul_1x1_at)
open RationalPositiveDefiniteInverse (quadForm quadForm_nonneg symmetric_to_matEq_transpose
  subst_quadForm sq_nonneg rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right rationalLE_add_nonneg)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open private le_right_of_zero_le_sub_left from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H D c m s : PTm n}

private theorem rank_one_adjoint (v : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) :
    let u := matMul (transpose v m one) G one m m
    let Q := matMul v u m one m
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G Q m m) Q m m := by
  intro u Q
  have e : Γ ⊢[PRAAx] matEq (transpose u one m) (matMul G v m m one) m one :=
    matEq_trans (transpose_matMul _ _ _ _ _) (matEq_trans
      (matMul_congr_left _ _ _ _ (symmetric_to_matEq_transpose gs))
      (matMul_congr_right _ _ _ _ (transpose_transpose v m one)))
  apply metricAdjoint_eq_of_self_adjoint G Q m (symmetric_positive_nonzero G m gs gp)
  apply matEq_symm
  refine matEq_trans (matMul_congr_left G m m m (transpose_matMul v u m one m)) ?_
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  exact matEq_trans (matMul_congr_left u _ _ _ e) (matMul_assoc _ _ _ _ _ _ _)

/-- A matrix with scaled squared Hilbert–Schmidt norm at most one has
the corresponding quadratic form bound on every vector. -/
theorem quadForm_hs_bound (v : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (multiply c c) (hsNormSq G G D m m)) scalarOne) :
    Γ ⊢[PRAAx] rationalLE (multiply c (quadForm (matMul G D m m m) v m)) (quadForm G v m) := by
  let u := matMul (transpose v m one) G one m m
  let Q := matMul v u m one m
  let a := quadForm G v m
  have adj := rank_one_adjoint v gs gp
  have norm : Γ ⊢[PRAAx] rationalEq (hsNormSq G G Q m m) (multiply a a) := by
    refine rationalEq_trans (rationalEq_of_eq
      (matTrace_congr_matEq (matMul_congr_left Q m m m adj))) ?_
    refine rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq
      (matMul_assoc v u Q m one m m))) ?_
    refine rationalEq_trans (rationalEq_of_eq (matTrace_mul_cyclic _ _ _ _)) ?_
    refine rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq
      (matMul_assoc u Q v one m m one))) ?_
    refine rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq
      (matEq_trans (matMul_congr_right u one m one (matMul_assoc v u v m one m one))
        (matEq_symm (matMul_assoc _ _ _ _ _ _ _))))) ?_
    exact rationalEq_trans (matTrace_one _) (matMul_1x1_at _ _)
  have inner : Γ ⊢[PRAAx] rationalEq (hsInner G G Q D m m)
      (quadForm (matMul G D m m m) v m) := by
    refine rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq
      (matEq_trans (matMul_congr_left D m m m adj) (matMul_assoc v u D m one m m)))) ?_
    refine rationalEq_trans (rationalEq_of_eq (matTrace_mul_cyclic _ _ _ _)) ?_
    exact rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq
      (matMul_congr_left v one m one (matMul_assoc _ _ _ _ _ _ _)))) (matTrace_one _)
  have h := rationalLE_congr (multiply_rationalEq_congr inner inner)
    (multiply_rationalEq_congr norm (rationalEq_refl _))
    (hs_cauchy_schwarz G G Q D m m gs gp gs gp)
  apply RationalSquaredBounds.le_of_squares (quadForm_nonneg G v m gs gp)
  refine transitive (rationalLE_congr (multiply_shuffle _ _ _ _).eqSymm
    (multiply_interchange _ _ _) (multiply_monotone _ _ _
      (nonneg_num_of_rationalLE_zero (sq_nonneg c)) h)) ?_
  exact rationalLE_of_rationalEq_right
    (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _))
    (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero (sq_nonneg a)) bound)

private theorem sandwich_difference (B G K A c m s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matMul B (matSub G (scaleMat c K m m) m m) s m m) A s m s)
      (matSub (matMul (matMul B G s m m) A s m s)
        (scaleMat c (matMul (matMul B K s m m) A s m s) s s) s s) s s := by
  refine matEq_trans (matMul_congr_left A s m s (matMul_sub_right _ _ _ _ _ _)) ?_
  refine matEq_trans (matMul_sub_left _ _ _ _ _ _) (matSub_congr_matEq (matEq_refl _ _ _) ?_)
  exact matEq_trans (matMul_congr_left A s m s (scaleMat_mul_left _ _ _ _ _ _))
    (scaleMat_mul_right _ _ _ _ _ _)

private theorem quadForm_difference (v : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (multiply c c) (hsNormSq G G D m m)) scalarOne) :
    Γ ⊢[PRAAx] rationalLE scalarZero
      (quadForm (matSub G (scaleMat c (matMul G D m m m) m m) m m) v m) := by
  let z := multiply c (quadForm (matMul G D m m m) v m)
  have eq := matEq_at (sandwich_difference (Γ := Γ) (transpose v m one) G (matMul G D m m m)
    v c m one) (le_refl one) (le_refl one)
  have nn := rationalLE_add_nonneg (quadForm_hs_bound v gs gp bound) (reflexive (negative z))
  apply rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_trans eq (rationalEq_of_eq
    ((matSub_at _ _ _ _ _ _ (le_refl one) (le_refl one)).eqTrans
      (subtract_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ (le_refl one) (le_refl one)))))))
  exact rationalLE_of_rationalEq_left (rationalEq_of_eq (subtract_self z)) nn

/-- Pairing with DA costs at most the squared norm of A, once the
Hilbert–Schmidt norm of D is at most the reciprocal of the multiplier. -/
theorem hsInner_operator_bound (A : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (multiply c c) (hsNormSq G G D m m)) scalarOne) :
    Γ ⊢[PRAAx] rationalLE (multiply c (hsInner G H A (matMul D A m m s) m s))
      (hsNormSq G H A m s) := by
  let K := matMul G D m m m
  let B := matMul (RationalPositiveDefiniteInverse.ratInv H s) (transpose A m s) s s m
  let T := matSub G (scaleMat c K m m) m m
  have e : Γ ⊢[PRAAx] hsNormSq T H A m s ≐ RationalDivision.subtract (hsNormSq G H A m s)
      (multiply c (hsInner G H A (matMul D A m m s) m s)) := by
    refine (matTrace_congr_matEq (sandwich_difference B G K A c m s)).eqTrans ?_
    refine (matTrace_sub _ _ _).eqTrans (subtract_congr (.eqRefl _) ?_)
    refine (matTrace_scale _ _ _).eqTrans (multiply_congr (.eqRefl _) (matTrace_congr_matEq ?_))
    exact matEq_trans (matMul_congr_left A s m s (matEq_symm (matMul_assoc B G D s m m m)))
      (matMul_assoc _ _ _ _ _ _ _)
  apply le_right_of_zero_le_sub_left (rationalEq_of_eq e)
  refine hsNormSq_nonneg_of_psd T H A m s ?_ hs hp
  unfold T K
  ipra_enter with [gs,gp,bound] using [subst_quadForm,subst_matSub,subst_scaleMat,
    subst_matMul,subst_symmetric,subst_positivePivots,subst_rationalLE,subst_multiply,
    subst_hsNormSq,subst_scalarOne]
  exact quadForm_difference _ gs gp bound

#print axioms quadForm_hs_bound
#print axioms hsInner_operator_bound

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
