import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComplexSimilarity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm

/-! # Gaussian scalar multiplication of rectangular operators

Multiplication by a Gaussian rational acts on each real coordinate plane
by the same similarity. Pulling the identity metric back along this action
multiplies the entire Gram matrix by the squared modulus, including when
the scalar vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
  (matScale subst_matScale matScale_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalInvertibleNorm (norm_nonnegative)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (add_congr multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at matAdd_congr_matEq)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl subtract_congr)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq metricGram_right_factor)
open RationalKroneckerProduct (matKron_add_right matKron_scale_left matKron_scale_right matKron_id)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at scaleMat_mul_right
  scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram matSub subst_matSub matSub_at matSub_congr_matEq)
open RationalRealification (realify realify_congr realify_mul scalarAction tensor_similarity plane_gram)
open RationalRepresentationOrder (rationalLE_zero_of_nonneg_num nonneg_num_of_rationalLE_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X Y m k q : PTm n}

theorem parts_matScale (z : PTm n) (h : Γ ⊢[PRAAx] parts A X Y m k) :
    Γ ⊢[PRAAx] parts (matScale z A m k)
      (matSub (scaleMat (fstT z) X m k) (scaleMat (sndT z) Y m k) m k)
      (matAdd (scaleMat (fstT z) Y m k) (scaleMat (sndT z) X m k) m k) m k := by
  unfold parts columnParts
  ipra_enter [hj,hi] with [h] using [subst_parts,subst_rationalEq,subst_cell,subst_matScale,
    subst_scaleMat,subst_matSub,subst_matAdd,subst_fstT,subst_sndT]
  ipra_scope [j,i] sh Δ shifting [z,A,m,k]
  have p := parts_at h hi hj
  have e := matScale_at z' A' m' k' i j hi hj
  have entry (a : PTm (n+2)) {B c : PTm (n+2)} (hb : Δ ⊢[PRAAx] rationalEq (cell B i j) c) :
      Δ ⊢[PRAAx] cell (scaleMat a B m' k') i j ≐ multiply a c :=
    (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_rationalEq_congr (rationalEq_refl _) hb)
  refine .andI (rationalEq_of_eq ?_) (rationalEq_of_eq ?_)
  · exact ipra_chain [matSub_at _ _ _ _ _ _ hi hj,
      subtract_congr (entry _ p.andE₁) (entry _ p.andE₂), ← fst_pair _ _, ← congrFst e]
  · exact ipra_chain [matAdd_at _ _ _ _ _ _ hi hj,
      add_congr (entry _ p.andE₂) (entry _ p.andE₁), ← snd_pair _ _, ← congrSnd e]

private theorem scalar_coordinates (a b m : PTm n) :
    Γ ⊢[PRAAx] matEq (scalarAction a b m)
      (realify (scaleMat a (identityMat m) m m) (scaleMat b (identityMat m) m m) m m)
      (m*two) (m*two) :=
  matEq_trans (matKron_add_right _ _ _ _ _ _ _) (matAdd_congr_matEq
    (matEq_trans (matKron_scale_right _ _ _ _ _ _ _) (matEq_symm (matKron_scale_left _ _ _ _ _ _ _)))
    (matEq_trans (matKron_scale_right _ _ _ _ _ _ _) (matEq_symm (matKron_scale_left _ _ _ _ _ _ _))))

theorem realified_matScale (z A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (realified (matScale z A m k) m k)
      (matMul (scalarAction (fstT z) (sndT z) m) (realified A m k) (m*two) (m*two) (k*two))
      (m*two) (k*two) := by
  have act (a X : PTm n) : Γ ⊢[PRAAx] matEq
      (matMul (scaleMat a (identityMat m) m m) X m m k) (scaleMat a X m k) m k :=
    matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left _ _ _))
  exact matEq_symm (ipra_chain matEq_trans with matEq_symm [
    matMul_congr_left _ _ _ _ (scalar_coordinates _ _ _),
    realify_mul _ _ _ _ _ _ _,
    realify_congr (matSub_congr_matEq (act _ _) (act _ _)) (matAdd_congr_matEq (act _ _) (act _ _)),
    ← realified_of_parts (parts_matScale z (coordinates A m k))])

theorem metricGram_matScale (z A m k : PTm n) :
    Γ ⊢[PRAAx] matEq
      (metricGram (identityMat (m*two)) (realified (matScale z A m k) m k) (m*two) (k*two))
      (scaleMat (qnormSq z)
        (metricGram (identityMat (m*two)) (realified A m k) (m*two) (k*two)) (k*two) (k*two))
      (k*two) (k*two) := by
  have idEq := matKron_id (Γ := Γ) m two
  have iso := ipra_chain matEq_trans [
    metricGram_congr_matEq (matEq_symm idEq) (matEq_refl _ _ _),
    tensor_similarity (fstT z) (sndT z) (identityMat m) m (plane_gram _ _),
    scaleMat_congr_matEq (rationalEq_refl _) idEq]
  exact ipra_chain matEq_trans [
    metricGram_congr_matEq (matEq_refl _ _ _) (realified_matScale z A m k),
    metricGram_right_factor _ _ _ _ _ _,
    metricGram_congr_matEq iso (matEq_refl _ _ _),
    metricGram_scale_metric _ _ _ _ _]

theorem squaredGain_matScale (z : PTm n) (h : Γ ⊢[PRAAx] squaredGain A m k q) :
    Γ ⊢[PRAAx] squaredGain (matScale z A m k) m k (multiply (qnormSq z) q) :=
  loewnerLe_congr_matEq (matEq_symm (metricGram_matScale z A m k)) (scaleMat_scaleMat _ _ _ _ _)
    (loewnerLe_scaleMat _ _ _ _ (rationalLE_zero_of_nonneg_num (norm_nonnegative z)) h)

/-- With a common nonnegative gain bound, put the scalar majorant on the
right, as in each summand of `eachSquaredGain` when `r` is the squared radius. -/
theorem squaredGain_matScale_le {z r : PTm n}
    (h : Γ ⊢[PRAAx] squaredGain A m k q) (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (hz : Γ ⊢[PRAAx] rationalLE (qnormSq z) r) :
    Γ ⊢[PRAAx] squaredGain (matScale z A m k) m k (multiply q r) :=
  squaredGain_mono (squaredGain_matScale z h)
    (rationalLE_congr (multiply_commutative _ _) (.eqRefl _)
      (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero hq) hz))

#print axioms parts_matScale
#print axioms realified_matScale
#print axioms metricGram_matScale
#print axioms squaredGain_matScale
#print axioms squaredGain_matScale_le

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
