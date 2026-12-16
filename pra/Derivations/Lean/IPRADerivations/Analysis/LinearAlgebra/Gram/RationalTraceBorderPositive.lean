import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockPositive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Positivity of a repeated trace metric with a scaled final block -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (add_congr)
open RationalArgmin (subst_rationalEq)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (matAdd matAdd_at subst_matAdd transpose_identityMat)
open RationalBorderMetric (positive_block positive_add)
open RationalDivision (rationalEq_refl rationalEq_of_eq)
open RationalKroneckerProduct (transpose_matKron matKron_congr_matEq)
open RationalLocalInversion (scaleMat scaleMat_one scaleMat_congr_matEq scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalNaturalProducts (multiply_split_nat)
open RationalOrthogonalBasis (positivePivots_congr_matEq positivePivots_zero)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose symmetric_to_matEq_transpose)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h N : PTm n}

theorem natural_sum_scale (T i j m r : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (i+j)) T m r)
      (matAdd (scaleMat (natCode i) T m r) (scaleMat (natCode j) T m r) m r) m r := by
  unfold matEq matEqRow
  ipra_enter [ha,hb] using [subst_scaleMat,subst_natCode,subst_cell,subst_rationalEq,subst_matAdd]
  apply rationalEq_of_eq
  refine (scaleMat_at _ _ _ _ _ _ ha hb).eqTrans ((multiply_split_nat _ _ _).eqTrans ?_)
  exact (add_congr (scaleMat_at _ _ _ _ _ _ ha hb).eqSymm
    (scaleMat_at _ _ _ _ _ _ ha hb).eqSymm).eqTrans (matAdd_at _ _ _ _ _ _ ha hb).eqSymm

theorem scale_symmetric (s : PTm n) (st : Γ ⊢[PRAAx] symmetric T h) :
    Γ ⊢[PRAAx] symmetric (scaleMat s T h h) h :=
  symmetric_of_matEq_transpose (matEq_trans (transpose_scaleMat s T h h)
    (scaleMat_congr_matEq (rationalEq_refl s) (symmetric_to_matEq_transpose st)))

private theorem succ_positive (k : PTm n) (st : Γ ⊢[PRAAx] symmetric T h)
    (pt : Γ ⊢[PRAAx] positivePivots T h) :
    Γ ⊢[PRAAx] positivePivots (scaleMat (natCode (succ k)) T h h) h := by
  ipra_binduct k using [subst_positivePivots,subst_scaleMat,subst_natCode]
  · exact positivePivots_congr_matEq (matEq_symm (scaleMat_one T h h)) pt
  · ipra_step [ih] with [st,pt] using [subst_symmetric,subst_positivePivots]
    ipra_rw [succ_eq_add_one (succ (var 0 : PTm (n+1)))] using [subst_positivePivots,subst_scaleMat,subst_natCode]
    refine positivePivots_congr_matEq (matEq_symm (natural_sum_scale _ _ one _ _)) ?_
    exact positive_add (scale_symmetric _ st) ih (scale_symmetric _ st)
      (positivePivots_congr_matEq (matEq_symm (scaleMat_one _ _ _)) pt)

theorem scale_positive (hn : Γ ⊢[PRAAx] le one N) (st : Γ ⊢[PRAAx] symmetric T h)
    (pt : Γ ⊢[PRAAx] positivePivots T h) :
    Γ ⊢[PRAAx] positivePivots (scaleMat (natCode N) T h h) h := by
  ipra_rw [Common.pos_of_one_le hn] using [subst_positivePivots,subst_scaleMat,subst_natCode]
  exact succ_positive _ st pt

theorem trace_symmetric (g : PTm n) (st : Γ ⊢[PRAAx] symmetric T h) :
    Γ ⊢[PRAAx] symmetric (blockMetric T g h) (g*h) :=
  symmetric_of_matEq_transpose (matEq_trans (transpose_matKron (identityMat g) T g g h h)
    (matKron_congr_matEq (transpose_identityMat g) (symmetric_to_matEq_transpose st)))

private theorem trace_step (g : PTm n) (st : Γ ⊢[PRAAx] symmetric T h)
    (pt : Γ ⊢[PRAAx] positivePivots T h)
    (ih : Γ ⊢[PRAAx] positivePivots (blockMetric T g h) (g*h)) :
    Γ ⊢[PRAAx] positivePivots (blockMetric T (succ g) h) (succ g*h) := by
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  ipra_rw [succ_eq_add_one g,dim] using [subst_positivePivots,subst_blockMetric]
  exact positivePivots_congr_matEq (matEq_symm (trace_split T g h))
    (positive_block (trace_symmetric g st) ih st pt)

theorem trace_positive (g : PTm n) (st : Γ ⊢[PRAAx] symmetric T h)
    (pt : Γ ⊢[PRAAx] positivePivots T h) :
    Γ ⊢[PRAAx] positivePivots (blockMetric T g h) (g*h) := by
  ipra_binduct g using [subst_positivePivots,subst_blockMetric]
  · ipra_rw [zero_mul h] using [subst_positivePivots,subst_blockMetric]
    exact positivePivots_zero _
  · ipra_step [ih] with [st,pt] using [subst_symmetric,subst_positivePivots]
    exact trace_step _ st pt ih

theorem trace_border_positive (g : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h) :
    Γ ⊢[PRAAx] positivePivots
      (blockDiagMat (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h) (g*h+h) :=
  positive_block (trace_symmetric g st) (trace_positive g st pt)
    (scale_symmetric _ st) (scale_positive hn st pt)

#print axioms trace_border_positive

end LeanProofs.IPRA.Analysis.RationalMetricGraph
