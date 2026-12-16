import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Transporting column length bounds

Pull the metric back through a rectangular map. A scalar multiple
of the source form scales each squared length by the same factor.
A subsequent orthogonal projection can only decrease that length. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
open RationalLocalOptimalCarry (transpose_matMul)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_mul_left scaleMat_mul_right)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm quadForm_nonneg)
open RationalOrthogonalBasis (colVec subst_colVec rationalLE_of_rationalEq
  rationalLE_of_rationalEq_left)
open RationalArgmin (rationalEq rationalLE subst_rationalLE reflexive transitive)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode add_zero_right)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalLocalDefect (matMul_subMat_cols)
open private nonneg_num_of_rationalLE_zero from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open private quadForm_congr_vec add_one_eq_succ from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_product (G A V L m k : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul A V L m k) L k)
      (metricGram (metricGram G A L m) V m k) k k := by
  let X := transpose V m k
  let Y := transpose A L m
  let R := matMul Y G m L L
  have a := matEq_trans (matMul_congr_left G k L L (transpose_matMul (Γ := Γ) A V L m k))
    (matMul_assoc X Y G k m L L)
  exact matEq_trans (matMul_congr_left _ k L k a)
    (matEq_trans (matEq_symm (matMul_assoc (matMul X R k m L) A V k L m k))
      (matMul_congr_left V k m k (matMul_assoc X R A k m L m)))

theorem column_mul (A W L m k j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] matEq (matMul A (colVec W m j) L m one)
      (colVec (matMul A W L m k) L j) L one :=
  matMul_subMat_cols A W L m j one k (le_congr (add_one_eq_succ j).eqSymm (.eqRefl _) hj)

theorem scaled_length (G A H s v L m : PTm n)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G A L m) (scaleMat s H m m) m m) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul A v L m one) L)
      (multiply s (quadForm H v m)) := by
  let X := transpose v m one
  let Y := matMul X H one m m
  have a := matEq_trans (matMul_congr_right X one m m sim) (scaleMat_mul_left s X H one m m)
  have b := matEq_trans (matMul_congr_left v one m one a) (scaleMat_mul_right s Y v one m one)
  have eq := matEq_trans (gram_product (Γ := Γ) G A v L m one) b
  have pos : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (matEq_at eq pos pos) (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ pos pos))

theorem scaled_cap (G A H W s a L m k : PTm n)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G A L m) (scaleMat s H m m) m m)
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero s)
    (cap : Γ ⊢[PRAAx] columnCap H W m k a) :
    Γ ⊢[PRAAx] columnCap G (matMul A W L m k) L k (multiply s a) := by
  unfold columnCap
  ipra_enter [hj] with [sim,pos,cap] using [subst_matEq,subst_metricGram,subst_scaleMat,
    subst_rationalLE,subst_columnCap,subst_colVec,subst_quadForm,subst_matMul,subst_multiply]
  ipra_scope j sh Δ shifting [G,A,H,W,s,a,L,m,k]
  have mul := column_mul A' W' L' m' k' j hj
  have eq := scaled_length _ _ _ _ (colVec W' m' j) _ _ sim
  exact rationalLE_of_rationalEq_left (rationalEq_trans (rationalEq_symm eq)
    (quadForm_congr_vec mul)) (multiply_monotone _ _ _
      (nonneg_num_of_rationalLE_zero pos) (column_cap_at cap hj))

theorem projected_length (G V v L r : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V L r) r)) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul (metricProjector G V L r) v L L one) L)
      (quadForm G v L) := by
  let u := matMul (metricProjector G V L r) v L L one
  let w := matMul (metricComplementProjector G V L r) v L L one
  have leq := add_monotone _ _ _ _ (reflexive (quadForm G u L)) (quadForm_nonneg G w L sym piv)
  exact rationalLE_of_rationalEq
    (rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _))
    (rationalEq_symm (metricProjector_pythagoras G V v L r sym nz)) leq

theorem projected_cap (G V W a L r k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V L r) r))
    (cap : Γ ⊢[PRAAx] columnCap G W L k a) :
    Γ ⊢[PRAAx] columnCap G (matMul (metricProjector G V L r) W L L k) L k a := by
  unfold columnCap
  ipra_enter [hj] with [sym,piv,nz,cap] using [subst_symmetric,subst_positivePivots,
    subst_nonzero,subst_determinant,subst_metricGram,subst_metricProjector,subst_columnCap,
    subst_matMul,subst_colVec,subst_quadForm,subst_rationalLE]
  ipra_scope j sh Δ shifting [G,V,W,L,r,k]
  have mul := column_mul (metricProjector G' V' L' r') W' L' L' k' j hj
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec mul)
    (transitive (projected_length _ _ _ _ _ sym piv nz) (column_cap_at cap hj))

#print axioms projected_cap
#print axioms scaled_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
