import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # A Hilbert–Schmidt bound for the image of a vector

On a positive-length input, restrict the map to the line through
the input. The squared Hilbert–Schmidt norm on that line is the
ratio of the two quadratic forms. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_monotone_right)
open RationalArgmin (rationalLE rationalEq rationalLE_congr eq_le transitive)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matMul_zero_right)
open RationalDivision (positive_nonzero multiply_divide_cancel multiply_zero_right
  multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_recode)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector)
open RationalOrderLaws (rationalLE_of_rationalEq_left rationalLE_mul_nonneg)
open RationalOrthogonalBasis (quadForm_pos_or_vecZero vecZero_matEq quadForm_zero_iff_vecZero
  rankOne_projector_trace_eq)
open RationalPositiveDefiniteEquivalence (quadForm_zero_vec)
open RationalPositiveDefiniteInverse (bilinearForm quadForm quadForm_congr_vec quadForm_nonneg)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open private positive_metricGram_1x1 from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open private hsNormSq_right_projector_trace_eq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadForm_gramOp (G H A v M N : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N) :
    let K := matMul (rectMetricAdjoint G H A M N) A N M N
    Γ ⊢[PRAAx] rationalEq (bilinearForm H v (matMul K v N N one) N)
      (quadForm G (matMul A v M N one) M) := by
  have adj := rectMetricAdjoint_pair G H A M N (symmetric_positive_nonzero H N hs hp)
  unfold quadForm bilinearForm
  refine matEq_at ?_ (le_refl one) (le_refl one)
  ipra_mat_mul [adj, transpose_matMul A v M N one]

theorem quadForm_le_hsNormSq (G H A v M N : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul A v M N one) M)
      (multiply (hsNormSq G H A M N) (quadForm H v N)) := by
  ipra_cases quadForm_pos_or_vecZero H v N hs hp as [z,pos] with [gs,gp,hs,hp]
  · have zero := (quadForm_zero_iff_vecZero H v N hs hp).iffMpr z
    have image := matEq_trans (matMul_congr_right A M N one (vecZero_matEq z))
      (matMul_zero_right M N one A)
    apply eq_le
    exact rationalEq_trans (quadForm_congr_vec image) (rationalEq_trans (quadForm_zero_vec G M)
      (rationalEq_of_eq ((multiply_rationalEq_congr (rationalEq_refl _) zero).eqTrans
        (multiply_zero_right _)).eqSymm))
  let R := metricProjector H v N one
  let K := matMul (rectMetricAdjoint G H A M N) A N M N
  have nz := symmetric_positive_nonzero H N hs hp
  have proj := orthProjector_metricProjector H v N one hs (positive_metricGram_1x1 hs pos).andE₂
  have bound := rationalLE_congr (hsNormSq_right_projector_trace_eq G H A R M N nz proj)
    (.eqRefl _) (hsNormSq_right_projector_le G H R A M N gs gp hs hp proj)
  have ratio := rationalLE_of_rationalEq_left (rankOne_projector_trace_eq H v K N hs pos) bound
  refine rationalLE_of_rationalEq_left ?_ (multiply_monotone_right _ _ _ (le_of_lt pos) ratio)
  exact rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel _ _ (positive_nonzero pos)))
    (rationalEq_trans (rationalEq_recode _) (quadForm_gramOp G H A v M N hs hp))

theorem quadForm_image_bound (G H A v M N E B : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (hsNormSq G H A M N) (natCode E))
    (hv : Γ ⊢[PRAAx] rationalLE (quadForm H v N) (natCode B)) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul A v M N one) M) (natCode (E*B)) :=
  transitive (quadForm_le_hsNormSq G H A v M N gs gp hs hp)
    (rationalLE_congr (.eqRefl _) (natCode_multiply E B)
      (rationalLE_mul_nonneg (hsNormSq_nonneg G H A M N gs gp hs hp)
        (quadForm_nonneg H v N hs hp) ha hv))

theorem hs_adjoint_bound (G H A M N E : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G M) (gp : Γ ⊢[PRAAx] positivePivots G M)
    (hs : Γ ⊢[PRAAx] symmetric H N) (hp : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE (hsNormSq G H A M N) (natCode E)) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq H G (rectMetricAdjoint G H A M N) N M) (natCode E) :=
  rationalLE_congr (hsInner_adjoint G H A A M N gs (symmetric_positive_nonzero G M gs gp)
    hs (symmetric_positive_nonzero H N hs hp)) (.eqRefl _) ha

#print axioms quadForm_gramOp
#print axioms quadForm_le_hsNormSq
#print axioms quadForm_image_bound
#print axioms hs_adjoint_bound

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
