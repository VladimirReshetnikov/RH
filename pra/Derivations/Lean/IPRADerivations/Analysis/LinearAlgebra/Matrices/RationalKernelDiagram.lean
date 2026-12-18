import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEuclideanDiagram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelTriangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitIdeal

/-! # The convolution diagram on a two-sided ideal

Take all translates of a rectangular seed matrix and choose a basis
of their span. Its projector is itself a central convolution, so every
squared lift preserves the subspace. No rank assumption on the seeds is
needed. These tests concern the factorization, and do not assert that
any lift is injective on the chosen subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCommutingTriangle

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args)
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes commute_congr flip commute_mul)
open RationalGaussianEmbedding (scalarOne)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalOrthogonalBasis (absorbBasis subst_absorbBasis subst_absorbRank
  absorbCols_kernel_complement positivePivots_zero)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy.Regular (centralKernel subst_centralKernel central subst_central
  kernel_commutes orbit subst_orbit ideal ideal_coefficients)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c e : PTm 2} {q p d f E k : PTm 1}
  {P m x w : PTm n}

theorem central_square {q p d f : PTm n} (c : PTm 2) (z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] central e (total q p d f) (args q p d f) w)
    (model : Γ ⊢[PRAAx] matEq P (centralKernel e (total q p d f) (args q p d f) w)
      (total q p d f) (total q p d f)) :
    let N := total q p d f
    let A := centralKernel c N (args q p d f) z
    Γ ⊢[PRAAx] commutes P (matMul (transpose A N N) A N N N) N := by
  intro N A
  exact flip (commute_congr model (flip (commute_mul
    (kernel_pair c z hq hp he).andE₁ (kernel_commutes c z hq hp he))))

theorem central_stable (c : PTm 2) (m : PTm n)
    (hq : Γ ⊢[PRAAx] le two (readAt q x)) (hp : Γ ⊢[PRAAx] le two (readAt p x))
    (he : Γ ⊢[PRAAx] central e (readAt (total q p d f) x) (readAt (args q p d f) x) w)
    (model : Γ ⊢[PRAAx] matEq P
      (centralKernel e (readAt (total q p d f) x) (readAt (args q p d f) x) w)
      (readAt (total q p d f) x) (readAt (total q p d f) x)) :
    Γ ⊢[PRAAx] stable (kernels c (total q p d f) (args q p d f)) (total q p d f) P m x := by
  unfold stable
  ipra_enter [_hi] with [hq,hp,he,model] using [subst_readAt,subst_central,subst_matEq,
    subst_centralKernel,two]
  simp only [square_at,kernels_at,readAt,subst_total,subst_args] at hq hp he model ⊢
  exact central_square c _ hq hp he model

def kernelDiagram (c : PTm 2) (q p d f E k : PTm 1) :=
  diagram (kernels c (total q p d f) (args q p d f)) (total q p d f) E k

theorem kernel_tests (hq : Γ ⊢[PRAAx] le two (readAt q x)) (hp : Γ ⊢[PRAAx] le two (readAt p x))
    (h : Γ ⊢[PRAAx] classes c (readAt (total q p d f) x) (readAt (args q p d f) x) m x)
    (nz : Γ ⊢[PRAAx] nonzero (determinant
      (metricGram (identityMat (readAt (total q p d f) x)) (readAt E x)
        (readAt (total q p d f) x) (readAt k x)) (readAt k x)))
    (he : Γ ⊢[PRAAx] central e (readAt (total q p d f) x) (readAt (args q p d f) x) w)
    (model : Γ ⊢[PRAAx] matEq (columnProjector (readAt (total q p d f) x) (readAt E x) (readAt k x))
      (centralKernel e (readAt (total q p d f) x) (readAt (args q p d f) x) w)
      (readAt (total q p d f) x) (readAt (total q p d f) x)) :
    Γ ⊢[PRAAx] (kernelDiagram c q p d f E k).tests (readAt k x) (readAt E x) scalarOne m x :=
  tests (kernel_valid hq hp h) nz (central_stable c m hq hp he model)

def idealBasis (S N r u : PTm n) :=
  absorbBasis (identityMat N) zero (orbit S N r u) N zero (r*N*N)

def idealRank (S N r u : PTm n) :=
  selectedRank (identityMat N) (orbit S N r u) N (r*N*N)

ipra_subst idealBasis [subst_absorbBasis,subst_orbit]
ipra_subst idealRank [selectedRank,subst_absorbRank,subst_orbit]

theorem ideal_gram (S N r u : PTm n) :
    Γ ⊢[PRAAx] nonzero (determinant
      (metricGram (identityMat N) (idealBasis S N r u) N (idealRank S N r u))
      (idealRank S N r u)) :=
  symmetric_positive_nonzero _ _ (metricGram_symmetric _ _ _ _ (sym N))
    (absorbCols_kernel_complement _ zero (orbit S N r u) _ zero (r*N*N)
      (sym N) (pivots N) (positivePivots_zero _)).andE₁

def idealDiagram (c : PTm 2) (q p d f S r : PTm 1) :=
  let N := total q p d f
  let u := args q p d f
  kernelDiagram c q p d f (idealBasis S N r u) (idealRank S N r u)

theorem ideal_tests (S r : PTm 1)
    (hq : Γ ⊢[PRAAx] le two (readAt q x)) (hp : Γ ⊢[PRAAx] le two (readAt p x))
    (h : Γ ⊢[PRAAx] classes c (readAt (total q p d f) x) (readAt (args q p d f) x) m x) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] (idealDiagram c q p d f S r).tests (readAt (idealRank S N r u) x)
      (readAt (idealBasis S N r u) x) scalarOne m x := by
  intro N u
  have model := ideal_coefficients (readAt S x) (readAt r x) (readAt d x) (readAt f x) hq hp
  refine kernel_tests (e := RationalMatrixFamilies.rowBody)
    (w := pairT (ideal (readAt S x) (readAt N x) (readAt r x) (readAt u x)) zero) hq hp h ?_ ?_ ?_
  · simp only [readAt,subst_idealBasis,subst_idealRank]
    exact ideal_gram _ _ _ _
  · simpa only [N,u,readAt,subst_total,subst_args] using model.andE₂.andE₁
  · simp only [N,u,readAt,subst_total,subst_args,subst_idealBasis,subst_idealRank]
    exact model.andE₁

#print axioms central_square
#print axioms central_stable
#print axioms kernel_tests
#print axioms ideal_gram
#print axioms ideal_tests

end LeanProofs.IPRA.Analysis.RationalCommutingTriangle
