import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelInputs

/-! # Reading a metric projection through the integral quotient

Write K for a saturated target basis and U, J for the integral quotient
map and its section. On ker B the values of U after projection are
unchanged. Conversely J U K belongs to ker B and projects to K. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (metric_right right_of_equal_width)
open RationalIntegralSplitting (head nullity construct recover head_full head_zero
  saturated_columns saturated_zero)
open RationalLiftCompression (full_of_gram)
open RationalLocalClearing (projectedTarget span_coordinates)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan subst_rowBasisSpan row_basis_full
  width_le)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricGram metricProjector_mul_V)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V B m k b X t : PTm n}

def test (p H V B m k b : PTm n) :=
  matMul (rows H V B m k b) (rowBasisSpan p V m k) (width H V B m k b) m k

ipra_subst test [subst_matMul,subst_rows,subst_rowBasisSpan,subst_width]

theorem on_target (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    let K := rowBasisSpan p V m k
    Γ ⊢[PRAAx] matEq (matMul (metricProjector H V m k) K m m k) K m k ⋏
      matEq (matMul (rowBasisCoord p V m k) K k m k) (identityMat k) k k := by
  let Z := leftInverse (rowBasis p V m k) k k
  have e := saturated_columns hp (full_of_gram nz)
  have f := right_of_equal_width (.eqRefl _) (left_inverse _ _ _ (row_basis_full hp (full_of_gram nz)))
  have eq := matEq_trans (matMul_congr_left Z m k k (metricProjector_mul_V _ _ _ _ nz)) e
  exact .andI (matEq_trans (matMul_congr_right _ m m k (matEq_symm e))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) eq))
    (matEq_trans (matMul_congr_right _ k m k (matEq_symm e))
      (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) f))

theorem lift_target (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k) :
    let W := matMul (lift H V B m k b) (test p H V B m k b) m (width H V B m k b) k
    Γ ⊢[PRAAx] matEq (matMul B W b m k) (zeroMat b k) b k ⋏
      matEq (matMul (metricProjector H V m k) W m m k) (rowBasisSpan p V m k) m k := by
  let K := rowBasisSpan p V m k
  have f := factor (Γ := Γ) H V B m k b
  have e := matEq_symm (matMul_assoc (Γ := Γ) (lift H V B m k b) (rows H V B m k b) K
    m (width H V B m k b) m k)
  exact .andI (matEq_trans (matMul_congr_right B b m k e) (matEq_trans
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matEq_trans (matMul_congr_left K b m k f.andE₁)
      (saturated_zero hp (full_of_gram nz) bv)))) (matEq_trans (matMul_congr_right _ m m k e)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left K m m k f.andE₂) (on_target hp nz).andE₁)))

theorem on_source (H V k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (bx : Γ ⊢[PRAAx] matEq (matMul B X b m t) (zeroMat b t) b t) :
    let F := head B b m
    let d := nullity B b m
    let A := projectedTarget p H V F m k d
    Γ ⊢[PRAAx] matEq (matMul A (matMul (rowBasisCoord p F m d) X d m t) k d t)
      (matMul (rowBasisCoord p V m k) (matMul (metricProjector H V m k) X m m t) k m t) k t := by
  have back := span_coordinates hp (width_le (head_full B b m)) (recover (construct _ _ _) bx)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ k m t
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ m m t (matEq_symm back))))

theorem through_test (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k) :
    let F := head B b m
    let d := nullity B b m
    let A := projectedTarget p H V F m k d
    let q := width H V B m k b
    Γ ⊢[PRAAx] matEq (matMul (test p H V B m k b) A q k d)
      (matMul (rows H V B m k b) (rowBasisSpan p F m d) q m d) q d := by
  let F := head B b m
  let d := nullity B b m
  let S := rowBasisSpan p F m d
  have span := matEq_trans (matEq_symm (matMul_assoc _ _ S m k m d))
    (matMul_congr_left S m m d (metric_right (Γ := Γ) H V m k))
  have back := span_coordinates hp (width_le (full_of_gram nz)) span
  have z := saturated_zero hp (head_full B b m) (head_zero B b m)
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm back)) (unchanged nz bv z))

#print axioms on_target
#print axioms lift_target
#print axioms on_source
#print axioms through_test

end LeanProofs.IPRA.Analysis.RationalProjectedQuotient
