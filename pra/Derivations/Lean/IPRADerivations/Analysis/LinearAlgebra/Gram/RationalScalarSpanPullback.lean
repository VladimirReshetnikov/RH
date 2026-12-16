import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarFrameLift

/-! # Pull a spanning equation back from the image of an invertible map -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open OrbitMap (restrictAction subst_restrictAction)
variable {U b p q J : PTm n}

open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_right)

variable {P O D Z t d : PTm n}

private theorem map_product (C p : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul X Z q q t) Y q t) :
    Γ ⊢[PRAAx] matEq (matMul X (matMul Z C q t p) q q p) (matMul Y C q t p) q p :=
  matEq_trans (matEq_symm (matMul_assoc X Z C q q t p)) (matMul_congr_left C q t p eq)

theorem pullback_span (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (src : Γ ⊢[PRAAx] matEq (matMul X Z q q t) Y q t)
    (pad : Γ ⊢[PRAAx] matEq (matMul X P q q d) O q d)
    (span : Γ ⊢[PRAAx] matEq (matAdd (matMul Y C q t p) (matMul O D q d p) q p)
      (matMul X A q q p) q p) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul Z C q t p) (matMul P D q d p) q p) A q p :=
  cancel_nonsingular nz (matEq_trans (matMul_add_right X _ _ q q p)
    (matEq_trans (matAdd_congr_matEq (map_product C p src) (map_product D p pad)) span))

theorem pullback_scalar_span (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (src : Γ ⊢[PRAAx] matEq Y (matMul X Z q q t) q t)
    (pad : Γ ⊢[PRAAx] matEq (matMul X P q q d) O q d)
    (span : Γ ⊢[PRAAx] matEq (matAdd (matMul (extend K Y q q t h) C q (t*h) p)
      (matMul O D q d p) q p) (matMul X A q q p) q p) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (extend (transportedAction K X q h) Z q q t h)
      C q (t*h) p) (matMul P D q d p) q p) A q p :=
  pullback_span nz (matEq_trans (extend_intertwine Z t (transport_respects K h nz))
    (extend_congr K q h (matEq_symm src))) pad span

#print axioms pullback_span
#print axioms pullback_scalar_span

end LeanProofs.IPRA.Analysis.RationalSplitColumn
