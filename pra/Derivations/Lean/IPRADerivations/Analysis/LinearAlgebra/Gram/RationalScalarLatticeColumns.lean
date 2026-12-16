import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLatticeCoordinates

/-! # Read an embedding in free coordinates to prove scalar compatibility -/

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

open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalStarAlgebraTraceForm (isCommRatAlg isStarAlg basisTraceGram subst_basisTraceGram)
variable {a W : PTm n}

def regularRetract (E a Y U v b h : PTm n) :=
  matEq (matMul U Y b (v*h) b) (identityMat b) b b ⋏
  isBlockAlgMat E a v v h (matMul Y U (v*h) b (v*h))

ipra_subst regularRetract [subst_matEq,subst_matMul,subst_identityMat,subst_isBlockAlgMat]

theorem scalar_of_regular (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (coord : Γ ⊢[PRAAx] regularRetract E a Y U v b h) :
    Γ ⊢[PRAAx] scalarRetract (evaluator E v h) Y U (v*h) b h :=
  .andI coord.andE₁ (evaluator_action alg coord.andE₂)

theorem retract_columns (e : Γ ⊢[PRAAx] scalarRetract K Y U q b h)
    (cols : Γ ⊢[PRAAx] respectsRect K L (matMul Y X q b p) q p h) :
    Γ ⊢[PRAAx] respectsRect (restrictAction K U Y q b h) L X b p h := by
  refine respectsRect_congr (respectsRect_mul (retract_projection e) cols) ?_
  exact matEq_trans (matEq_symm (matMul_assoc U Y X b q b p))
    (matEq_trans (matMul_congr_left X b b p e.andE₁) (matMul_id_left X b p))

theorem regular_columns (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (coord : Γ ⊢[PRAAx] regularRetract E a Y U v b h)
    (cols : Γ ⊢[PRAAx] isBlockAlgMat E a v u h (matMul Y X (v*h) b (u*h))) :
    Γ ⊢[PRAAx] respectsRect (restrictAction (evaluator E v h) U Y (v*h) b h)
      (evaluator E u h) X b (u*h) h :=
  retract_columns (scalar_of_regular alg coord) (evaluator_action alg cols)

#print axioms scalar_of_regular
#print axioms regular_columns

end LeanProofs.IPRA.Analysis.RationalSplitColumn
