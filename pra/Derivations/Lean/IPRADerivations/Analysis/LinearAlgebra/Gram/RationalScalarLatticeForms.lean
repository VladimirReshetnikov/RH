import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLatticeCoordinates

/-! # Form a balanced rational matrix from regular coefficient blocks -/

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

def pairedBlocks (L W v h : PTm n) :=
  matMul (blockMetric L v h) W (v*h) (v*h) (v*h)

ipra_subst pairedBlocks [subst_matMul,subst_blockMetric]

theorem balanced_blocks
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (pair : Γ ⊢[PRAAx] pairsRegular E J L h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a v v h W) :
    Γ ⊢[PRAAx] balanced (evaluator E v h) J (pairedBlocks L W v h) (v*h) h :=
  respectsRect_mul (respects_pairing (table_dual _ J _ h) pair) (evaluator_action alg block)

theorem balanced_pullback (e : Γ ⊢[PRAAx] scalarRetract K Y U q b h)
    (bal : Γ ⊢[PRAAx] balanced K J W q h)
    (eq : Γ ⊢[PRAAx] matEq A (metricGram W Y q b) b b) :
    Γ ⊢[PRAAx] balanced (restrictAction K U Y q b h) J A b h :=
  respectsRect_congr (respects_gram (table_dual _ J b h) bal (retract_inclusion e)) (matEq_symm eq)

theorem balanced_trace
    (alg : Γ ⊢[PRAAx] isStarAlg E a J h)
    (e : Γ ⊢[PRAAx] scalarRetract (evaluator E v h) Y U (v*h) b h)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a v v h W)
    (eq : Γ ⊢[PRAAx] matEq A
      (metricGram (pairedBlocks (basisTraceGram E J h) W v h) Y (v*h) b) b b) :
    Γ ⊢[PRAAx] balanced (restrictAction (evaluator E v h) U Y (v*h) b h) J A b h :=
  balanced_pullback e (balanced_blocks alg.andE₁ (trace_pairsRegular alg) block) eq

#print axioms balanced_blocks
#print axioms balanced_pullback
#print axioms balanced_trace

end LeanProofs.IPRA.Analysis.RationalSplitColumn
