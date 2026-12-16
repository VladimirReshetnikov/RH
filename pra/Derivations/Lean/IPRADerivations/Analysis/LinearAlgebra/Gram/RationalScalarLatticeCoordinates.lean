import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarLocalMoves

/-! # Transport a scalar action to a retract in rational coordinates -/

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

/-- Y embeds the new coordinates, and U is a left inverse on them. -/
def scalarRetract (K Y U q b h : PTm n) :=
  matEq (matMul U Y b q b) (identityMat b) b b ⋏
    respects K K (matMul Y U q b q) q h

ipra_subst scalarRetract [subst_matEq,subst_matMul,subst_identityMat,subst_respects]

private theorem retract_product (sec : Γ ⊢[PRAAx] matEq (matMul U Y b q b) (identityMat b) b b)
    (V p : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul U (matMul Y V q b p) b q p) V b p :=
  matEq_trans (matEq_symm (matMul_assoc U Y V b q b p))
    (matEq_trans (matMul_congr_left V b b p sec) (matMul_id_left V b p))

theorem retract_inclusion (ok : Γ ⊢[PRAAx] scalarRetract K Y U q b h) :
    Γ ⊢[PRAAx] respectsRect K (restrictAction K U Y q b h) Y q b h := by
  have fix := matEq_trans (matMul_assoc (Γ := Γ) Y U Y q b q b)
    (matEq_trans (matMul_congr_right Y q b b ok.andE₁) (matMul_id_right Y q b))
  exact matEq_trans (matEq_symm (matMul_assoc Y U _ q b q (b*h)))
    (matEq_trans (extend_intertwine Y b ok.andE₂) (extend_congr K q h fix))

theorem retract_projection (ok : Γ ⊢[PRAAx] scalarRetract K Y U q b h) :
    Γ ⊢[PRAAx] respectsRect (restrictAction K U Y q b h) K U b q h := by
  let P := matMul Y U q b q
  have fix := retract_product ok.andE₁ U q
  refine matEq_symm (matEq_trans (matMul_assoc U _ _ b q (b*h) (q*h)) ?_)
  exact matEq_trans (matMul_congr_right U b q (q*h)
    (matEq_trans (extend_product K Y U q q b q h) (matEq_symm ok.andE₂)))
    (matEq_trans (matEq_symm (matMul_assoc U P K b q q (q*h)))
      (matMul_congr_left K b q (q*h) fix))

#print axioms retract_inclusion
#print axioms retract_projection

end LeanProofs.IPRA.Analysis.RationalSplitColumn
