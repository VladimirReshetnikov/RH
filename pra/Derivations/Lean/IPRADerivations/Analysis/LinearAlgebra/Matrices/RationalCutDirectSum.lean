import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockShifts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingDeterminants
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComparison

/-! # Put two cut systems on a common direct sum

The blocks may have different dimensions and metrics. A shared shift
coefficient gives the same shift identity on the direct sum. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat blockDiagMat_mul blockDiagMat_commutes
  scaleMat_blockDiagMat blockDiagMat_shift)
open RationalBlockTriangular (matEq_blockDiagMat transpose_blockDiagMat)
open RationalDivision (rationalEq_refl)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {G₁ G₂ A₁ A₂ T₁ T₂ S₁ S₂ e₁ e₂ p q c δ : PTm n}

namespace RationalBlockMatrices

theorem blockDiagMat_idempotent (h : Γ ⊢[PRAAx] idempotent e₁ p)
    (k : Γ ⊢[PRAAx] idempotent e₂ q) :
    Γ ⊢[PRAAx] idempotent (blockDiagMat e₁ e₂ p q) (p+q) :=
  matEq_trans (blockDiagMat_mul _ _ _ _ p q) (matEq_blockDiagMat h k)

theorem transpose_mul_blockDiagMat (A B G H p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (blockDiagMat A B p q) (p+q) (p+q)) (blockDiagMat G H p q)
        (p+q) (p+q) (p+q))
      (blockDiagMat (matMul (transpose A p p) G p p p) (matMul (transpose B q q) H q q q) p q)
      (p+q) (p+q) :=
  matEq_trans (matMul_congr_left (blockDiagMat G H p q) (p+q) (p+q) (p+q)
    (transpose_blockDiagMat A B p q)) (blockDiagMat_mul _ _ G H p q)

#print axioms blockDiagMat_idempotent
#print axioms transpose_mul_blockDiagMat

end RationalBlockMatrices

namespace RationalMetricTraceInequalities

open RationalBlockMatrices (transpose_mul_blockDiagMat)

theorem selfAdjoint_direct_sum (h : Γ ⊢[PRAAx] selfAdjoint G₁ A₁ p)
    (k : Γ ⊢[PRAAx] selfAdjoint G₂ A₂ q) :
    Γ ⊢[PRAAx] selfAdjoint (blockDiagMat G₁ G₂ p q) (blockDiagMat A₁ A₂ p q) (p+q) :=
  ipra_chain matEq_trans with matEq_symm [
    blockDiagMat_mul G₁ G₂ A₁ A₂ p q, matEq_blockDiagMat h k,
    ← transpose_mul_blockDiagMat A₁ A₂ G₁ G₂ p q]

theorem scaledAdjoint_direct_sum (h : Γ ⊢[PRAAx] scaledAdjoint G₁ T₁ S₁ δ p)
    (k : Γ ⊢[PRAAx] scaledAdjoint G₂ T₂ S₂ δ q) :
    Γ ⊢[PRAAx] scaledAdjoint (blockDiagMat G₁ G₂ p q) (blockDiagMat T₁ T₂ p q)
      (blockDiagMat S₁ S₂ p q) δ (p+q) :=
  ipra_chain matEq_trans with matEq_symm [
    blockDiagMat_mul G₁ G₂ S₁ S₂ p q, matEq_blockDiagMat h k,
    ← scaleMat_blockDiagMat δ _ _ p q,
    ← scaleMat_congr_matEq (rationalEq_refl δ) (transpose_mul_blockDiagMat T₁ T₂ G₁ G₂ p q)]

#print axioms selfAdjoint_direct_sum
#print axioms scaledAdjoint_direct_sum

end RationalMetricTraceInequalities

namespace RationalEqualizerTrace

open RationalBlockMatrices (blockDiagMat_idempotent)
open RationalMetricTraceInequalities (selfAdjoint_direct_sum)
open RationalPositiveDefiniteEquivalence (symmetric_blockDiagMat positivePivots_blockDiagMat)

theorem cutSystem_direct_sum (h : Γ ⊢[PRAAx] cutSystem G₁ A₁ T₁ S₁ e₁ c p)
    (k : Γ ⊢[PRAAx] cutSystem G₂ A₂ T₂ S₂ e₂ c q) :
    Γ ⊢[PRAAx] cutSystem (blockDiagMat G₁ G₂ p q) (blockDiagMat A₁ A₂ p q)
      (blockDiagMat T₁ T₂ p q) (blockDiagMat S₁ S₂ p q) (blockDiagMat e₁ e₂ p q) c (p+q) := by
  ipra_obtain ⟨gs,gp,ga,ta,sa,hc,ge,ts⟩ := h
  ipra_obtain ⟨hs,hp,ha,tb,sb,_,he,uv⟩ := k
  refine ipra_and [symmetric_blockDiagMat _ _ _ _ gs hs, positivePivots_blockDiagMat _ _ _ _ gs gp hs hp,
    selfAdjoint_direct_sum ga ha, blockDiagMat_commutes ta tb, blockDiagMat_commutes sa sb,
    hc, blockDiagMat_idempotent ge he, ?_]
  exact ipra_chain matEq_trans [blockDiagMat_mul T₁ T₂ S₁ S₂ p q, matEq_blockDiagMat ts uv,
    blockDiagMat_shift c e₁ e₂ p q]

#print axioms cutSystem_direct_sum

end RationalEqualizerTrace
end LeanProofs.IPRA.Analysis
