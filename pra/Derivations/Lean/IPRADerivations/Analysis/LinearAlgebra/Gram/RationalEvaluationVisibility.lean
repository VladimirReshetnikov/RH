import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationTranslation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockDetection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSectionVisibility

/-! # A nonzero field matrix remains visible after local evaluation

A normalized row gives a section J and a reader H. The projector
JH carries the ambient action into its quotient, so a bound for
HZJ passes back to JHZ. A single invertible block then detects
the normalization of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_scale)
open RationalBlockTriangular (zeroMat)
open RationalDetectingBlock (invBlock)
open RationalEntryExpansion (cleared)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (blockMetric isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k e t h m Z P E u L : PTm n}

theorem projected_bound (hp : Γ ⊢[PRAAx] prime p) (prec : Γ ⊢[PRAAx] le k t)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p t E u h L)
    (iz : Γ ⊢[PRAAx] integralRect p Z (m*h) (m*h)) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h Z)
    (small : Γ ⊢[PRAAx] bound p (rationalEvaluation m h u L Z) m m (ZT.ofNat k)) :
    let D := matMul u L h one h
    Γ ⊢[PRAAx] bound p (matMul (blockMetric D m h) Z (m*h) (m*h) (m*h)) (m*h) (m*h)
      (ZT.ofNat k) := by
  unfold unitBasisEigenrow at row
  ipra_obtain ⟨iu,il,lu,eig⟩ := row
  have h := lowerAt prec (project_section hp alg iu il lu iz mem eig)
  have outer := integral_right hp (integral_left hp (inject_integral m hp iu) small)
    (readRow_integral m hp il)
  refine of_equal hp (matMul_congr_left Z _ _ _ (matEq_symm (inject_readRow _ _ _ _)))
    (transfer hp (of_equal hp ?_ outer) h)
  unfold rationalEvaluation
  ipra_mat_mul

theorem evaluation_visible (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (prec : Γ ⊢[PRAAx] le (e+(e+k)) t)
    (field : Γ ⊢[PRAAx] isRatField E u h) (row : Γ ⊢[PRAAx] unitBasisEigenrow p t E u h L)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (ip : Γ ⊢[PRAAx] cleared p e P (m*h) (m*h)) (iv : Γ ⊢[PRAAx] cleared p e (invBlock P m h) h h) :
    let Z := scaleMat (natCode (pw p e)) P (m*h) (m*h)
    Γ ⊢[PRAAx] neg (bound p (rationalEvaluation m h u L Z) m m (ZT.ofNat (e+(e+k)))) := by
  ipra_enter [small] with [hp,hk,prec,field,row,mem,live,ip,iv]
  have proj := projected_bound hp prec field.andE₁ row ip (isBlockAlgMat_scale _ mem) small
  have d := recover_tensor_factor hp field mem live iv proj
  have kt := le_trans (le_add_left k e) (le_trans (le_add_left _ _) prec)
  have norm := lowerAt kt row.andE₂.andE₂.andE₁
  exact (section_visible hp hk (le_refl one) row.andE₂.andE₁ row.andE₁ norm).impE d

#print axioms projected_bound
#print axioms evaluation_visible

end LeanProofs.IPRA.Analysis.RationalSplitColumn
