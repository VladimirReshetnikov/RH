import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSourceScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianStableColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Exact Gram matrices of the original columns of a generated span

Reading the original columns at the group identity recovers the input
up to the orthogonal shuffle. In particular a normalized Gaussian
isometry gives a scalar multiple of the identity in the span metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianMatrixEnergy (realified columnGram)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_refl)
open RationalIndependentColumns (gram_product)
open RationalKroneckerProduct (matKron_id)
open RationalLiftChainExchange (metricGram_scale_basis metricGram_congr_matEq)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPermutationMatrix (shuffle shuffle_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem GaussianMatrixEnergy.realified_gram {W N s : PTm n}
    (cols : Γ ⊢[PRAAx] columnGram W N s) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (N*two)) (realified W N s) (N*two) (s*two))
      (identityMat (s*two)) (s*two) (s*two) :=
  matEq_trans (metricGram_congr_matEq (matEq_symm (matKron_id N two)) (matEq_refl _ _ _))
    (matEq_trans cols (matKron_id s two))

namespace RationalProjectedEnergy.Regular.Span

variable (a : Span n) {m W s : PTm n}

theorem generated_gram (X k : PTm n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) (hm : Γ ⊢[PRAAx] le one m) :
    let e := a.generated X m k
    Γ ⊢[PRAAx] matEq (metricGram e.metric e.originalColumns e.target k)
      (metricGram (identityMat (a.N*m)) X (a.N*m) k) k k := by
  intro e
  let V := matMul e.basis e.originalColumns e.rows e.target k
  have read : Γ ⊢[PRAAx] matEq (matMul (shuffle a.N m) V (a.N*m) e.rows k) X (a.N*m) k :=
    matEq_trans (matMul_congr_right _ _ _ _ e.recover) (read_generator X k a.d a.f hq hp hm)
  have gram := gram_product (Γ := Γ) (identityMat (a.N*m)) (shuffle a.N m) V (a.N*m) e.rows k
  have eq := matEq_trans gram (metricGram_congr_matEq (shuffle_gram (a.laws hq hp).andE₁ hm)
    (matEq_refl V e.rows k))
  exact matEq_trans (matEq_symm (gram_product (identityMat e.rows) e.basis e.originalColumns
    e.rows e.target k)) (matEq_trans (matEq_symm eq) (metricGram_congr_matEq (matEq_refl _ _ _) read))

theorem normalized_gram (c : PTm n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (cols : Γ ⊢[PRAAx] columnGram W a.N s) :
    let k := s*two
    let X := realified (normalizedSource c W a.N s) a.N s
    let e := a.generated X two k
    Γ ⊢[PRAAx] matEq (metricGram e.metric e.originalColumns e.target k)
      (scaleMat (multiply c c) (identityMat k) k k) k k := by
  intro k X e
  refine matEq_trans (a.generated_gram X k hq hp Common.one_le_two) ?_
  refine matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (realified_normalized c W a.N s)) ?_
  exact matEq_trans (metricGram_scale_basis _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (GaussianMatrixEnergy.realified_gram cols))

#print axioms GaussianMatrixEnergy.realified_gram
#print axioms generated_gram
#print axioms normalized_gram

end RationalProjectedEnergy.Regular.Span

end LeanProofs.IPRA.Analysis
