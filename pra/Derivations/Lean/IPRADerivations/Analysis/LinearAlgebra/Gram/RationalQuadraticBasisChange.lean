import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointClearing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticGridReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Changing the outer basis of a quadratic matrix

The scalar change acts on the first tensor factor. The companion
acts on the second. They commute, so an integral multiple of the
transformed matrix can be read directly from its even columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockRank (regular_comm)
open RationalDivision (rationalEq_refl)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDenominator (clear integer_multiple)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (blockMetric isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k r A B t E a : PTm n}

theorem RationalKroneckerProduct.outer_inner (A B m k r : PTm n) :
    let R := matKron A (identityMat k) m r k k
    Γ ⊢[PRAAx] matEq (matMul (blockMetric B m k) R (m*k) (m*k) (r*k))
      (matMul R (blockMetric B r k) (m*k) (r*k) (r*k)) (m*k) (r*k) := by
  intro R
  have l := matEq_trans (matMul_matKron (Γ := Γ) (identityMat m) B A (identityMat k) m m r k k k)
    (matKron_congr_matEq (matMul_id_left A m r) (matMul_id_right B k k))
  have f := matEq_trans (matMul_matKron (Γ := Γ) A (identityMat k) (identityMat r) B m r r k k k)
    (matKron_congr_matEq (matMul_id_right A m r) (matMul_id_left B k k))
  exact matEq_trans l (matEq_symm f)

namespace RationalQuadratic

theorem companion_mul (l : Γ ⊢[PRAAx] respectsCompanion A t m k)
    (rgt : Γ ⊢[PRAAx] respectsCompanion B t k r) :
    Γ ⊢[PRAAx] respectsCompanion (matMul A B (m*two) (k*two) (r*two)) t m r := by
  unfold respectsCompanion at *
  ipra_mat_mul [l,rgt]

theorem companion_scale (s : PTm n) (e : Γ ⊢[PRAAx] respectsCompanion A t m r) :
    Γ ⊢[PRAAx] respectsCompanion (scaleMat s A (m*two) (r*two)) t m r :=
  matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (matEq_trans
    (scaleMat_congr_matEq (rationalEq_refl _) e) (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)))

def outerChange (L A R m : PTm n) :=
  let h := m*two
  let b := fun X => matKron X (identityMat two) m m two two
  matMul (b L) (matMul A (b R) h h h) h h h

ipra_subst outerChange [subst_matMul,RationalKroneckerProduct.subst_matKron,subst_identityMat]

theorem outer_regular (L R : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a (m*two))
    (q : Γ ⊢[PRAAx] inRegAlg E a (m*two) (blockMetric (companion t) m two))
    (f : Γ ⊢[PRAAx] inRegAlg E a (m*two) A) :
    Γ ⊢[PRAAx] respectsCompanion (outerChange L A R m) t m m :=
  companion_mul (RationalKroneckerProduct.outer_inner L (companion t) m two m)
    (companion_mul (regular_comm alg q f) (RationalKroneckerProduct.outer_inner R (companion t) m two m))

theorem read_cleared {c : PTm n} (f : Γ ⊢[PRAAx] respectsCompanion A t m r)
    (dv : Γ ⊢[PRAAx] dvd (clear A (m*two) (r*two)) c) :
    let D := scaleMat (natCode c) A (m*two) (r*two)
    Γ ⊢[PRAAx] actionGrid readMatrix (-ZT.ofNat t) (ZT.ofNat one) D D m r :=
  action_of_integer (companion_scale _ f) (integer_multiple dv)

#print axioms RationalKroneckerProduct.outer_inner
#print axioms companion_mul
#print axioms companion_scale
#print axioms subst_outerChange
#print axioms outer_regular
#print axioms read_cleared

end RationalQuadratic
end LeanProofs.IPRA.Analysis
