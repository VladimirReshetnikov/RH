import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderShift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Congruence of a three-block shear to the identity

The correction retains the three off-diagonal blocks and replaces
each diagonal identity by zero. No cancellation of the level is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockPartitions (block_rows)
open RationalBlockTriangular (blockUpperTri subst_blockUpperTri zeroMat subst_zeroMat matNeg subst_matNeg
  matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matEq_hcatMat matEq_vcatMat matMul_zero_right)
open RationalBorderMetric (add_vcat)
open RationalColumnShear (add_hcat)
open RationalIntegralBlocks (integerRect integer_hcat integer_vcat integer_zero integer_neg)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalExceptional (scaleMat_neg)
open RationalLocalInversion (scaleMat scaleMat_eq_mul_left)
open RationalMatrixAlgebra (identityMat matEq matEq_refl matEq_trans matEq_symm)
open RationalSelectedTests (scale_hcat scale_vcat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def delta (D C B p b : PTm n) :=
  blockUpperTri (zeroMat p p) (hcatMat D (matNeg C p p) p b p)
    (blockUpperTri (zeroMat b b) (matNeg B b p) (zeroMat p p) b p) p (b+p)

ipra_subst delta [subst_blockUpperTri,subst_zeroMat,subst_hcatMat,subst_matNeg]

private theorem upper_integral {X Y p q : PTm n}
    (hx : Γ ⊢[PRAAx] integerRect X p q) (hy : Γ ⊢[PRAAx] integerRect Y q q) :
    Γ ⊢[PRAAx] integerRect (blockUpperTri (zeroMat p p) X Y p q) (p+q) (p+q) :=
  integer_vcat (integer_hcat (integer_zero p p) hx) (integer_hcat (integer_zero q p) hy)

private theorem add_scaled_zero (a X p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd X (scaleMat a (zeroMat p q) p q) p q) X p q :=
  matEq_trans (matAdd_congr_matEq (matEq_refl X p q)
    (matEq_trans (scaleMat_eq_mul_left a _ p q) (matMul_zero_right p p q _))) (matAdd_zero_right _ _ _)

/-- Extend a congruence on the lower diagonal block by an upper row. -/
theorem extend_level {a X Y U V p q : PTm n}
    (hx : Γ ⊢[PRAAx] matEq (scaleMat a X p q) U p q)
    (hy : Γ ⊢[PRAAx] matEq (matAdd (identityMat q) (scaleMat a Y q q) q q) V q q) :
    Γ ⊢[PRAAx] matEq (matAdd (identityMat (p+q))
      (scaleMat a (blockUpperTri (zeroMat p p) X Y p q) (p+q) (p+q)) (p+q) (p+q))
      (blockUpperTri (identityMat p) U V p q) (p+q) (p+q) := by
  have rows := matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) p q) (block_rows _ _ p q)
  unfold blockUpperTri
  refine matEq_trans (matAdd_congr_matEq rows (scale_vcat a _ _ p q (p+q)))
    (matEq_trans (add_vcat _ _ _ _ p q (p+q)) (matEq_vcatMat ?_ ?_))
  · refine matEq_trans (matAdd_congr_matEq (matEq_refl _ p (p+q)) (scale_hcat a _ _ p p q))
      (matEq_trans (add_hcat _ _ _ _ p p q) (matEq_hcatMat (add_scaled_zero _ _ _ _) ?_))
    exact matEq_trans (matAdd_zero_left _ _ _) hx
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ q (p+q)) (scale_hcat a _ _ q p q))
    (matEq_trans (add_hcat _ _ _ _ q p q) (matEq_hcatMat (add_scaled_zero _ _ _ _) hy))

theorem level {M D C B p b : PTm n} (id : Γ ⊢[PRAAx] integerRect D p b)
    (ic : Γ ⊢[PRAAx] integerRect C p p) (ib : Γ ⊢[PRAAx] integerRect B b p) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] integerRect (delta D C B p b) q q ⋏
      matEq (shear (scaleMat (natCode M) D p b) (scaleMat (natCode M) C p p)
        (scaleMat (natCode M) B b p) p b)
        (matAdd (identityMat q) (scaleMat (natCode M) (delta D C B p b) q q) q q) q q := by
  refine .andI (upper_integral (integer_hcat id (integer_neg ic))
    (upper_integral (integer_neg ib) (integer_zero p p))) (matEq_symm ?_)
  exact extend_level (matEq_trans (scale_hcat _ _ _ p b p)
    (matEq_hcatMat (matEq_refl _ p b) (scaleMat_neg _ C p p)))
    (extend_level (scaleMat_neg _ B b p) (add_scaled_zero _ _ p p))

#print axioms level

end LeanProofs.IPRA.Analysis.RationalSplitColumn
