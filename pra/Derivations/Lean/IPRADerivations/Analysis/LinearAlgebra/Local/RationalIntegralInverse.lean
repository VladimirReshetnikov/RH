import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Integral inverse pairs under composition and direct sum -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat integralRect_blockDiagMat blockDiagMat_mul)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y U V m p q : PTm n}

def inversePair (X Y m : PTm n) :=
  integerMatrix X m ⋏ integerMatrix Y m ⋏ matEq (matMul X Y m m m) (identityMat m) m m

ipra_subst inversePair [subst_integerMatrix,subst_matEq,subst_matMul,subst_identityMat]

theorem identity_pair (m : PTm n) :
    Γ ⊢[PRAAx] inversePair (identityMat m) (identityMat m) m :=
  .andI (integer_identity m) (.andI (integer_identity m) (matMul_id_left _ m m))

theorem flip_pair (h : Γ ⊢[PRAAx] inversePair X Y m) :
    Γ ⊢[PRAAx] inversePair Y X m :=
  .andI h.andE₂.andE₁ (.andI h.andE₁ (right_of_equal_width (.eqRefl _) h.andE₂.andE₂))

theorem product_pair (hX : Γ ⊢[PRAAx] inversePair X Y m) (hU : Γ ⊢[PRAAx] inversePair U V m) :
    Γ ⊢[PRAAx] inversePair (matMul X U m m m) (matMul V Y m m m) m := by
  refine .andI (integer_mul hX.andE₁ hU.andE₁) (.andI (integer_mul hU.andE₂.andE₁ hX.andE₂.andE₁) ?_)
  have cancel := matEq_trans (matEq_symm (matMul_assoc U V Y m m m m))
    (matEq_trans (matMul_congr_left Y m m m hU.andE₂.andE₂) (matMul_id_left Y m m))
  exact matEq_trans (matMul_assoc X U _ m m m m)
    (matEq_trans (matMul_congr_right X m m m cancel) hX.andE₂.andE₂)

theorem integer_block (hx : Γ ⊢[PRAAx] integerMatrix X p) (hu : Γ ⊢[PRAAx] integerMatrix U q) :
    Γ ⊢[PRAAx] integerMatrix (blockDiagMat X U p q) (p+q) := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [hx,hu] using
    [rectTests,subst_blockDiagMat,subst_prime,subst_integralRect,subst_integerMatrix]
  exact integralRect_blockDiagMat _ _ _ _ _ hp (integral_of_integer hp hx) (integral_of_integer hp hu)

theorem block_pair (hX : Γ ⊢[PRAAx] inversePair X Y p) (hU : Γ ⊢[PRAAx] inversePair U V q) :
    Γ ⊢[PRAAx] inversePair (blockDiagMat X U p q) (blockDiagMat Y V p q) (p+q) := by
  refine .andI (integer_block hX.andE₁ hU.andE₁)
    (.andI (integer_block hX.andE₂.andE₁ hU.andE₂.andE₁) ?_)
  exact matEq_trans (blockDiagMat_mul X U Y V p q)
    (matEq_trans (matEq_blockDiagMat hX.andE₂.andE₂ hU.andE₂.andE₂)
      (matEq_symm (matEq_identityMat_blockDiag p q)))

#print axioms identity_pair
#print axioms flip_pair
#print axioms product_pair
#print axioms block_pair

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
