import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalBorderedColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTailRank

/-! # Clear middle coordinates without changing a matrix image

Kernel columns with prescribed middle coordinates and zero final
coordinates let us replace any input by one supported on the first
and last blocks. The replacement works for rectangular maps. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open RationalBlockMatrices (vcatMat hcatMat subMat)
open RationalBlockTriangular (zeroMat matNeg matMul_hcat_vcat matAdd_congr_matEq
  matMul_zero_right matAdd_zero_right)
open RationalIntegralProjection (factor_of_kernel_tail)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P M A b j k h : PTm n}

def adjusted (A Y j k m : PTm n) :=
  matMul (hcatMat (identityMat j) (matNeg A j k) j j k) Y j (j+k) m

theorem first_columns (P b j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul P (initial j k) b (j+k) j) (subMat P zero zero b j) b j := by
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_hcat_subMat P b j k))
    (matEq_trans (matMul_hcat_vcat _ _ _ _ b j k j) ?_)
  exact matEq_trans (matAdd_congr_matEq (matMul_id_right _ b j)
    (matMul_zero_right b k j _)) (matAdd_zero_right _ b j)

theorem adjust_initial (Y m : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul P (vcatMat A (identityMat k) j k k) b (j+k) k)
      (zeroMat b k) b k) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul (initial j k) (adjusted A Y j k m) (j+k) j m) b (j+k) m)
      (matMul P Y b (j+k) m) b m := by
  refine matEq_trans (matEq_symm (matMul_assoc P (initial j k) _ b (j+k) j m))
    (matEq_trans (matMul_congr_left _ _ _ _ (first_columns P b j k)) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ Y b j (j+k) m))
    (matMul_congr_left Y b (j+k) m (factor_of_kernel_tail ker))

theorem split_input (M Y Z b r h m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul M (vcatMat Y Z r h m) b (r+h) m)
      (RationalBlockTriangular.matAdd (matMul (subMat M zero zero b r) Y b r m)
        (matMul (subMat M zero r b h) Z b h m) b m) b m :=
  matEq_trans (matMul_congr_left _ _ _ _ (matEq_hcat_subMat M b r h))
    (matMul_hcat_vcat _ _ Y Z b r h m)

theorem adjust_middle (Y Z m : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul M (vcatMat (vcatMat A (identityMat k) j k k)
      (zeroMat h k) (j+k) h k) b (j+k+h) k) (zeroMat b k) b k) :
    Γ ⊢[PRAAx] matEq (matMul M (vcatMat
      (matMul (initial j k) (adjusted A Y j k m) (j+k) j m) Z (j+k) h m) b (j+k+h) m)
      (matMul M (vcatMat Y Z (j+k) h m) b (j+k+h) m) b m := by
  have split := matEq_trans (split_input (Γ := Γ) M (vcatMat A (identityMat k) j k k)
      (zeroMat h k) b (j+k) h k)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ b k) (matMul_zero_right b h k _))
      (matAdd_zero_right _ b k))
  have first := adjust_initial Y m (matEq_trans (matEq_symm split) ker)
  exact matEq_trans (split_input M _ Z b (j+k) h m)
    (matEq_trans (matAdd_congr_matEq first (matEq_refl _ b m))
      (matEq_symm (split_input M Y Z b (j+k) h m)))

#print axioms adjust_initial
#print axioms adjust_middle

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
