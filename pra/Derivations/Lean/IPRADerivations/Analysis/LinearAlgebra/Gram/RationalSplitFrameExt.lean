import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameInputs
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # A linear map is determined by the three coordinate inclusions -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockPartitions (block_rows interchange)
open RationalBlockTriangular (zeroMat matEq_vcatMat matEq_hcatMat)
open RationalBorderPairing (hcat_zero vcat_zero)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V p b : PTm n}

private theorem join (p b : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (vcatMat (identityMat p) (zeroMat b p) p b p)
      (vcatMat (zeroMat p b) (identityMat b) p b b) (p+b) p b) (identityMat (p+b)) (p+b) (p+b) :=
  matEq_trans (interchange _ _ _ _ p b p b)
    (matEq_symm (matEq_trans (matEq_identityMat_blockDiag p b) (block_rows _ _ p b)))

theorem frame_identity (p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (hcatMat (headIn p b) (hcatMat (bodyIn p b) (footIn p b) q b p) q p (b+p))
      (identityMat q) q q := by
  have body := matEq_trans (interchange (Γ := Γ) _ _ _ _ p (b+p) b p)
    (matEq_vcatMat (hcat_zero p b p) (join b p))
  exact matEq_trans (matEq_hcatMat (matEq_vcatMat (matEq_refl _ p p) (vcat_zero b p p)) body)
    (join p (b+p))

theorem frame_ext
    (head : Γ ⊢[PRAAx] matEq (matMul U (headIn p b) (p+(b+p)) (p+(b+p)) p)
      (matMul V (headIn p b) (p+(b+p)) (p+(b+p)) p) (p+(b+p)) p)
    (body : Γ ⊢[PRAAx] matEq (matMul U (bodyIn p b) (p+(b+p)) (p+(b+p)) b)
      (matMul V (bodyIn p b) (p+(b+p)) (p+(b+p)) b) (p+(b+p)) b)
    (foot : Γ ⊢[PRAAx] matEq (matMul U (footIn p b) (p+(b+p)) (p+(b+p)) p)
      (matMul V (footIn p b) (p+(b+p)) (p+(b+p)) p) (p+(b+p)) p) :
    Γ ⊢[PRAAx] matEq U V (p+(b+p)) (p+(b+p)) := by
  let q := p+(b+p)
  have split (X : PTm n) := matEq_trans (matEq_symm (matMul_id_right X q q))
    (matEq_trans (matMul_congr_right X q q q (matEq_symm (frame_identity (Γ := Γ) p b)))
      (matMul_hcat_right X _ _ q q p (b+p)))
  refine matEq_trans (split U) (matEq_trans (matEq_hcatMat head ?_) (matEq_symm (split V)))
  exact matEq_trans (matMul_hcat_right U _ _ q q b p)
    (matEq_trans (matEq_hcatMat body foot) (matEq_symm (matMul_hcat_right V _ _ q q b p)))

#print axioms frame_ext

end LeanProofs.IPRA.Analysis.RationalSplitColumn
