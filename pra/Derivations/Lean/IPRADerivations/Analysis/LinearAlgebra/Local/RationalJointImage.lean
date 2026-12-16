import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageIntersection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceStack

/-! # Imposing two lattice image conditions on the same columns

Stack the maps and use the direct sum of the two image lattices.
This fixes a single basis in which both inclusions can be measured. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalImageIntersection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_vcat_left matEq_vcatMat
  matMul_zero_left matAdd_zero_left matAdd_zero_right matAdd_congr_matEq)
open RationalCongruenceStack (scale_vcat)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_vcat)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X G H P Q Y Z a b c m k p M : PTm n}

def directSum (P Q b c m k : PTm n) :=
  vcatMat (hcatMat P (zeroMat b k) b m k) (hcatMat (zeroMat c m) Q c m k) b c (m+k)

def joint (V G H P Q a b c m k p M : PTm n) :=
  basis V (vcatMat G H b c a) (directSum P Q b c m k) a (b+c) (m+k) p M

theorem directSum_apply (P Q Y Z b c m k p : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (directSum P Q b c m k) (vcatMat Y Z m k p) (b+c) (m+k) p)
      (vcatMat (matMul P Y b m p) (matMul Q Z c k p) b c p) (b+c) p := by
  refine matEq_trans (matMul_vcat_left _ _ _ b c (m+k) p) (matEq_vcatMat ?_ ?_)
  · refine matEq_trans (matMul_hcat_vcat P _ Y Z b m k p) ?_
    exact matEq_trans (matAdd_congr_matEq (matEq_refl _ b p) (matMul_zero_left b k p Z))
      (matAdd_zero_right _ b p)
  refine matEq_trans (matMul_hcat_vcat _ Q Y Z c m k p) ?_
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_left c m p Y) (matEq_refl _ c p))
    (matAdd_zero_left _ c p)

theorem joint_eq
    (first : Γ ⊢[PRAAx] matEq (matMul G X b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p)
    (second : Γ ⊢[PRAAx] matEq (matMul H X c a p) (scaleMat (natCode M) (matMul Q Z c k p) c p) c p) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat G H b c a) X (b+c) a p)
      (scaleMat (natCode M) (matMul (directSum P Q b c m k) (vcatMat Y Z m k p)
        (b+c) (m+k) p) (b+c) p) (b+c) p := by
  refine matEq_trans (matMul_vcat_left G H X b c a p) (matEq_trans (matEq_vcatMat first second) ?_)
  exact matEq_symm (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
    (directSum_apply P Q Y Z b c m k p)) (scale_vcat _ _ _ b c p))

theorem transport (S r : PTm n)
    (first : Γ ⊢[PRAAx] matEq (matMul G X b a p) (scaleMat (natCode M) (matMul P Y b m p) b p) b p) :
    Γ ⊢[PRAAx] matEq (matMul G (matMul X S a p r) b a r)
      (scaleMat (natCode M) (matMul P (matMul Y S m p r) b m r) b r) b r := by
  refine matEq_trans (matEq_symm (matMul_assoc G X S b a p r)) ?_
  refine matEq_trans (matMul_congr_left S b p r first) ?_
  exact matEq_trans (scaleMat_mul_right _ _ S b p r)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_assoc P Y S b m p r))

#print axioms joint_eq
#print axioms transport

end LeanProofs.IPRA.Analysis.RationalImageIntersection
