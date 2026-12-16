import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # Projecting level lifts through additional constraints

If T kills the prescribed image, its pullback may be added to the
original constraints. A map agreeing with [P, 0] modulo those rows
therefore takes a level lift to M times the image of its first block. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedLevel

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat matAdd matMul_vcat_left matEq_vcatMat matMul_hcat_vcat
  matMul_zero_left matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalBorderPairing (vcat_zero)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_vcat)
open RationalLevelColumns (lifts level)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D T W X Y Z M G R P L a b e m k p t j : PTm n}

def constraints (A B C D T a b e m k : PTm n) :=
  vcatMat (hcatMat A B a m k) (matMul T (hcatMat C D b m k) e b (m+k)) a e (m+k)

ipra_subst constraints [subst_vcatMat,subst_hcatMat,subst_matMul]

theorem vanishing (src : Γ ⊢[PRAAx] lifts A B C D W X Z a b m k p)
    (tw : Γ ⊢[PRAAx] matEq (matMul T W e b p) (zeroMat e p) e p) :
    Γ ⊢[PRAAx] matEq (matMul (constraints A B C D T a b e m k) (vcatMat X Z m k p)
      (a+e) (m+k) p) (zeroMat (a+e) p) (a+e) p := by
  have bot := matEq_trans (matMul_assoc T (hcatMat C D b m k) (vcatMat X Z m k p) e b (m+k) p)
    (matEq_trans (matMul_congr_right T e b p src.andE₂) tw)
  exact matEq_trans (matMul_vcat_left _ _ _ a e (m+k) p)
    (matEq_trans (matEq_vcatMat src.andE₁ bot) (vcat_zero a e p))

theorem projected (h : Γ ⊢[PRAAx] level A B C D W Y Z a b m k p M)
    (tw : Γ ⊢[PRAAx] matEq (matMul T W e b p) (zeroMat e p) e p)
    (ir : Γ ⊢[PRAAx] integerRect R j (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul G R t j (m+k))
      (matAdd (hcatMat P (zeroMat t k) t m k)
        (matMul L (constraints A B C D T a b e m k) t (a+e) (m+k)) t (m+k)) t (m+k)) :
    let V := vcatMat (scaleMat (natCode M) Y m p) Z m k p
    let U := matMul R V j (m+k) p
    Γ ⊢[PRAAx] integerRect U j p ⋏
      matEq (matMul G U t j p) (scaleMat (natCode M) (matMul P Y t m p) t p) t p := by
  intro V U
  let Q := constraints A B C D T a b e m k
  have vanish := matEq_trans (matMul_assoc L Q V t (a+e) (m+k) p)
    (matEq_trans (matMul_congr_right L t (a+e) p (vanishing h.andE₂.andE₂ tw))
      (matMul_zero_right t (a+e) p L))
  refine .andI (integer_mul ir (integer_vcat (integer_scale M h.andE₁) h.andE₂.andE₁)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc G R V t j (m+k) p)) ?_
  refine matEq_trans (matMul_congr_left V t (m+k) p eq) ?_
  refine matEq_trans (matMul_add_left _ _ V t (m+k) p) ?_
  refine matEq_trans (matAdd_congr_matEq (matMul_hcat_vcat P _ _ Z t m k p) vanish) ?_
  refine matEq_trans (matAdd_zero_right _ t p) ?_
  exact matEq_trans (matAdd_congr_matEq (scaleMat_mul_left _ P Y t m p) (matMul_zero_left t k p Z))
    (matAdd_zero_right _ t p)

#print axioms vanishing
#print axioms projected

end LeanProofs.IPRA.Analysis.RationalProjectedLevel
