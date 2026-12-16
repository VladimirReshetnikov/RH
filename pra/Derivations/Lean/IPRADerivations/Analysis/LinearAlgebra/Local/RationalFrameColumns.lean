import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameTransport

/-! # Block coordinates for lifts in a change of frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFrameTransport

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg matMul_hcat_vcat matNeg_congr_matEq
  matAdd_congr_matEq matAdd_comm)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_vcat integer_neg)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E V U Z C X d a m r p : PTm n}

def family (E V U d a m r : PTm n) := hcatMat U (matMul E V d a r) d m r

def coords (Z C m r p M : PTm n) :=
  vcatMat (matNeg (scaleMat (natCode M) Z m p) m p) C m r p

ipra_subst family [subst_hcatMat,subst_matMul]
ipra_subst coords [subst_vcatMat,subst_matNeg,subst_scaleMat,subst_natCode]

theorem integer_family (ie : Γ ⊢[PRAAx] integerRect E d a)
    (iv : Γ ⊢[PRAAx] integerRect V a r) (iu : Γ ⊢[PRAAx] integerRect U d m) :
    Γ ⊢[PRAAx] integerRect (family E V U d a m r) d (m+r) :=
  integer_hcat iu (integer_mul ie iv)

theorem integer_coords (M : PTm n)
    (iz : Γ ⊢[PRAAx] integerRect Z m p) (ic : Γ ⊢[PRAAx] integerRect C r p) :
    Γ ⊢[PRAAx] integerRect (coords Z C m r p M) (m+r) p :=
  integer_vcat (integer_neg (integer_scale M iz)) ic

theorem columns (E U Z d m M : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul V C a r p) X a p) :
    Γ ⊢[PRAAx] matEq (matMul (family E V U d a m r) (coords Z C m r p M) d (m+r) p)
      (lift E X U Z d a m p M) d p := by
  have right := matEq_trans (matMul_assoc E V C d a r p) (matMul_congr_right E d a p eq)
  have left := matEq_trans (matMul_neg_right U _ d m p)
    (matNeg_congr_matEq (scaleMat_mul_left (Γ := Γ) (natCode M) U Z d m p))
  exact matEq_trans (matMul_hcat_vcat U _ _ C d m r p)
    (matEq_trans (matAdd_congr_matEq left right) (matAdd_comm _ _ d p))

#print axioms integer_family
#print axioms integer_coords
#print axioms columns

end LeanProofs.IPRA.Analysis.RationalFrameTransport
