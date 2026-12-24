import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership

/-! # Membership in the kernel lattice of an integral congruence

For K the computed basis, a member X has canonical coordinates w.
The quotient matrix for WK = mQ supplies Y = Qw with WX = mY.
Conversely the kernel retraction recovers coordinates from any
integral solution of this equation. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (basis subst_basis)
open RationalMatrixAlgebra (matMul subst_matMul matEq matEq_symm matEq_trans matMul_congr_right)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W d m X Y : PTm n}

def levelWitness (W d m X : PTm n) :=
  matMul (RationalLevelBasis.quotient W d d m) (witness (basis W d d m) d X (zeroMat d one)) d d one

ipra_subst levelWitness {k} [subst_matMul,RationalLevelBasis.subst_quotient,
  subst_witness,subst_basis,subst_zeroMat]

theorem level_full (iw : Γ ⊢[PRAAx] integerRect W d d) (hm : Γ ⊢[PRAAx] le one m) :
    let K := basis W d d m
    Γ ⊢[PRAAx] integerRect K d d ⋏ le one (weight K d) := by
  have h := RationalLevelBasis.index iw hm (le_refl d)
  exact .andI h.andE₁ h.andE₂.andE₁

theorem level_witness (iw : Γ ⊢[PRAAx] integerRect W d d) (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mem : Γ ⊢[PRAAx] latticeMem (basis W d d m) d X) :
    let Y := levelWitness W d m X
    Γ ⊢[PRAAx] integerRect Y d one ⋏
      matEq (matMul W X d d one) (scaleMat (natCode m) Y d one) d one := by
  have f := level_full iw hm
  have p := product_of_code_zero f.andE₁ f.andE₂ ix mem
  have h := RationalLevelBasis.spec iw hm (le_refl d)
  have g := RationalKernelProduct.generate h.andE₁ h.andE₂ p.andE₁
  exact .andI g.andE₂.andE₁ (matEq_trans (matMul_congr_right W d d one p.andE₂) g.andE₂.andE₂)

theorem level_member (iw : Γ ⊢[PRAAx] integerRect W d d) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq (matMul W X d d one) (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] latticeMem (basis W d d m) d X := by
  have f := level_full iw hm
  have h := RationalLevelBasis.spec iw hm (le_refl d)
  have p := RationalKernelProduct.recover hm h.andE₁ ix iy eq
  exact code_zero_of_product f.andE₁ f.andE₂ hd ix p.andE₁ (matEq_symm p.andE₂)

#print axioms subst_levelWitness
#print axioms level_full
#print axioms level_witness
#print axioms level_member

end LeanProofs.IPRA.Analysis.RationalCosetCode
