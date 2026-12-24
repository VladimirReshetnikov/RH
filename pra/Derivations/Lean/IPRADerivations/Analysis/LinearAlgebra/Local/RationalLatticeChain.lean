import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership

/-! # Membership through two successive changes of lattice basis

An integral column lies in the lattice of AK exactly when it lies
in A and its coordinates there lie in K. Full rank makes those
coordinates independent of the choice of witness. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A K d X Y : PTm n}

def latticeCoords (A d X : PTm n) := witness A d X (zeroMat d one)

ipra_subst latticeCoords [subst_witness,subst_zeroMat]

theorem chain_full (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (ik : Γ ⊢[PRAAx] integerRect K d d)
    (pk : Γ ⊢[PRAAx] le one (weight K d)) :
    let G := matMul A K d d d
    Γ ⊢[PRAAx] integerRect G d d ⋏ le one (weight G d) :=
  .andI (integer_mul ia ik)
    (le_congr (.eqRefl _) (weight_mul ia ik) (Common.one_le_mul _ _ pa pk))

theorem chain_member (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (ik : Γ ⊢[PRAAx] integerRect K d d)
    (pk : Γ ⊢[PRAAx] le one (weight K d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mem : Γ ⊢[PRAAx] latticeMem (matMul A K d d d) d X) :
    Γ ⊢[PRAAx] latticeMem A d X ⋏ latticeMem K d (latticeCoords A d X) := by
  have g := chain_full ia pa ik pk
  have f := product_of_code_zero g.andE₁ g.andE₂ ix mem
  have eq := matEq_trans f.andE₂ (matMul_assoc A K _ d d d one)
  have mx := code_zero_of_product ia pa hd ix (integer_mul ik f.andE₁) eq
  have h := product_of_code_zero ia pa ix mx
  exact .andI mx (code_zero_of_product ik pk hd h.andE₁ f.andE₁
    (cancel_left pa (matEq_trans (matEq_symm h.andE₂) eq)))

theorem member_of_chain (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (ik : Γ ⊢[PRAAx] integerRect K d d)
    (pk : Γ ⊢[PRAAx] le one (weight K d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (my : Γ ⊢[PRAAx] latticeMem K d Y)
    (eq : Γ ⊢[PRAAx] matEq X (matMul A Y d d one) d one) :
    Γ ⊢[PRAAx] latticeMem (matMul A K d d d) d X := by
  have g := chain_full ia pa ik pk
  have f := product_of_code_zero ik pk iy my
  exact code_zero_of_product g.andE₁ g.andE₂ hd ix f.andE₁
    (ipra_chain matEq_trans [eq, matMul_congr_right A d d one f.andE₂,
      matEq_symm (matMul_assoc A K _ d d d one)])

#print axioms subst_latticeCoords
#print axioms chain_full
#print axioms chain_member
#print axioms member_of_chain

end LeanProofs.IPRA.Analysis.RationalCosetCode
