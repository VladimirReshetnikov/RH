import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest

/-! # Extract integral quotients by a positive scalar -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border subst_border)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCosetCode (latticeMem factorMatrix subst_factorMatrix witness subst_witness
  product_of_code_zero factor_of_images)
open RationalCoprimeResidue (weight_border)
open RationalIntegralBlocks (integerRect integer_border)
open RationalKernelProduct (scalar_rows)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d m W h Y : PTm n}

def divideVector (Y d m : PTm n) := witness (border m d) d Y (zeroMat d one)
def divideMatrix (W d h m : PTm n) := factorMatrix (border m d) W d h

ipra_subst divideVector [subst_witness,subst_border,subst_zeroMat]
ipra_subst divideMatrix [subst_factorMatrix,subst_border]

theorem divideVector_spec (hm : Γ ⊢[PRAAx] le one m) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hy : Γ ⊢[PRAAx] latticeMem (border m d) d Y) :
    Γ ⊢[PRAAx] integerRect (divideVector Y d m) d one ⋏
      matEq Y (scaleMat (natCode m) (divideVector Y d m) d one) d one := by
  have pos := le_congr (.eqRefl one) (weight_border m d).eqSymm (pw_one_le hm d)
  have f := product_of_code_zero (integer_border m d) pos iy hy
  exact .andI f.andE₁ (matEq_trans f.andE₂ (scalar_rows m _ one d))

open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)

theorem divideMatrix_spec {M : PRAModel} {x : M.V} {d h m W : PTm 1}
    (hm : le one m ∈ theory M x) (hd : le one d ∈ theory M x)
    (iw : integerRect W d h ∈ theory M x)
    (all : ∀ V, integerRect V h one ∈ theory M x →
      latticeMem (border m d) d (matMul W V d h one) ∈ theory M x) :
    integerRect (divideMatrix W d h m) d h ∈ theory M x ∧
      matEq W (scaleMat (natCode m) (divideMatrix W d h m) d h) d h ∈ theory M x := by
  have ib := ipra_fact [hm] => integer_border m d
  have pos := ipra_fact [hm] =>
    le_congr (.eqRefl one) (weight_border m d).eqSymm (pw_one_le hm d)
  have f := factor_of_images ib pos hd iw all
  apply mem_and_iff.mp
  ipra_derive [f]
  exact .andI f.andE₁ (matEq_trans (matEq_symm f.andE₂) (scalar_rows m _ h d))

#print axioms subst_divideVector
#print axioms subst_divideMatrix

#print axioms divideVector_spec
#print axioms divideMatrix_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
