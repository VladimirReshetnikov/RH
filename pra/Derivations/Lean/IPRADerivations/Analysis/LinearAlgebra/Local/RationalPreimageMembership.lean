import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPreimageCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership

/-! # Membership in an integral lattice preimage

The two blocks of the graph give coordinates in the target lattice
from coordinates in the preimage. Graph recovery supplies the converse. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticePreimage

open_ipra
open RationalCosetCode (latticeMem product_of_code_zero code_zero_of_product)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matMul matEq_symm matEq_trans matMul_congr_right matMul_replace_left matMul_assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V B d h X : PTm n}

theorem preimage_mem_iff (iv : Γ ⊢[PRAAx] integerRect V d h)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h)
    (ix : Γ ⊢[PRAAx] integerRect X h one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (basis B V d h) h X)
      (latticeMem B d (matMul V X d h one)) := by
  ipra_rcases spec iv ib pb as ⟨is',ps,iy,eq,_,_⟩
  have iz := integer_mul iv ix
  refine .iffI ?_ ?_
  · ipra_enter [mem] with [ib,pb,hd,ix,is',ps,iy,eq,iz]
    have w := product_of_code_zero is' ps ix mem
    refine code_zero_of_product ib pb hd iz (integer_mul iy w.andE₁) ?_
    exact ipra_chain matEq_trans [matMul_congr_right V d h one w.andE₂,
      matMul_replace_left _ one eq, matMul_assoc B _ _ d d h one]
  · ipra_enter [mem] with [ib,pb,hh,ix,is',ps,iz]
    have w := product_of_code_zero ib pb iz mem
    have r := recover ix w.andE₁ w.andE₂ pb
    exact code_zero_of_product is' ps hh ix r.andE₁ (matEq_symm r.andE₂.andE₁)

#print axioms preimage_mem_iff

end LeanProofs.IPRA.Analysis.RationalLatticePreimage
