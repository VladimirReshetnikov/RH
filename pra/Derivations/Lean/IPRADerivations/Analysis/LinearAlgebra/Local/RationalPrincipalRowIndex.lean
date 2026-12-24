import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowIndex

/-! # The occupied row of a principal ideal

Transport a nonzero integral generator to the chosen representative
of the principal class. Its relative size there equals the original
norm, which is also the size of the resulting table row. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (weight_id)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalOrthogonalBasis (vecZero)

def principalIndex {n : ℕ} (E e d D v X : PTm n) :=
  let I := identityMat d
  let j := classIndex E e d D I
  let B := classBasis d D j
  let Y := receiveMember E e d D I B X
  rowIndex E e d D v j (locate E e d D B v Y)

ipra_subst principalIndex [subst_rowIndex,subst_locate,subst_receiveMember,subst_classBasis,
  subst_classIndex,subst_identityMat]

variable {Γ : List (Fm PTm 1)} {E e d D v X : PTm 1}

theorem principal_block (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (small : Γ ⊢[PRAAx] le (norm E d X) v) :
    let I := identityMat d
    let j := classIndex E e d D I
    let B := classBasis d D j
    let Y := receiveMember E e d D I B X
    let k := locate E e d D B v Y
    Γ ⊢[PRAAx] (classRow E e d D v j k ≐ one) ⋏ (classSize E e d D v j k ≐ norm E d X) ⋏
      samePrincipal E d Y (blockValue e d D B v k) := by
  have a := order_ideal ord
  have mx := order_member ord ix
  ipra_rcases class_list ord a as ⟨_,hj,hit⟩
  have b := (class_entry ord hj).andE₂.andE₁
  have size := (mul_eq_of_left_one (b := relativeSize E (identityMat d) d X)
    (weight_id (Γ := Γ) d)).eqSymm.eqTrans (ideal_relative_exact ord a ix mx)
  ipra_rcases receive_member ord a b hit ix mx lx as ⟨iy,my,ly,scale,_⟩
  have sy := scale.eqTrans size
  ipra_rcases block_find ord b iy my ly (le_congr sy.eqSymm (.eqRefl v) small) as ⟨hk,same,sk⟩
  exact ipra_and [(classRow_iff _ _ _ _ _ _ _).iffMpr (.andI hj hk),sk.eqTrans sy,same]

theorem principal_index (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (small : Γ ⊢[PRAAx] le (norm E d X) v) :
    let r := principalIndex E e d D v X
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏ (indexSize E e d D v r ≐ norm E d X) := by
  ipra_rcases principal_block ord ix lx small as ⟨on,size,_⟩
  ipra_rcases row_index_at ord on as ⟨hr,sr,_,_⟩
  exact .andI hr (sr.eqTrans size)

#print axioms subst_principalIndex
#print axioms principal_block
#print axioms principal_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
