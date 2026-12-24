import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowIndex

/-! # Locating a row of size one

The chosen representative of the principal class can differ from the
identity lattice. Transport the algebra unit to that representative
before looking up its occupied word. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (identityMat)

variable {Γ : List (Fm PTm 1)} {E e d D v : PTm 1}

def unitIndex (E e d D v : PTm 1) :=
  let I := identityMat d
  let j := classIndex E e d D I
  let B := classBasis d D j
  let Y := receiveMember E e d D I B e
  rowIndex E e d D v j (locate E e d D B v Y)

theorem unit_index (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hv : Γ ⊢[PRAAx] le one v) :
    let r := unitIndex E e d D v
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏ (indexSize E e d D v r ≐ one) ⋏
      (indexClass E e d D v r ≐ classIndex E e d D (identityMat d)) := by
  have a := order_ideal ord
  ipra_rcases class_list ord a as ⟨_,hj,hit⟩
  have b := (class_entry ord hj).andE₂.andE₁
  ipra_rcases order_unit ord as ⟨me,live,size⟩
  ipra_rcases receive_member ord a b hit ord.andE₂.andE₂.andE₁ me live as ⟨iy,my,ly,scale,_⟩
  have sy := scale.eqTrans size
  ipra_rcases block_find ord b iy my ly (le_congr sy.eqSymm (.eqRefl v) hv) as ⟨hk,_,sk⟩
  have on := (classRow_iff _ _ _ _ _ _ _).iffMpr (.andI hj hk)
  ipra_rcases row_index_at ord on as ⟨hr,sr,addr,_⟩
  exact ipra_and [hr,sr.eqTrans (sk.eqTrans sy),addr]

#print axioms unit_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
