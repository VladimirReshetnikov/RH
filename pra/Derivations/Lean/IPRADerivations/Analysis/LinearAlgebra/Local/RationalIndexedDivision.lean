import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowDivision

/-! # Division on consecutive class row indices

Every index that passes the divisibility test comes from a product
within the cutoff. Division also recovers the size of its preimage. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v s : PTm 1}

theorem index_division (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D v v))
    (test : Γ ⊢[PRAAx] indexTest E e d D T m v s) :
    let r := indexPull E e d D T m v s
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏
      le (kernelDegree E A d T m * indexSize E e d D v r) v ⋏
      (indexSize E e d D v s ≐ kernelDegree E A d T m * indexSize E e d D v r) ⋏
      (indexPush E e d D T S m v r ≐ s) := by
  intro r
  ipra_rcases index_entry hs as ⟨on,size,_⟩
  ipra_rcases class_division ord a pair on test as ⟨h,small,eq,undo⟩
  ipra_rcases row_index_at ord h as ⟨hr,src,hi,hk⟩
  have scale := congrMul (.eqRefl (kernelDegree E A d T m)) src
  have hj := ((classRow_iff _ _ _ _ _ _ _).iffMp on).andE₁
  have addr := (kernel_source ord pair hj).andE₂.andE₁
  have inv := (indexPush_at T S m hi hk).eqTrans (index_recover hs addr.eqSymm undo.eqSymm)
  exact ipra_and [hr,le_congr scale.eqSymm (.eqRefl v) small,size.eqTrans (eq.eqTrans scale.eqSymm),inv]

#print axioms index_division

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
