import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowProduct

/-! # Multiplication on consecutive class row indices

Rank the image row and recover its class, word and size. Pulling
back its class and word then recovers the original rank. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v r : PTm 1}

theorem index_product (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (small : Γ ⊢[PRAAx] le (kernelDegree E A d T m * indexSize E e d D v r) v) :
    let s := indexPush E e d D T S m v r
    Γ ⊢[PRAAx] lt s (rowTotal E e d D v v) ⋏ indexTest E e d D T m v s ⋏
      (indexSize E e d D v s ≐ kernelDegree E A d T m * indexSize E e d D v r) ⋏
      (indexClass E e d D v s ≐ kernelAddress E e d D S m (indexClass E e d D v r)) ⋏
      (indexPull E e d D T m v s ≐ r) := by
  intro s
  ipra_rcases index_entry hr as ⟨h,src,_⟩
  have scale := congrMul (.eqRefl (kernelDegree E A d T m)) src
  have fit := le_congr scale (.eqRefl v) small
  ipra_rcases class_product ord a pair h fit as ⟨on,test,size,undo⟩
  ipra_rcases row_index_at ord on as ⟨hs,tgt,hj,hl⟩
  have hi := ((classRow_iff _ _ _ _ _ _ _).iffMp h).andE₁
  have back := kernel_undo ord pair hi
  have isHit := (indexTest_at T m hj hl).iffMpr test
  have inv := (indexPull_at T m hj hl).eqTrans (index_recover hr back.eqSymm undo.eqSymm)
  exact ipra_and [hs,isHit,tgt.eqTrans (size.eqTrans scale.eqSymm),hj,inv]

#print axioms index_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
