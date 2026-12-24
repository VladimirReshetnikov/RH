import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedDivision

/-! # Cancellation and preimages of indexed products

Within the size cutoff, division recovers the input of each product
and supplies a preimage of every row passing the divisibility test. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v r r' s : PTm 1}

private theorem pull_congr (E e d D T m v : PTm 1) (h : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] indexPull E e d D T m v r ≐ indexPull E e d D T m v s := by
  ipra_rw [h] using [subst_indexPull]

theorem index_cancel (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (hr' : Γ ⊢[PRAAx] lt r' (rowTotal E e d D v v))
    (small : Γ ⊢[PRAAx] le (kernelDegree E A d T m * indexSize E e d D v r) v)
    (small' : Γ ⊢[PRAAx] le (kernelDegree E A d T m * indexSize E e d D v r') v)
    (eq : Γ ⊢[PRAAx] indexPush E e d D T S m v r ≐ indexPush E e d D T S m v r') :
    Γ ⊢[PRAAx] r ≐ r' := by
  ipra_rcases index_product ord a pair hr small as ⟨_,_,_,_,back⟩
  ipra_rcases index_product ord a pair hr' small' as ⟨_,_,_,_,back'⟩
  exact back.eqSymm.eqTrans ((pull_congr E e d D T m v eq).eqTrans back')

theorem index_preimage (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hs : Γ ⊢[PRAAx] lt s (rowTotal E e d D v v))
    (test : Γ ⊢[PRAAx] indexTest E e d D T m v s) :
    let r := indexPull E e d D T m v s
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏
      le (kernelDegree E A d T m * indexSize E e d D v r) v ⋏
      (indexPush E e d D T S m v r ≐ s) := by
  intro r
  ipra_rcases index_division ord a pair hs test as ⟨hr,small,_,hit⟩
  exact ipra_and [hr,small,hit]

#print axioms index_cancel
#print axioms index_preimage

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
