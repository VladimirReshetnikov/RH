import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedCancellation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPaddedBound

/-! # Products inside the reserved interval

A product inside the interval has occupied input and output. The
padded sizes then agree with the sizes of the two occupied rows.
Cancellation is needed only on this part of the multiplication map. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v C r s : PTm 1}

theorem product_inside (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (cap : Γ ⊢[PRAAx] le (tableFactor e d D) C)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (fit : Γ ⊢[PRAAx] le (kernelDegree E A d T m * indexSize E e d D v r) v) :
    Γ ⊢[PRAAx] lt (tableProduct E e d D A T S m C v r) (C*v) := by
  have hit := (index_product ord a pair hr fit).andE₁
  exact lt_congr (tableProduct_at S C hr fit).eqSymm (.eqRefl _)
    (lt_of_lt_of_le hit (padded_length v ord cap))

theorem product_image (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] lt (tableProduct E e d D A T S m C v r) (C*v)) :
    let y := tableProduct E e d D A T S m C v r
    Γ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏ lt y (rowTotal E e d D v v) ⋏
      indexTest E e d D T m v y ⋏
      (paddedSize E e d D v y ≐ kernelDegree E A d T m * paddedSize E e d D v r) ⋏
      (indexClass E e d D v y ≐ kernelAddress E e d D S m (indexClass E e d D v r)) := by
  ipra_rcases product_input h as ⟨hr,fit⟩
  ipra_rcases index_product ord a pair hr fit as ⟨hy,test,size,label,_⟩
  dsimp only
  ipra_rw [tableProduct_at S C hr fit] using [subst_indexTest,subst_paddedSize,subst_indexClass]
  have scale := congrMul (.eqRefl (kernelDegree E A d T m)) (padded_active hr)
  exact ipra_and [hr,hy,test,(padded_active hy).eqTrans (size.eqTrans scale.eqSymm),label]

theorem product_cancel (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] lt (tableProduct E e d D A T S m C v r) (C*v))
    (eq : Γ ⊢[PRAAx] tableProduct E e d D A T S m C v r ≐ tableProduct E e d D A T S m C v s) :
    Γ ⊢[PRAAx] r ≐ s := by
  ipra_rcases product_input h as ⟨hr,fit⟩
  ipra_rcases product_input (lt_congr eq (.eqRefl _) h) as ⟨hs,fit'⟩
  exact index_cancel ord a pair hr hs fit fit'
    ((tableProduct_at S C hr fit).eqSymm.eqTrans (eq.eqTrans (tableProduct_at S C hs fit')))

#print axioms product_inside
#print axioms product_image
#print axioms product_cancel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
