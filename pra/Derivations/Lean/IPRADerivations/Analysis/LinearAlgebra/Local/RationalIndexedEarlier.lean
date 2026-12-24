import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowEarlier

/-! # Earlier divisibility tests on the ranked table

Multiplication preserves each test separated from the current kernel,
even when the two kernels lie over the same rational prime. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v r P n U V F W : PTm 1}

theorem index_earlier (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (hn : Γ ⊢[PRAAx] le one n)
    (sep : Γ ⊢[PRAAx] separates E e d T m P n U V F W)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (small : Γ ⊢[PRAAx] le (kernelDegree E A d T m * indexSize E e d D v r) v) :
    Γ ⊢[PRAAx] Fm.iff (indexTest E e d D P n v (indexPush E e d D T S m v r))
      (indexTest E e d D P n v r) := by
  ipra_rcases index_entry hr as ⟨h,src,_⟩
  have fit := le_congr (congrMul (.eqRefl _) src) (.eqRefl v) small
  have on := (class_product ord a pair h fit).andE₁
  ipra_rcases row_index_at ord on as ⟨_,_,hj,hl⟩
  exact (indexTest_at P n hj hl).iffTrans (class_earlier ord a pair ip hn sep h fit)

#print axioms index_earlier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
