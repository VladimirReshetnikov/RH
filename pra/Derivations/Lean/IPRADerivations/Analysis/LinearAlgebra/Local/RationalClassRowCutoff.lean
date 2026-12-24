import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockResize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow

/-! # Changing the cutoff of a class row

The class address and relative size are unchanged. The word in the
new box determines the original word by the same construction. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {Γ : List (Fm PTm 1)} {E e d D v t i k : PTm 1}

theorem class_resize (ord : Γ ⊢[PRAAx] orderData E e d D)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (small : Γ ⊢[PRAAx] le (classSize E e d D v i k) t) :
    let l := resizeWord E e d D (classBasis d D i) v t k
    Γ ⊢[PRAAx] (classRow E e d D t i l ≐ one) ⋏
      (classSize E e d D t i l ≐ classSize E e d D v i k) ⋏
      (resizeWord E e d D (classBasis d D i) t v l ≐ k) := by
  intro l
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp h as ⟨hi,hk⟩
  have a := (class_entry ord hi).andE₂.andE₁
  ipra_rcases resize_spec ord a hk small as ⟨hl,_,size⟩
  exact ipra_and [(classRow_iff E e d D t i l).iffMpr (.andI hi hl), size,
    resize_inverse ord a hk small]

#print axioms class_resize

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
