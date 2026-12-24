import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyComposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyReverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData

/-! # The homothety test is an equivalence on full integral ideals

Use the witnesses returned by the search. Reversal multiplies by the
scaled adjugate, and composition multiplies the two numerators and
denominators. The bounded search finds a witness again in each case. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B C : PTm n}

theorem equivalent_refl (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) :
    Γ ⊢[PRAAx] homothetyBit E e d D A A ≐ one := by
  have alg := ord.andE₁.andE₁.andE₁
  exact equivalent_of_span ord a a (le_refl one)
    (unit_live alg ord.andE₂.andE₂.andE₂.andE₂) (homothety_refl A alg)

theorem equivalent_symm (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (h : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    Γ ⊢[PRAAx] homothetyBit E e d D B A ≐ one := by
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  ipra_rcases homothetyBit_spec base hd a.andE₁ a.andE₂.andE₁ z.andE₁ z.andE₂.andE₁ h as
    ⟨ix,live,_,span⟩
  have pos := norm_nonzero ord.andE₁ live
  have r := homothety_reverse ord.andE₁.andE₁.andE₁ base ord.andE₂.andE₂.andE₁ ix hd z.andE₂.andE₁ pos span
  exact equivalent_of_span ord z a pos r.andE₂.andE₁ r.andE₂.andE₂

theorem equivalent_trans (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (c : Γ ⊢[PRAAx] fullIdeal E C d)
    (h : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (k : Γ ⊢[PRAAx] homothetyBit E e d D B C ≐ one) :
    Γ ⊢[PRAAx] homothetyBit E e d D A C ≐ one := by
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  ipra_rcases homothetyBit_spec base hd a.andE₁ a.andE₂.andE₁ z.andE₁ z.andE₂.andE₁ h as
    ⟨_,lx,_,s⟩
  ipra_rcases homothetyBit_spec base hd z.andE₁ z.andE₂.andE₁ c.andE₁ c.andE₂.andE₁ k as
    ⟨_,ly,_,t⟩
  exact equivalent_of_span ord a c (Common.one_le_mul _ _ z.andE₂.andE₁ c.andE₂.andE₁)
    (product_live ord.andE₁ lx ly) (homothety_trans ord.andE₁.andE₁.andE₁ s t)

#print axioms equivalent_refl
#print axioms equivalent_symm
#print axioms equivalent_trans

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
