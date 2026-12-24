import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealCriterion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Multiplication kernels on subideals

Restricting the congruence TX = mY to a smaller ideal requires both
X and the quotient Y to belong to it. Positivity of m makes this
test independent of which ideal was used to compute the quotient. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem latticeMem_congr)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq_symm matEq_trans)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e d D A B T m S n X : PTm k}

theorem kernel_mono (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (inc : Γ ⊢[PRAAx] columnsIn A B d d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E B d T m) d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X := by
  ipra_rcases kernel_image ord b it hm ix mx as ⟨hx,iy,hy,eq⟩
  exact kernel_member ord a it hm ix (subideal_member ord b a inc ix hx).andE₁
    iy (subideal_member ord b a inc iy hy).andE₁ eq

theorem kernel_intersection (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (hn : Γ ⊢[PRAAx] le one n)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X)
    (hx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d S n) d X)
    (hy : Γ ⊢[PRAAx] latticeMem (idealKernel E A d S n) d (kernelValue E A d T m X)) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d S n) d T m) d X := by
  ipra_rcases kernel_image ord a it hm ix mx as ⟨_,iy,_,eq⟩
  exact kernel_member ord (kernel_full ord a is' hn) it hm ix hx iy hy eq

theorem kernel_value_subideal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (inc : Γ ⊢[PRAAx] columnsIn A B d d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E B d T m) d X) :
    Γ ⊢[PRAAx] latticeMem B d (kernelValue E A d T m X) := by
  have ma := kernel_mono ord a b inc it hm ix mx
  ipra_rcases kernel_image ord b it hm ix mx as ⟨_,iy,hy,ey⟩
  ipra_rcases kernel_image ord a it hm ix ma as ⟨_,iz,_,ez⟩
  exact latticeMem_congr b.andE₁ b.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ iy iz
    (cancel_scale hm (matEq_trans (matEq_symm ey) ez)) hy

#print axioms kernel_mono
#print axioms kernel_intersection
#print axioms kernel_value_subideal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
