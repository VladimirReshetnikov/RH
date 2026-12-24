import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelHomothety
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetySize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassIndex

/-! # The class and relative index of a multiplication kernel

Applying the same homothety to both pairs of lattices gives identical
scale factors in the determinant identities. Cancelling them makes
the relative index independent of the chosen representative. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m : PTm n}

def kernelDegree (E A d T m : PTm n) := relativeIndex A (idealKernel E A d T m) d

ipra_subst kernelDegree {k} [subst_relativeIndex,subst_idealKernel]

theorem kernel_degree (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐ kernelDegree E B d T m := by
  have base := ord.andE₂.andE₁
  ipra_rcases homothetyBit_spec base ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit as ⟨iu,lu,_,span⟩
  have ka := kernel_full ord a it hm
  have kb := kernel_full ord b it hm
  have wa := (subideal_index ka a (kernel_data ord a it hm).andE₂.andE₂).andE₂
  have wb := (subideal_index kb b (kernel_data ord b it hm).andE₂.andE₂).andE₂
  have sub := kernel_homothety ord a b it hm iu lu b.andE₂.andE₁ span
  have orig := homothety_weight base a.andE₁ b.andE₁ iu span
  have res := homothety_weight base ka.andE₁ kb.andE₁ iu sub
  have pos := Common.one_le_mul _ _ (pw_one_le b.andE₂.andE₁ d) a.andE₂.andE₁
  apply Common.mul_cancel_eq (Common.pos_of_one_le pos)
  exact ipra_chain [mul_assoc _ _ _, congrMul (.eqRefl _) wa, ← res,
    congrMul (.eqRefl _) wb.eqSymm, ← mul_assoc _ _ _, congrMul orig (.eqRefl _)]

theorem kernel_class (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] classIndex E e d D A ≐ classIndex E e d D B) :
    Γ ⊢[PRAAx] (classIndex E e d D (idealKernel E A d T m) ≐
      classIndex E e d D (idealKernel E B d T m)) ⋏
      (kernelDegree E A d T m ≐ kernelDegree E B d T m) := by
  have h := equivalent_of_classIndex ord a b eq
  exact .andI (classIndex_eq ord (kernel_full ord a it hm) (kernel_full ord b it hm)
    (kernel_equivalent ord a b it hm h)) (kernel_degree ord a b it hm h)

#print axioms subst_kernelDegree
#print axioms kernel_degree
#print axioms kernel_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
