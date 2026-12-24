import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeKernel

/-! # Computing a kernel degree in ideal coordinates

Changing to the basis of a full ideal preserves the absolute determinant
of multiplication. The relative index of its kernel is the absolute
determinant of the level basis in these coordinates. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (level_full weight_factor weight_mul)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m : PTm n}

theorem action_weight (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one) :
    Γ ⊢[PRAAx] weight (idealAction E A d T) d ≐ norm E d T := by
  have t := action_data ord a it
  have base := ord.andE₂.andE₁
  have i := integer_mul (integer_regular base it) a.andE₁
  exact Common.mul_cancel_eq (Common.pos_of_one_le a.andE₂.andE₁)
    ((weight_factor a.andE₁ t.andE₁ i t.andE₂).eqTrans (multiplied_weight base a.andE₁ it))

theorem kernel_weight (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐ weight (RationalLevelBasis.basis (idealAction E A d T) d d m) d := by
  have inc := (kernel_data ord a it hm).andE₂.andE₂
  have ind := (subideal_index (kernel_full ord a it hm) a inc).andE₂
  have k := level_full (action_data ord a it).andE₁ hm
  exact Common.mul_cancel_eq (Common.pos_of_one_le a.andE₂.andE₁)
    (ind.eqTrans (weight_mul a.andE₁ k.andE₁).eqSymm)

theorem kernel_divides_power (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd (kernelDegree E A d T m) (pw m d) := by
  have h := (RationalLevelBasis.spec (action_data ord a it).andE₁ hm (le_refl d)).andE₁
  exact dvd_congr_left (kernel_weight ord a it hm).eqSymm (RationalCoprimeKernel.weight_dvd_power h)

#print axioms action_weight
#print axioms kernel_weight
#print axioms kernel_divides_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
