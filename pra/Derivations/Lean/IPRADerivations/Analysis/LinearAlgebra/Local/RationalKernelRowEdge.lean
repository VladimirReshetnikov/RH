import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowMaps
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComplementaryDegrees

/-! # Lattices used by a step between two class rows

Prepare the source, the target and the subideal of the target. The
size multiplier can always be read at a fixed reference ideal A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E e d D A T S R m H I J L v i j k l : PTm n}

theorem row_edge (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hi : Γ ⊢[PRAAx] classBit E e d D i ≐ one) (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let B := classBasis d D i
    let C := classBasis d D j
    let K := idealKernel E C d T m
    Γ ⊢[PRAAx] fullIdeal E B d ⋏ fullIdeal E C d ⋏ fullIdeal E K d ⋏ columnsIn C K d d ⋏
      (kernelDegree E C d T m ≐ kernelDegree E A d T m) := by
  have c := (class_entry ord hj).andE₂.andE₁
  have hm := pair.andE₂.andE₂.andE₂.andE₁
  exact ipra_and [(class_entry ord hi).andE₂.andE₁,c,kernel_full ord c pair.andE₁ hm,
    (kernel_data ord c pair.andE₁ hm).andE₂.andE₂,degree_at_class ord a pair hj]

#print axioms row_edge

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
