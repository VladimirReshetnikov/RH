import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUniformKernelDegree

/-! # Complementary indices on independently chosen ideals

The product formula for successive restrictions now holds with
arbitrary full ideals in both slots. In particular the two indices
can be computed in the same basis. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T S R m H I J L : PTm n}

theorem complementary_degrees (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    Γ ⊢[PRAAx] kernelDegree E A d T m * kernelDegree E B d S m ≐ pw m d := by
  have k := kernel_full ord a pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  have h := kernel_degree_uniform ord b k (kernelPair_swap ord.andE₁.andE₁ pair)
  exact (congrMul (.eqRefl _) h).eqTrans (paired_degrees ord a pair)

theorem degree_at_class (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    {j : PTm n} (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    Γ ⊢[PRAAx] kernelDegree E (classBasis d D j) d T m ≐ kernelDegree E A d T m :=
  kernel_degree_uniform ord (class_entry ord hj).andE₂.andE₁ a pair

#print axioms complementary_degrees
#print axioms degree_at_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
