import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProductImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexedEarlier

/-! # Divisibility tests on the padded multiplication table

Products inside the reserved interval preserve earlier separated tests
and pass the test for the current kernel. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v C r s P n U V F W : PTm 1}

theorem product_earlier (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (ip : Γ ⊢[PRAAx] integerRect P d one) (hn : Γ ⊢[PRAAx] le one n)
    (sep : Γ ⊢[PRAAx] separates E e d T m P n U V F W)
    (h : Γ ⊢[PRAAx] lt (tableProduct E e d D A T S m C v r) (C*v)) :
    Γ ⊢[PRAAx] Fm.iff (indexTest E e d D P n v (tableProduct E e d D A T S m C v r))
      (indexTest E e d D P n v r) := by
  ipra_rcases product_input h as ⟨hr,fit⟩
  ipra_rw [tableProduct_at S C hr fit] using [subst_indexTest]
  exact index_earlier ord a pair ip hn sep hr fit

theorem product_test (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hs : Γ ⊢[PRAAx] lt s (C*v))
    (eq : Γ ⊢[PRAAx] tableProduct E e d D A T S m C v r ≐ s) :
    Γ ⊢[PRAAx] indexTest E e d D T m v s := by
  have h := lt_congr eq.eqSymm (.eqRefl _) hs
  ipra_rw [eq.eqSymm] using [subst_indexTest]
  exact (product_image ord a pair h).andE₂.andE₂.andE₁

#print axioms product_earlier
#print axioms product_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
