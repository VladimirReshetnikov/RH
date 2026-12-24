import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerDegree

/-! # Transfer the stabilizer test to the bounded class list

The index of the multiplication kernel is unchanged under
homothety. Its index-one test therefore depends only on the
class, even before imposing local maximality. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X j : PTm n}

theorem stabilizer_transfer (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] fullIdeal E B d) (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    Γ ⊢[PRAAx] Fm.iff (stabilizes E A d T m) (stabilizes E B d T m) := by
  have eq := kernel_degree ord a b it hm hit
  refine (stabilizer_degree ord a it hm).iffTrans
    (.iffTrans ?_ (stabilizer_degree ord b it hm).iffSymm)
  exact .iffI (.impI (eq.wk.eqSymm.eqTrans Prf.hyp0)) (.impI (eq.wk.eqTrans Prf.hyp0))

theorem stabilizer_class (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    let B := classBasis d D (classIndex E e d D A)
    Γ ⊢[PRAAx] Fm.iff (stabilizes E A d T m) (stabilizes E B d T m) := by
  ipra_rcases class_list ord a as ⟨_,on,hit⟩
  exact stabilizer_transfer ord a it hm (class_entry ord on).andE₂.andE₁ hit

#print axioms stabilizer_transfer
#print axioms stabilizer_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
