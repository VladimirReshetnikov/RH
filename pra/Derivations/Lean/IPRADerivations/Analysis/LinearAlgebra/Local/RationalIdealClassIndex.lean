import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassSearch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealEquivalence

/-! # An exact numerical invariant of ideal classes

Equivalent inputs have the same passing addresses. Conversely, a
shared address provides a common ideal and hence a homothety. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B i j : PTm n}

theorem classIndex_le_of_equivalent (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (h : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    Γ ⊢[PRAAx] le (classIndex E e d D A) (classIndex E e d D B) := by
  have r := (classIndex_spec ord b).andE₂
  exact classIndex_le (.andI r.andE₁
    (equivalent_trans ord a b (fullIdeal_of_entry r.andE₁) h r.andE₂))

theorem classIndex_eq (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (h : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    Γ ⊢[PRAAx] classIndex E e d D A ≐ classIndex E e d D B :=
  le_antisymm (classIndex_le_of_equivalent ord a b h)
    (classIndex_le_of_equivalent ord b a (equivalent_symm ord a b h))

theorem equivalent_of_classIndex (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (eq : Γ ⊢[PRAAx] classIndex E e d D A ≐ classIndex E e d D B) :
    Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one := by
  have r := (classIndex_spec ord a).andE₂
  have s : Γ ⊢[PRAAx] represents E e d D B (classIndex E e d D A) := by
    ipra_rw [eq] using [subst_represents]
    exact (classIndex_spec ord b).andE₂
  have c := fullIdeal_of_entry r.andE₁
  exact equivalent_trans ord a c b r.andE₂ (equivalent_symm ord b c s.andE₂)

theorem classIndex_iff (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d) :
    Γ ⊢[PRAAx] Fm.iff (classIndex E e d D A ≐ classIndex E e d D B)
      (homothetyBit E e d D A B ≐ one) :=
  .andI (.impI (equivalent_of_classIndex ord.wk a.wk b.wk Prf.hyp0))
    (.impI (classIndex_eq ord.wk a.wk b.wk Prf.hyp0))

theorem classIndex_fixed (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) :
    let i := classIndex E e d D A
    Γ ⊢[PRAAx] classIndex E e d D (classBasis d D i) ≐ i := by
  have r := (classIndex_spec ord a).andE₂
  exact (classIndex_eq ord a (fullIdeal_of_entry r.andE₁) r.andE₂).eqSymm

#print axioms classIndex_le_of_equivalent
#print axioms classIndex_eq
#print axioms equivalent_of_classIndex
#print axioms classIndex_iff
#print axioms classIndex_fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
