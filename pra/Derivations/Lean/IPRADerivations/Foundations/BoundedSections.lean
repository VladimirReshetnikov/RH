import IPRADerivations.Foundations.BoundedInverse

/-! # Counting finite sets by an encoding and a decoding

Bundle the range proof with the inverse identity at each input.
The two directions can have different bounds and parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedInverse

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {M N x y : PTm n}

def sectionInto (f g : PTm 2) (M N x y : PTm n) : Fm PTm n :=
  let j := inst2 f (var 0) (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    lt j (Syn.shift N) ⋏ inst2 g j (Syn.shift y) ≐ var 0)

ipra_subst sectionInto [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem split_section (h : Γ ⊢[PRAAx] sectionInto f g M N x y) :
    Γ ⊢[PRAAx] boundedInto f M N x ⋏ boundedLeftInv f g M x y :=
  .andI (.allI (.impI (h.allOpen.wk.impE .hyp0).andE₁))
    (.allI (.impI (h.allOpen.wk.impE .hyp0).andE₂))

theorem size_of_sections (toN : Γ ⊢[PRAAx] sectionInto f g M N x y)
    (toM : Γ ⊢[PRAAx] sectionInto g f N M y x) : Γ ⊢[PRAAx] M ≐ N :=
  bounded_bijection_card_eq f g M N x y (split_section toN).andE₁ (split_section toM).andE₁
    (split_section toN).andE₂ (split_section toM).andE₂

#print axioms split_section
#print axioms size_of_sections

end LeanProofs.IPRA.Foundations.BoundedInverse
