import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLevels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseRank

/-! Empty matrix tuples give a regular group of order one on each side.
The multiplicity may be any positive term, including a single class. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SpreadSingular

theorem survivors_zero (p N : PTm n) (h : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] survivors p N zero ≐ one := by
  let z := SpreadKrylov.args p N zero zero
  have e := (partition (Γ := Γ) rejects (volume p N zero) z).eqTrans (pw_zero (base p N))
  exact le_antisymm (le_congr (.eqRefl _) e (le_add_right _ _)) (nonempty _ _ _ h)

#print axioms survivors_zero

end SpreadSingular

namespace SpreadPacketAction.Levels

open SpreadSingular (field survivors_zero)

def trivialCopies (k : PTm n) : Levels n := ⟨two,one,zero,two,one,zero,k⟩

theorem binary_field : Γ ⊢[PRAAx] field two one :=
  .andI (le_refl two) (.andI (le_refl one) TerminalInverseRank.prime_two)

theorem trivial_valid (k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] (trivialCopies k).valid :=
  .andI binary_field (.andI binary_field hk)

theorem trivial_order (k : PTm n) :
    Γ ⊢[PRAAx] (trivialCopies k).order ≐ one := by
  have e := survivors_zero (Γ := Γ) two one binary_field
  exact (congrMul e e).eqTrans (one_mul _)

theorem trivial_classes (k : PTm n) :
    Γ ⊢[PRAAx] (trivialCopies k).classes ≐ k :=
  (congrMul (.eqRefl k) (trivial_order k)).eqTrans (Common.mul_one_right _)

theorem singleton :
    let L := trivialCopies (one : PTm n)
    Γ ⊢[PRAAx] L.valid ⋏ L.order ≐ one ⋏ L.classes ≐ one :=
  .andI (trivial_valid one (le_refl one)) (.andI (trivial_order one) (trivial_classes one))

#print axioms binary_field
#print axioms trivial_valid
#print axioms trivial_order
#print axioms trivial_classes
#print axioms singleton

end SpreadPacketAction.Levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
