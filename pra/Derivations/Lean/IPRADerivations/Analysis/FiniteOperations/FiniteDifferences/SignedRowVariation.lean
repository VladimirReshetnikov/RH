import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.RowVariationBound
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedSelectorAdd

/-! # Sign variation along rows of finite differences

The new j-th difference is the old j-th plus the old (j+1)-st.
Its nonpositivity bit must agree with one of those two bits,
including when their sum is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance
open LeanProofs.IPRA.IntOrder (selector selector_add selector_congr subst_selector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entry (f : ZT 2) (j y : PTm n) : ZT n := ⟨inst2 f.pos j y,inst2 f.neg j y⟩

@[simp] theorem subst_entry {m : ℕ} (σ : Fin n → PTm m) (f : ZT 2) (j y : PTm n) :
    (entry f j y).subst σ = entry f (Syn.subst σ j) (Syn.subst σ y) := by
  simp only [entry,ZT.subst,subst_inst2]

theorem inst2_selector (f : ZT 2) (j y : PTm n) :
    inst2 (selector f) j y = selector (entry f j y) :=
  subst_selector _ _

theorem sign_decrease (f g : ZT 2) (d y : PTm n)
    (last : Γ ⊢[PRAAx] ZT.eq (entry f d y) (entry g d y))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      ZT.eq (entry g (var 0) (Syn.shift y))
        (entry f (var 0) (Syn.shift y) + entry f (succ (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (absd (inst2 (selector f) zero y) (inst2 (selector g) zero y) +
      V (selector g) d y) (V (selector f) d y) := by
  refine decrease _ _ _ _ ?_ (.allImpI ?_)
  · rw [inst2_selector,inst2_selector]
    exact selector_congr last
  · simp only [inst2_selector]
    exact selector_add rows.allImpOpen

#print axioms sign_decrease

end LeanProofs.IPRA.Analysis.RowVariation
