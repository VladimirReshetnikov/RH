import IPRADerivations.Core.IntOrder

/-! # Bounds on signed terms

The two cross sums in a comparison of natural numbers each have a zero
summand. Removing these zeros recovers the original natural comparison.
The substitution rules keep the signed pair visible under binders.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZT

open LeanProofs.ConciseIPRA
open scoped Fm

variable {n m : ℕ} {Γ : List (Fm PTm n)}

theorem ofNat_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] zle (ofNat a) (ofNat b) :=
  le_congr (add_zero a).eqSymm (add_zero b).eqSymm h

theorem le_of_ofNat_le {a b : PTm n} (h : Γ ⊢[PRAAx] zle (ofNat a) (ofNat b)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (add_zero a) (add_zero b) h

theorem subst_zle (σ : Fin n → PTm m) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

theorem subst_mk (σ : Fin n → PTm m) (a b : PTm n) :
    (⟨a, b⟩ : ZT n).subst σ = ⟨Syn.subst σ a, Syn.subst σ b⟩ := rfl

#print axioms ofNat_le
#print axioms le_of_ofNat_le
#print axioms subst_zle
#print axioms subst_mk

end LeanProofs.IPRA.ZT
