import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.CloseExtrema

/-! # Recovering one count from a union of cosets

The error in the total may have a part independent of the index c.
For positive c, that part can be charged once to a single coset. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations.CloseExtrema (close close_trans close_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B J c U V R y : PTm n}

theorem cosets (f : PTm 2)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c) ⟶
      close (Syn.shift J) (inst2 f (var 0) (Syn.shift y)) (Syn.shift V))) :
    Γ ⊢[PRAAx] close (c*J) (ap2 (sumF f) c y) (c*V) := by
  refine .andI (le_congr (.eqRefl _) (mul_add c V J)
    (sum_le_uniform_bound f (.allImpI (by
      simpa only [Syn.shift,PTm.subst_add] using rows.allImpOpen.andE₁)))) ?_
  have low : Γ ⊢[PRAAx] le (c * monus V J) (ap2 (sumF f) c y) :=
    uniform_bound_le_sum f (.allImpI (by
      simpa only [Syn.shift,PTm.subst_monus] using Order.monus_le_of_le_add
        (le_congr (.eqRefl _) (add_comm _ _) rows.allImpOpen.andE₂)))
  ipra_le 𝔞 c * sl (Common.le_add_monus (Γ := Γ) V J) + sl low

theorem subtable (hc : Γ ⊢[PRAAx] le one c)
    (scale : Γ ⊢[PRAAx] close (c*A+B) R (c*U))
    (cosets : Γ ⊢[PRAAx] close (c*J) R (c*V)) :
    Γ ⊢[PRAAx] close (A+B+J) V U := by
  have h := close_trans (close_symm cosets) scale
  refine .andI (Common.mul_cancel_le hc ?_) (Common.mul_cancel_le hc ?_)
  · ipra_le sl h.andE₁ + 𝔞 B * sl hc
  · ipra_le sl h.andE₂ + 𝔞 B * sl hc

#print axioms cosets
#print axioms subtable

end LeanProofs.IPRA.Analysis.LatticeCount
