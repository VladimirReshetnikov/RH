import IPRADerivations.Core.Header
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.InductTactics

/-! # The nonpositivity bit of a sum of two signed terms -/

set_option autoImplicit false

namespace LeanProofs.IPRA.IntOrder

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selector_congr {u v : ZT n} (h : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] selector u ≐ selector v :=
  Common.congrEqb ((monus_add_add u.pos u.neg v.neg).eqSymm.eqTrans
    ((congrMonus h (add_comm u.neg v.neg)).eqTrans (monus_add_add v.pos v.neg u.neg)))
    (.eqRefl zero)

theorem selector_one_of_zle {u : ZT n} (h : Γ ⊢[PRAAx] zle u (ZT.natLit 0)) :
    Γ ⊢[PRAAx] selector u ≐ one :=
  eqb_of_eq (le_congr (add_zero u.pos) (zero_add u.neg) h)

/-- If the sign bit changes after adding v, the new bit is that of v. -/
theorem selector_add {u v w : ZT n} (h : Γ ⊢[PRAAx] ZT.eq w (u + v)) :
    Γ ⊢[PRAAx] selector w ≐ selector u ⋎ selector w ≐ selector v := by
  ipra_cases selector_cases v as hv with [h]
  · ipra_cases selector_cases w as hw with [h,hv]
    · exact .orI₂ (hw.eqTrans hv.eqSymm)
    · have s : _ ⊢[PRAAx] zle (u + v) (ZT.natLit 0) :=
        zle_congr (ZT.toZ_eq h) rfl (selector_one hw)
      have hu := zle_trans (zle_add_right (selector_zero hv)) s
      exact .orI₁ (hw.eqTrans (selector_one_of_zle hu).eqSymm)
  · ipra_cases selector_cases u as hu with [h,hv]
    · ipra_cases selector_cases w as hw with [hu,hv]
      · exact .orI₁ (hw.eqTrans hu.eqSymm)
      · exact .orI₂ (hw.eqTrans hv.eqSymm)
    · have s := zle_add (selector_one hu) (selector_one hv)
      have hw : _ ⊢[PRAAx] zle w (ZT.natLit 0) :=
        zle_congr (ZT.toZ_eq h).symm (by simp) s
      exact .orI₁ ((selector_one_of_zle hw).eqTrans hu.eqSymm)

#print axioms selector_congr
#print axioms selector_one_of_zle
#print axioms selector_add

end LeanProofs.IPRA.IntOrder
