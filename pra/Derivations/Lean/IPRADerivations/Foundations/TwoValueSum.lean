import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.LogicTactics

/-! # Sum a function with two possible values

A separate bit records which value to use. The two values can
coincide and neither needs to be larger than the other. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem bit_value {d w a b : PTm k}
    (row : Γ ⊢[PRAAx] ((d ≐ zero) ⋏ w ≐ a) ⋎ ((d ≐ one) ⋏ w ≐ b)) :
    Γ ⊢[PRAAx] w + d*a ≐ d*b + a := by
  ipra_rcases row as ⟨off,value⟩ | ⟨on,value⟩
  · ipra_rw [off,value]
    ipra_ring
  · ipra_rw [on,value]
    ipra_ring

theorem sum_by_bit (f g : PTm 2) (Q u v a b : PTm k)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      ((inst2 f (var 0) (Syn.shift u) ≐ zero) ⋏ inst2 g (var 0) (Syn.shift v) ≐ Syn.shift a) ⋎
      ((inst2 f (var 0) (Syn.shift u) ≐ one) ⋏ inst2 g (var 0) (Syn.shift v) ≐ Syn.shift b))) :
    let c := ap2 (sumF f) Q u
    Γ ⊢[PRAAx] le c Q ⋏ ap2 (sumF g) Q v ≐ c*b+monus Q c*a := by
  intro c
  have bound : Γ ⊢[PRAAx] le c Q := by
    unfold c
    ipra_sum_lin on Q [hi]
    ipra_rcases rows.allOpen.wk.impE hi as ⟨off,_⟩ | ⟨on,_⟩
    · exact le_congr off.eqSymm (.eqRefl _) (zero_le one)
    · exact le_congr on.eqSymm (.eqRefl _) (le_refl one)
  have balance : Γ ⊢[PRAAx] ap2 (sumF g) Q v + c*a ≐ c*b + Q*a := by
    unfold c
    ipra_sum_lin on Q [hi]
    exact bit_value (rows.allOpen.wk.impE hi)
  exact .andI bound (by ipra_lc natEq balance + 𝔞 a*natEq (eq_add_of_le bound))

#print axioms sum_by_bit

end LeanProofs.IPRA.Foundations
