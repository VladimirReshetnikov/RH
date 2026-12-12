import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.FixedList

/-! The words fixed by the p-power map are exactly the
constant words. Any extra nonzero fixed point would collide
with a constant among the p−1 slots for roots of unity. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x i j : PTm n}

theorem early_lt (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i (pred p)) :
    Γ ⊢[PRAAx] lt (succ i) p :=
  lt_congr (.eqRefl _) (Common.pos_of_one_le (pos h)).eqSymm (Order.succ_le_succ hi)

theorem early_mem (h : Γ ⊢[PRAAx] valid p d H) (hi : Γ ⊢[PRAAx] lt i (pred p)) :
    Γ ⊢[PRAAx] member p d (succ i) :=
  .andI (lt_of_lt_of_le (early_lt h hi) (le_base_pw h.andE₂.andE₁)) (.impI (succ_ne_zero' _ .hyp0))

theorem fixed_collision (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x)
    (e : Γ ⊢[PRAAx] power p d H x p ≐ x)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] le j (pred p))
    (same : Γ ⊢[PRAAx] inst2 fixedList i (args p d H x) ≐ inst2 fixedList j (args p d H x)) :
    Γ ⊢[PRAAx] lt x p := by
  have hi := lt_of_lt_of_le ij hj
  have a := early_mem h hi
  have u := root_of_fixed h a (scalar_fixed h (early_lt h hi))
  ipra_rw [fixed_list_at,fixed_list_at,extra_early x hi] at same using [subst_rootIndex]
  ipra_cases (lt_or_eq_of_le hj) as [before,last] with [h,hx,e,a,u,same,ij,hi]
  · ipra_rw [extra_early x before] at same using [subst_rootIndex]
    have b := early_mem h before
    have v := root_of_fixed h b (scalar_fixed h (early_lt h before))
    have z := root_index_injective h (pred_pos h) a b u v same
    exact .botE _ ((Common.ne_of_lt ij).impE (succ_inj z))
  · ipra_rw [last,extra_last] at same using [subst_extra,subst_rootIndex]
    have z := root_index_injective h (pred_pos h) a hx u (root_of_fixed h hx e) same
    exact lt_congr z (.eqRefl _) (early_lt h hi)

theorem constant_of_fixed (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (e : Γ ⊢[PRAAx] power p d H x p ≐ x) : Γ ⊢[PRAAx] lt x p := by
  ipra_cases (eq_or_ne x zero) as [z,nz] with [h,hx,e]
  · exact lt_congr z.eqSymm (.eqRefl _) (pos h)
  ipra_obtain ⟨ij,hj,same⟩ := Pigeonhole.pigeonhole (list_bound h x)
  exact fixed_collision h (.andI hx nz) e ij hj same

theorem fixed_iff_constant (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] (power p d H x p ≐ x ⟶ lt x p) ⋏ (lt x p ⟶ power p d H x p ≐ x) :=
  .andI (.impI (constant_of_fixed h.wk hx.wk .hyp0)) (.impI (scalar_fixed h.wk .hyp0))

#print axioms fixed_collision
#print axioms constant_of_fixed
#print axioms fixed_iff_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
