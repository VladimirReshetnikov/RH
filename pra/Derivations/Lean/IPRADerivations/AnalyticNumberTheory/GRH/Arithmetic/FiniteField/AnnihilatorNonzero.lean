import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorSieve

/-! No reduction occurs in the partial products. A product
of a nonzero word with a monic cannot vanish at this width. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H j x k : PTm n}

theorem append_factor (h : Γ ⊢[PRAAx] ring p m H)
    (hj : Γ ⊢[PRAAx] le one j) (fit : Γ ⊢[PRAAx] le (size p (succ j)) m)
    (hx : Γ ⊢[PRAAx] member p (size p j) x) :
    Γ ⊢[PRAAx] member p (size p (succ j)) (mul p m H x (binomial p (size p j))) := by
  have hp := positive h
  have s := growth h.andE₁ j
  have hw := le_trans (le_trans s fit) (fits m)
  have u := lt_of_lt_of_le (pred_word_lt hp) (le_base_pw (size_positive h.andE₁ hj))
  have low := lt_of_lt_of_le (pmul_low hp hx.andE₁ (full_lt h.andE₁ u) hw) (pw_le_pw_exp hp s)
  have eq := rmod_low h.andE₁ h.andE₂.andE₂ (fits m) (lt_of_lt_of_le low (pw_le_pw_exp hp fit))
  refine .andI (lt_congr eq.eqSymm (.eqRefl _) low) (.impI (hx.andE₂.wk.impE ?_))
  have room' := le_trans (Common.add_le_add (le_refl (size p j)) (le_succ_self _)) hw
  exact zero_of_mul_monic_lt h.andE₁.wk u.wk hx.andE₁.wk room'.wk
    (lt_congr (Prf.hyp0.eqSymm.eqTrans eq.wk) (.eqRefl _) (zero_lt_pw hp.wk _))

theorem sieve_bound (h : Γ ⊢[PRAAx] ring p m H)
    (fit : Γ ⊢[PRAAx] le (size p (succ k)) m) :
    Γ ⊢[PRAAx] member p (size p (succ k)) (sieve p m H k) := by
  ipra_induct_upto k (⟨trivial,trivial,trivial⟩) using [subst_size,subst_sieve,subst_member]
  · ipra_rw [sieve_zero] using [subst_member]
    exact .andI (lt_of_lt_of_le h.andE₁ (le_base_pw (size_positive h.andE₁ (le_refl one))))
      (.impI (succ_ne_zero' _ .hyp0))
  · ipra_step [ih,hi] with [h,fit] using [subst_ring,subst_size,subst_sieve,subst_member]
    ipra_rw [sieve_next] using [subst_member]
    exact append_factor h (Common.one_le_succ _) (le_trans
      (size_mono h.andE₁ (Order.succ_le_succ hi)) fit) ih

theorem sieve_member (h : Γ ⊢[PRAAx] ring p m H)
    (fit : Γ ⊢[PRAAx] le (size p (succ k)) m) :
    Γ ⊢[PRAAx] member p m (sieve p m H k) :=
  let s := sieve_bound h fit
  .andI (lt_of_lt_of_le s.andE₁ (pw_le_pw_exp (positive h) fit)) s.andE₂

#print axioms append_factor
#print axioms sieve_bound
#print axioms sieve_member

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
