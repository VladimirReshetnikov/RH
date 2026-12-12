import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorNormalize

/-! The chosen monic has positive degree e at most m. No
nonzero word of degree below e can kill any nonzero element
of the same principal ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def least (p m H A e W b : PTm n) :=
  let c := mul p m H A b
  ring p m H ⋏ le one e ⋏ le e m ⋏ lt W (pw p e) ⋏ le (pw p e) (first p m H A) ⋏
    lt b (pw p m) ⋏ neg (c ≐ zero) ⋏ mul p m H (fullWord p e W) c ≐ zero

ipra_subst least [subst_fullWord,subst_mul]

variable {p m H A e W b : PTm n}

theorem degree_pos (h : Γ ⊢[PRAAx] ring p m H) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ha : Γ ⊢[PRAAx] member p m A) :
    Γ ⊢[PRAAx] le one (degree p m H A) := by
  have t := normalized h hp ha
  have nz := (chosen h ha).andE₂.andE₂.andE₁
  ipra_cases (zero_or_succ (degree p m H A)) as [z,s] with [h,t,nz]
  · have u : _ ⊢[PRAAx] fullWord p (degree p m H A) (lowerWord p m H A) ≐ one :=
      fullWord_rem_at_zero_degree z
    ipra_rw [u] at t using [subst_mul]
    exact .botE _ (nz.impE ((act_one h (act_lt h _ _)).eqSymm.eqTrans t))
  · exact Order.zero_lt_of_eq_succ s

theorem least_spec (h : Γ ⊢[PRAAx] ring p m H) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ha : Γ ⊢[PRAAx] member p m A) :
    Γ ⊢[PRAAx] least p m H A (degree p m H A) (lowerWord p m H A) (factor p m H A) := by
  ipra_obtain ⟨f,hb,nz,_⟩ := chosen h ha
  have gap := ne_zero_gap (positive h) f.andE₁ f.andE₂
  exact .andI h (.andI (degree_pos h hp ha) (.andI (Order.le_of_lt_succ (deg_lt gap))
    (.andI (rem_pw_lt (positive h)) (.andI (floor_bound h ha)
      (.andI hb (.andI nz (normalized h hp ha)))))))

theorem short_zero (h : Γ ⊢[PRAAx] least p m H A e W b) {x y : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw p e)) (hy : Γ ⊢[PRAAx] lt y (pw p m))
    (nz : Γ ⊢[PRAAx] neg (mul p m H A y ≐ zero))
    (hz : Γ ⊢[PRAAx] mul p m H x (mul p m H A y) ≐ zero) :
    Γ ⊢[PRAAx] x ≐ zero := by
  have bound := lt_of_lt_of_le hx h.andE₂.andE₂.andE₂.andE₂.andE₁
  ipra_cases (eq_or_ne x zero) as [zeroEq,ne] with [bound,hy,nz,hz]
  · exact zeroEq
  · exact .botE _ (le_lt_absurd _ (minimal_word hy ne nz hz) bound)

#print axioms degree_pos
#print axioms least_spec
#print axioms short_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
