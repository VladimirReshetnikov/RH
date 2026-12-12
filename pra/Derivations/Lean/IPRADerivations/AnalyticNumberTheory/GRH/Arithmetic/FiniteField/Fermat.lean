import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.UnitPermutation

/-! Fermat's theorem for the field of words modulo an
accepted monic polynomial. Summing the distance relation
adds one exponent per nonzero word. Reindexing removes
the common sum, leaving the return exponent p^d − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a : PTm n}

private theorem append (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (r s u v i : PTm n)
    (ih : Γ ⊢[PRAAx] power p d H a r ≐ power p d H a (s+i))
    (point : Γ ⊢[PRAAx] power p d H a u ≐ power p d H a (succ v)) :
    Γ ⊢[PRAAx] power p d H a (r+u) ≐ power p d H a (s+v+succ i) := by
  have e : Γ ⊢[PRAAx] s+v+succ i ≐ s+i+succ v := by ipra_ring
  ipra_rw [e,power_add h ha.andE₁,power_add h ha.andE₁ (s+i) (succ v),ih,point]
    using [subst_power,subst_mul]

theorem accumulated (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (k : PTm n) (hk : Γ ⊢[PRAAx] le k (size p d)) :
    let z := args p d H a
    Γ ⊢[PRAAx] power p d H a (ap2 (sumF lengths) k z) ≐
      power p d H a (ap2 (sumF (Permutation.FS lengths forward)) k z+k) := by
  dsimp only
  ipra_induct_upto k using [subst_power,subst_args]
  · ipra_rw [sum_zero,sum_zero,add_zero] using [subst_power]
  · ipra_step [ih,hi] with [h,ha,hk] using [subst_valid,subst_member,subst_size,subst_power,subst_args]
    ipra_rw [sum_succ' lengths,sum_succ' (Permutation.FS lengths forward)] using [subst_power]
    exact append h ha _ _ _ _ _ ih (summand h ha (lt_of_lt_of_le hi hk))

theorem fermat (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] power p d H a (size p d) ≐ one := by
  have e := accumulated h ha _ (le_refl _)
  dsimp only at e
  have b := sum_eq h ha
  dsimp only at b
  ipra_rw [b,power_add h ha.andE₁] at e using [subst_power]
  let t := ap2 (sumF lengths) (size p d) (args p d H a)
  exact cancel h (power_mem h ha t) (power_lt h _ _) (identity h).andE₁
    (e.eqSymm.eqTrans (right_one h (power_lt h _ _)).eqSymm)

theorem order_dvd (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] rem (size p d) (order p d H a) ≐ zero :=
  divisible h ha (fermat h ha)

theorem fixed (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] power p d H a (pw p d) ≐ a := by
  have e := (cardinality h).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
  have r : Γ ⊢[PRAAx] power p d H a (pw p d) ≐ mul p d H (power p d H a (size p d)) a := by
    ipra_rw [e,advance] using [subst_power]
  refine r.eqTrans ?_
  ipra_cases (eq_or_ne a zero) as [z,nz] with [h,ha]
  · ipra_rw [z,right_zero h] using [subst_mul,subst_power]
  · ipra_rw [fermat h (.andI ha nz)] using [subst_mul]
    exact left_one h ha

#print axioms accumulated
#print axioms fermat
#print axioms order_dvd
#print axioms fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
