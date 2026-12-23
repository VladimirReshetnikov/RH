import IPRADerivations.Algebra.FiniteFields.Words.FrobeniusProduct

/-! # Frobenius on a root of unity and a trace-zero element

Reduce the first exponent modulo the order of the given element.
The other coordinate alternates between b and its p-th power. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z D b : PTm n}

theorem frobenius_at_order (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) (u k : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (power p d H z u) k ≐
      power p d H z (rem (u * pw p k) D) := by
  have eq := reduce h hz (u * pw p k)
  ipra_rw [ord] at eq using [subst_power,rem]
  exact (power_mul h hz.andE₁ u (pw p k)).eqSymm.eqTrans eq

theorem trace_zero_returns (h : Γ ⊢[PRAAx] valid p d H)
    (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero) :
    Γ ⊢[PRAAx] power p d H (power p d H b p) p ≐ b := by
  have eq := frobenius_add h hb (power_lt h b p)
  ipra_rw [flip,scalar_fixed h (pos h)] at eq using [subst_power]
  exact cancel_plus h (power_lt h _ _) hb ((swap h _ _).eqTrans (eq.eqSymm.eqTrans flip.eqSymm))

theorem trace_zero_even (h : Γ ⊢[PRAAx] valid p d H)
    (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero) (i : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H b (two*i) ≐ b := by
  have ret := trace_zero_returns h hb flip
  ipra_induct i using [subst_conjugate,two]
  · ipra_rw [mul_zero] using [subst_conjugate]
    exact origin h hb
  · ipra_step [ih] with [h,hb,ret] using [subst_valid,subst_power,subst_conjugate,two]
    ipra_rw [Common.two_mul_succ,conjugate_next h hb,conjugate_next h (power_lt h _ _),ret]
      using [subst_conjugate]
    exact ih

theorem trace_zero_odd (h : Γ ⊢[PRAAx] valid p d H)
    (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero) (i : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H b (succ (two*i)) ≐ power p d H b p := by
  refine (conjugate_next h hb _).eqTrans ((conjugate_power h hb _).eqSymm.eqTrans ?_)
  ipra_rw [trace_zero_even h hb flip i] using [subst_power]

theorem frobenius_pair_even (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero) (u i : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (power p d H z u) (two*i) ≐
        power p d H z (rem (u * pw p (two*i)) D) ⋏
      conjugate p d H b (two*i) ≐ b :=
  .andI (frobenius_at_order h hz ord u _) (trace_zero_even h hb flip i)

theorem frobenius_pair_odd (h : Γ ⊢[PRAAx] valid p d H) (hz : Γ ⊢[PRAAx] member p d z)
    (ord : Γ ⊢[PRAAx] order p d H z ≐ D) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (flip : Γ ⊢[PRAAx] plus p d b (power p d H b p) ≐ zero) (u i : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (power p d H z u) (succ (two*i)) ≐
        power p d H z (rem (u * pw p (succ (two*i))) D) ⋏
      conjugate p d H b (succ (two*i)) ≐ power p d H b p :=
  .andI (frobenius_at_order h hz ord u _) (trace_zero_odd h hb flip i)

#print axioms frobenius_at_order
#print axioms trace_zero_returns
#print axioms trace_zero_even
#print axioms trace_zero_odd
#print axioms frobenius_pair_even
#print axioms frobenius_pair_odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
