import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.ConjugateProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.SumLaws

/-! Advancing the Frobenius orbit by one term raises the
starting point to p. After d steps the first term returns. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H u : PTm n}

theorem origin (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] conjugate p d H u zero ≐ u := by
  unfold conjugate
  ipra_rw [pw_zero] using [subst_power]
  exact at_one h hu

theorem conjugate_next (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) (j : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H u (succ j) ≐ conjugate p d H (power p d H u p) j := by
  unfold conjugate
  ipra_rw [pw_succ,mul_comm (pw p j) p] using [subst_power]
  exact power_mul h hu _ _

theorem conjugate_power (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) (j : PTm n) :
    Γ ⊢[PRAAx] power p d H (conjugate p d H u j) p ≐ conjugate p d H (power p d H u p) j := by
  refine Prf.eqTrans ?_ (conjugate_next h hu j)
  unfold conjugate
  ipra_rw [pw_succ] using [subst_power]
  exact (power_mul h hu _ _).eqSymm

theorem product_lt (h : Γ ⊢[PRAAx] valid p d H) (u x k : PTm n) :
    Γ ⊢[PRAAx] lt (product p d H u x k) (pw p d) := by
  ipra_cases (zero_or_succ k) as [z,s] with [h]
  · ipra_rw [z,empty] using [subst_product]
    exact (identity h).andE₁
  · ipra_rw [s,extend] using [subst_product]
    exact bound h _ _

#print axioms conjugate_next
#print axioms conjugate_power
#print axioms product_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
