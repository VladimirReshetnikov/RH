import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitRead
import IPRADerivations.Algebra.FiniteFields.Words.ScalarAction

/-! # Adding a leading digit to an arbitrary Horner scan

After reading k further digits the leading coefficient contributes
its value times x^k. Taking k = L gives a low-to-high recurrence
even though the scan itself reads high digits first. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.OrbitRead (scan subst_scan start next_digit prepend)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b a y i : PTm n}

private theorem prefix_step (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (u v : PTm n) :
    Γ ⊢[PRAAx] plus p d (mul p d H (plus p d (mul p d H a y) u) x) v ≐
      plus p d (mul p d H a (mul p d H y x)) (plus p d (mul p d H u x) v) := by
  ipra_rw [comm h (plus p d (mul p d H a y) u) x,distribute h,group h,comm h x (mul p d H a y),
    assoc h ha hy hx,comm h x u] using [subst_plus,subst_mul]

theorem scan_prepend (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (A L k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x A (succ L) (succ k) ≐
      plus p d (mul p d H (coef p A L) (power p d H x k)) (scan p d H x A L k) := by
  have ha := lt_of_lt_of_le (coef_lt p A L (pos h)) (le_base_pw h.andE₂.andE₁)
  ipra_induct k using [subst_scan,subst_plus,subst_mul,subst_coef,subst_power]
  · refine (prepend h _ _ _).eqTrans ?_
    ipra_rw [start,initial,right_one h ha,plus_zero h ha] using [subst_plus,subst_mul]
  · ipra_step [ih] with [h,hx,ha] using
      [subst_valid,subst_scan,subst_plus,subst_mul,subst_coef,subst_power]
    refine (next_digit _ _ _ _ _ _ _).eqTrans ?_
    ipra_rw [ih,succ_monus_succ,next_digit,advance] using [subst_plus,subst_mul,subst_coef]
    exact prefix_step h ha (power_lt h _ _) hx _ _

theorem weighted_scan_step (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (A k : PTm n) :
    Γ ⊢[PRAAx] mul p d H b (scan p d H x A (succ k) (succ k)) ≐
      plus p d (mul p d H b (scan p d H x A k k))
        (mul p d H (coef p A k) (mul p d H b (power p d H x k))) := by
  have eq := (scan_prepend h hx A k k).eqTrans (swap h _ _)
  have ha := lt_of_lt_of_le (coef_lt p A k (pos h)) (le_base_pw h.andE₂.andE₁)
  ipra_rw [eq,distribute h,← assoc h hb ha (power_lt h x k),comm h b (coef p A k),
    assoc h ha hb (power_lt h x k)] using [subst_plus,subst_mul]

theorem weighted_scan_digit (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) (A k : PTm n) :
    Γ ⊢[PRAAx] coef p (mul p d H b (scan p d H x A (succ k) (succ k))) i ≐
      rem (coef p (mul p d H b (scan p d H x A k k)) i +
        rem (coef p A k * coef p (mul p d H b (power p d H x k)) i) p) p := by
  ipra_rw [weighted_scan_step h hx hb] using [subst_coef]
  exact (sum_digit h _ _ hi).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl _) (scalar_digit h (coef_lt _ _ _ (pos h)) (bound h _ _) hi))
      (.eqRefl _))

#print axioms scan_prepend
#print axioms weighted_scan_step
#print axioms weighted_scan_digit

end LeanProofs.IPRA.Algebra.FiniteFields
