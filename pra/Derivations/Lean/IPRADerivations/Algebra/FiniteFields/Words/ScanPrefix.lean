import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitRead
import IPRADerivations.Algebra.FiniteFields.Words.MonicWordLaws

/-! # Adding a leading digit to an arbitrary Horner scan

After reading k further digits the leading coefficient contributes
its value times x^k. Taking k = L gives a low-to-high recurrence
even though the scan itself reads high digits first. The proof
works over a monic quotient with any coefficient modulus ≥ 2. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.OrbitRead (scan subst_scan start next_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x b a y i : PTm n}

theorem scan_lt_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (x A L k : PTm n) :
    Γ ⊢[PRAAx] lt (scan p d H x A L k) (pw p d) := by
  have l := le_trans Common.one_le_two hp
  ipra_cases (zero_or_succ k) as [z,s] with [hp,hd,hH,l]
  · ipra_rw [z,start] using [subst_scan]
    exact zero_lt_pw l d
  · ipra_rw [s,next_digit] using [subst_scan]
    exact padd_low l (monic_mul_lt _ _ hp hH)
      (lt_of_lt_of_le (coef_lt _ _ _ l) (le_base_pw hd)) (fits d)

private theorem prefix_step (hp : Γ ⊢[PRAAx] le two p) (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d))
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (u v : PTm n) :
    Γ ⊢[PRAAx] plus p d (mul p d H (plus p d (mul p d H a y) u) x) v ≐
      plus p d (mul p d H a (mul p d H y x)) (plus p d (mul p d H u x) v) := by
  have l := le_trans Common.one_le_two hp
  ipra_rw [monic_mul_comm d H l (plus p d (mul p d H a y) u) x,monic_distribute hp hH,
    monic_mul_comm d H l x (mul p d H a y),monic_mul_assoc hp hH ha hy hx,
    monic_mul_comm d H l x u] using [subst_plus,subst_mul]
  exact padd_assoc _ _ l _ _ _

theorem scan_prepend_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (A L k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x A (succ L) (succ k) ≐
      plus p d (mul p d H (coef p A L) (power p d H x k)) (scan p d H x A L k) := by
  have l := le_trans Common.one_le_two hp
  have ha := lt_of_lt_of_le (coef_lt p A L l) (le_base_pw hd)
  ipra_induct k using [subst_scan,subst_plus,subst_mul,subst_coef,subst_power]
  · refine (next_digit _ _ _ _ _ _ zero).eqTrans ?_
    ipra_rw [start,monic_mul_comm d H l zero,monic_right_zero hp hH,succ_monus_succ,
      monus_zero,start,initial,monic_mul_comm d H l (coef p A L) one,monic_left_one hp hH ha]
      using [subst_plus,subst_mul,subst_coef]
    exact padd_comm _ _ l _ _
  · ipra_step [ih] with [hp,hd,hH,hx,ha] using
      [subst_scan,subst_plus,subst_mul,subst_coef,subst_power]
    refine (next_digit _ _ _ _ _ _ _).eqTrans ?_
    ipra_rw [ih,succ_monus_succ,next_digit,advance] using [subst_plus,subst_mul,subst_coef]
    exact prefix_step hp hH ha (monic_power_lt _ _ hp hd hH) hx _ _

theorem weighted_scan_step_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (A k : PTm n) :
    Γ ⊢[PRAAx] mul p d H b (scan p d H x A (succ k) (succ k)) ≐
      plus p d (mul p d H b (scan p d H x A k k))
        (mul p d H (coef p A k) (mul p d H b (power p d H x k))) := by
  have l := le_trans Common.one_le_two hp
  have eq : Γ ⊢[PRAAx] scan p d H x A (succ k) (succ k) ≐
      plus p d (scan p d H x A k k) (mul p d H (coef p A k) (power p d H x k)) :=
    (scan_prepend_of_bounds hp hd hH hx A k k).eqTrans (padd_comm _ _ l _ _)
  have ha := lt_of_lt_of_le (coef_lt p A k l) (le_base_pw hd)
  have hy := monic_power_lt x k hp hd hH
  ipra_rw [eq,monic_distribute hp hH,← monic_mul_assoc hp hH hb ha hy,
    monic_mul_comm d H l b (coef p A k),monic_mul_assoc hp hH ha hb hy] using [subst_plus,subst_mul]

theorem weighted_scan_digit_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hH : Γ ⊢[PRAAx] lt H (pw p d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (hi : Γ ⊢[PRAAx] lt i d) (A k : PTm n) :
    Γ ⊢[PRAAx] coef p (mul p d H b (scan p d H x A (succ k) (succ k))) i ≐
      rem (coef p (mul p d H b (scan p d H x A k k)) i +
        rem (coef p A k * coef p (mul p d H b (power p d H x k)) i) p) p := by
  have l := le_trans Common.one_le_two hp
  ipra_rw [weighted_scan_step_of_bounds hp hd hH hx hb] using [subst_coef]
  exact (padd_coef _ _ _ _ l (lt_of_lt_of_le hi (fits d))).eqTrans
    (rem_of_eq (congrAdd (.eqRefl _)
      (monic_scalar_digit hp hH (coef_lt _ _ _ l) (monic_mul_lt _ _ hp hH) hi)))

theorem scan_prepend (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (A L k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x A (succ L) (succ k) ≐
      plus p d (mul p d H (coef p A L) (power p d H x k)) (scan p d H x A L k) :=
  scan_prepend_of_bounds (base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx A L k

theorem weighted_scan_step (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (A k : PTm n) :
    Γ ⊢[PRAAx] mul p d H b (scan p d H x A (succ k) (succ k)) ≐
      plus p d (mul p d H b (scan p d H x A k k))
        (mul p d H (coef p A k) (mul p d H b (power p d H x k))) :=
  weighted_scan_step_of_bounds (base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx hb A k

theorem weighted_scan_digit (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) (A k : PTm n) :
    Γ ⊢[PRAAx] coef p (mul p d H b (scan p d H x A (succ k) (succ k))) i ≐
      rem (coef p (mul p d H b (scan p d H x A k k)) i +
        rem (coef p A k * coef p (mul p d H b (power p d H x k)) i) p) p :=
  weighted_scan_digit_of_bounds (base h) h.andE₂.andE₁ h.andE₂.andE₂.andE₁ hx hb hi A k

#print axioms scan_lt_of_bounds
#print axioms scan_prepend_of_bounds
#print axioms weighted_scan_step_of_bounds
#print axioms weighted_scan_digit_of_bounds
#print axioms scan_prepend
#print axioms weighted_scan_step
#print axioms weighted_scan_digit

end LeanProofs.IPRA.Algebra.FiniteFields
