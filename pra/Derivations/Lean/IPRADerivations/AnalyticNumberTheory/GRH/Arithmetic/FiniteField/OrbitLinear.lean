import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootCount

/-! The scan of the top k digits is linear over the constant
field. In particular the scan annihilates any constant multiple
of a polynomial with a root at the chosen field point. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x u v w k L : PTm n}

private theorem expand (h : Γ ⊢[PRAAx] valid p d H) (x a b c e : PTm n) :
    Γ ⊢[PRAAx] plus p d (mul p d H (plus p d a b) x) (plus p d c e) ≐
      plus p d (plus p d (mul p d H a x) c) (plus p d (mul p d H b x) e) := by
  have t := (comm h _ x).eqTrans (distribute h x a b)
  exact (congr_plus _ _ (t.eqTrans (congr_plus _ _ (comm h _ _) (comm h _ _))) (.eqRefl _)).eqTrans
    (exchange h _ _ _ _)

theorem add (h : Γ ⊢[PRAAx] valid p d H) (x u v : PTm n) (hl : Γ ⊢[PRAAx] le L (width d))
    (hk : Γ ⊢[PRAAx] le k L) :
    Γ ⊢[PRAAx] scan p d H x (plus p d u v) L k ≐
      plus p d (scan p d H x u L k) (scan p d H x v L k) := by
  ipra_induct_upto k using [subst_scan,subst_plus]
  · ipra_rw [start,start,start] using [subst_plus]
    exact (plus_zero h (zero_lt_pw (pos h) d)).eqSymm
  · ipra_step [ih,hi] with [h,hk,hl] using [subst_scan,subst_valid,subst_plus,subst_width]
    have hp := pos h
    have i := lt_of_lt_of_le (Common.monus_succ_lt _ _ (le_trans hi hk)) hl
    have c := (padd_coef _ _ (Syn.shift u) (Syn.shift v) hp i).eqTrans
      (padd_low_word hp (coef_lt _ _ _ hp) (coef_lt _ _ _ hp) (le_trans h.andE₂.andE₁ (fits _))).eqSymm
    refine (next_digit _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (congr_plus _ _ (next_digit _ _ _ _ _ _ _) (next_digit _ _ _ _ _ _ _)).eqSymm)
    ipra_rw [ih] using [subst_plus,subst_mul]
    exact (congr_plus _ _ (.eqRefl _) c).eqTrans (expand h _ _ _ _ _)

def scaled (p d u v : PTm n) := pmul p (width d) u v
theorem subst_scaled {r : ℕ} (σ : Fin n → PTm r) (p d u v : PTm n) :
    Syn.subst σ (scaled p d u v) =
      scaled (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ u) (Syn.subst σ v) := by
  simp only [scaled,subst_pmul,subst_width]

theorem scale (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hu : Γ ⊢[PRAAx] lt u p) (v : PTm n) (hl : Γ ⊢[PRAAx] le L (width d))
    (hk : Γ ⊢[PRAAx] le k L) :
    Γ ⊢[PRAAx] scan p d H x (scaled p d u v) L k ≐
      mul p d H u (scan p d H x v L k) := by
  ipra_induct_upto k using [subst_scan,subst_scaled,subst_width,subst_mul]
  · ipra_rw [start,start,right_zero h] using [subst_mul]
  · ipra_step [ih,hi] with [h,hx,hu,hk,hl] using
      [subst_scan,subst_valid,subst_scaled,subst_width,subst_mul]
    have hp := pos h
    have i := lt_of_lt_of_le (Common.monus_succ_lt _ _ (le_trans hi hk)) hl
    have t := (pmul_const (N := width (Syn.shift d)) (Y := Syn.shift v) hp hu)
    have c := (coef_congr (.eqRefl _) t (.eqRefl _)).eqTrans ((psmul_coef _ _ _ _ hp i).eqTrans
      (scalar_product h hu (coef_lt _ _ _ hp)).eqSymm)
    ipra_rw [next_digit,next_digit,ih,distribute h] using [subst_scan,subst_plus,subst_mul,subst_coef]
    exact congr_plus _ _ (assoc h (lt_of_lt_of_le hu (le_base_pw h.andE₂.andE₁)) (scan_lt h _ _ _ _) hx) c

#print axioms add
#print axioms scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
