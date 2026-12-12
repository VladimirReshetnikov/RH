import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitFaithful
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicCompare

/-! A generator satisfies a unique monic relation of degree d.
It is the word obtained by descent from its conjugate product. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H w x v k : PTm n}

private theorem separate_term (h : Γ ⊢[PRAAx] valid p d H) (a b x u : PTm n) :
    Γ ⊢[PRAAx] plus p d (mul p d H (plus p d a b) x) u ≐
      plus p d (plus p d (mul p d H a x) u) (mul p d H b x) := by
  have t := (comm h _ x).eqTrans (distribute h x a b)
  have s := t.eqTrans (congr_plus _ _ (comm h _ _) (comm h _ _))
  ipra_rw [s,group h,swap h (mul p d H b x) u,← group h] using [subst_plus]

theorem leading_term (h : Γ ⊢[PRAAx] valid p d H) (x w k : PTm n) :
    Γ ⊢[PRAAx] horner p d H w x k ≐ plus p d (scan p d H x w d k) (power p d H x k) := by
  ipra_induct k using [subst_horner,subst_plus,subst_scan,subst_power]
  · ipra_rw [leading,start,initial] using [subst_plus]
    exact (zero_plus h (identity h).andE₁).eqSymm
  · ipra_step [ih] with [h] using [subst_valid,subst_horner,subst_plus,subst_scan,subst_power]
    refine (coefficient _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (congr_plus _ _ (next_digit _ _ _ _ _ _ _) (advance _ _ _ _ _)).eqSymm)
    ipra_rw [ih] using [subst_plus,subst_mul]
    exact separate_term h _ _ _ _

theorem unique (h : Γ ⊢[PRAAx] realization p d H w x)
    (hv : Γ ⊢[PRAAx] lt v (pw p d)) (root : Γ ⊢[PRAAx] horner p d H v x d ≐ zero) :
    Γ ⊢[PRAAx] w ≐ v := by
  have f := h.andE₁
  have a := (leading_term f x w d).eqSymm.eqTrans h.andE₂.andE₂.andE₂
  have b := (leading_term f x v d).eqSymm.eqTrans root
  exact faithful h h.andE₂.andE₁ hv
    (cancel_plus f (scan_lt f x w d d) (scan_lt f x v d d) (a.eqTrans b.eqSymm))

theorem canonical (h : Γ ⊢[PRAAx] realization p d H w x) :
    Γ ⊢[PRAAx] w ≐ Monic.encode p d H x := by
  have f := h.andE₁
  have u := h.andE₂.andE₂.andE₁.andE₁.andE₁
  refine unique h (Monic.encode_lt f u) ((Monic.evaluate_product f u u).eqTrans ?_)
  have z := vanishes f u (pred d)
  ipra_rw [(Common.pos_of_one_le f.andE₂.andE₁).eqSymm] at z using [subst_product]
  exact z

#print axioms leading_term
#print axioms unique
#print axioms canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
