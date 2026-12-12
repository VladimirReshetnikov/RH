import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitRead

/-! Prepending a zero does not change a reading. A leading one
instead recovers the precise Horner program used by the root test. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x u v w k L : PTm n}

theorem pad (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) (hu : Γ ⊢[PRAAx] lt u (pw p L))
    (k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x u (succ L) (succ k) ≐ scan p d H x u L k := by
  ipra_induct k using [subst_scan]
  · exact (prepend h _ _ _).eqTrans ((coef_high_zero (pos h) hu (le_refl L)).eqTrans
      (start _ _ _ _ _ _).eqSymm)
  · ipra_step [ih] using [subst_scan]
    ipra_rw [next_digit,ih,succ_monus_succ,← next_digit] using [subst_scan,subst_plus,subst_mul,subst_coef]

theorem constant (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) (hu : Γ ⊢[PRAAx] lt u p)
    (k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x u (succ k) (succ k) ≐ u := by
  ipra_induct k using [subst_scan]
  · exact (prepend h _ _ _).eqTrans (coef_const_zero (pos h) hu)
  · ipra_step [ih] with [h,hu] using [subst_scan,subst_valid]
    exact (pad h _ (lt_of_lt_of_le hu (le_base_pw (Order.succ_le_succ (zero_le _)))) _).eqTrans ih

theorem read_const (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) (hu : Γ ⊢[PRAAx] lt u p) :
    Γ ⊢[PRAAx] read p d H x u ≐ u :=
  (pad h _ (lt_of_lt_of_le hu (le_base_pw h.andE₂.andE₁)) d).eqSymm.eqTrans (constant h x hu d)

theorem monic (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw p d)) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] scan p d H x (fullWord p d w) (succ d) (succ k) ≐ horner p d H w x k := by
  ipra_induct_upto k using [subst_scan,subst_fullWord,subst_horner]
  · exact (prepend h _ _ _).eqTrans ((full_coef_top (base h) hw).eqTrans
      ((monic_top _ _ _).eqTrans (leading _ _ _ _ _).eqSymm))
  · ipra_step [ih,hi] with [h,hk] using [subst_valid,subst_scan,subst_fullWord,subst_horner]
    have i := Common.monus_succ_lt _ _ (le_trans hi hk)
    refine (next_digit _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (coefficient _ _ _ _ _ _).eqSymm)
    ipra_rw [ih,succ_monus_succ] using [subst_plus,subst_mul,subst_coef]
    exact congr_plus _ _ (.eqRefl _) ((full_coef_below (pos h) i).eqTrans (monic_coef (pos h) i))

#print axioms pad
#print axioms read_const
#print axioms monic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
