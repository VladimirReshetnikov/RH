import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitWordEvaluation
import IPRADerivations.Algebra.FiniteFields.Monic.MonicCycles

/-! # Evaluating the polynomial of a Frobenius cycle

Strip the initial zero digits, then read exactly the leading one and
the lower coefficients in descending order. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports
open Monic (value subst_value orbit subst_orbit cycleWord subst_cycleWord)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H u x e k : PTm n}

theorem scan_pad (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (pw p e)) (k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x u (e+k) (e+k) ≐ scan p d H x u e e := by
  ipra_induct k using [subst_scan]
  · ipra_rw [add_zero] using [subst_scan]
  · ipra_step [ih] with [h,hu] using [subst_valid,subst_scan]
    ipra_rw [add_succ] using [subst_scan]
    exact (pad h _ (lt_of_lt_of_le hu (pw_le_pw_exp (pos h) (le_add_right _ _))) _).eqTrans ih

theorem eval_short (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (pw p e)) (fit : Γ ⊢[PRAAx] le e (succ d)) :
    Γ ⊢[PRAAx] evaluateWord p d H x u ≐ scan p d H x u e e := by
  have a := scan_pad h x hu (monus (succ d) e)
  ipra_rw [(eq_add_of_le fit).eqSymm] at a using [subst_scan]
  exact a

theorem scan_cycle (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u) (x : PTm n)
    (hk : Γ ⊢[PRAAx] le k e) :
    Γ ⊢[PRAAx] scan p d H x (fullWord p e (cycleWord p d H u e)) (succ e) (succ k) ≐
      value p d H (orbit p d H u e) x k := by
  ipra_induct_upto k (trivial) using [subst_scan,subst_value,subst_cycleWord,subst_orbit,subst_fullWord]
  · exact (prepend h _ _ _).eqTrans ((full_coef_top (base h) (Monic.cycle_lt h hu he ret)).eqTrans
      ((monic_top _ _ _).eqTrans (Monic.init _ _ _ _ _).eqSymm))
  · ipra_step [ih,hi] with [h,hu,he,ret,hk] using
      [subst_valid,subst_conjugate,subst_scan,subst_value,subst_cycleWord,subst_orbit,subst_fullWord]
    have j := le_trans hi hk
    have i := Common.monus_succ_lt _ _ j
    refine (next_digit _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (Monic.append _ _ _ _ _ _).eqSymm)
    ipra_rw [ih,succ_monus_succ] using [subst_plus,subst_mul,subst_coef]
    refine (swap h _ _).eqTrans ?_
    exact congr_plus _ _
      ((full_coef_below (pos h) i).eqTrans ((monic_coef (pos h) i).eqTrans (Monic.read_cycle h hu he ret j)))
      (comm h _ _)

theorem eval_cycle (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (he : Γ ⊢[PRAAx] le one e) (ret : Γ ⊢[PRAAx] conjugate p d H u e ≐ u)
    (ed : Γ ⊢[PRAAx] le e d) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (fullWord p e (cycleWord p d H u e)) ≐ product p d H u x e :=
  (eval_short h x (full_lt (base h) (Monic.cycle_lt h hu he ret)) (Order.succ_le_succ ed)).eqTrans
    ((scan_cycle h hu he ret x (le_refl e)).eqTrans (Monic.value_orbit h hx u e))

#print axioms eval_cycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
