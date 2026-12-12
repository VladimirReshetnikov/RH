import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRotation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.BinomialStep

/-! Suppose multiplication by z sends D to C+D and fixes C.
The i-th iterate then sends D to (i mod p)·C+D. This uses
only the laws of the quotient ring, including at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H z C D : PTm n}

theorem zero_sum (h : Γ ⊢[PRAAx] ring p m H) (hd : Γ ⊢[PRAAx] lt D (pw p m)) :
    Γ ⊢[PRAAx] plus p m zero D ≐ D :=
  (padd_comm _ _ (positive h) _ _).eqTrans (padd_zero_right _ _ (positive h)
    (lt_of_lt_of_le hd (pw_le_pw_exp (positive h) (fits m))))

theorem increment (h : Γ ⊢[PRAAx] ring p m H) (hc : Γ ⊢[PRAAx] lt C (pw p m)) (i : PTm n) :
    Γ ⊢[PRAAx] plus p m (mul p m H (rem i p) C) C ≐ mul p m H (rem (succ i) p) C := by
  have hp := positive h
  have u := Common.pos_of_one_le hp
  have t := (padd_low_word hp (div_mod_at (x := i) u).andE₂ h.andE₁
    (le_trans h.andE₂.andE₁ (fits m))).eqTrans
    ((rem_add_congr u (rem_rem' _ u) (.eqRefl _)).eqTrans
      (congrAp2 remF (succ_eq_add_one i).eqSymm (.eqRefl p)))
  refine (congr_plus p m (.eqRefl _) (act_one h hc).eqSymm).eqTrans ?_
  exact (act_add h _ _ _).eqSymm.eqTrans
    (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) t (.eqRefl _)))

theorem translated_step (h : Γ ⊢[PRAAx] ring p m H)
    (hz : Γ ⊢[PRAAx] lt z (pw p m)) (hc : Γ ⊢[PRAAx] lt C (pw p m))
    (fix : Γ ⊢[PRAAx] mul p m H z C ≐ C)
    (step : Γ ⊢[PRAAx] mul p m H z D ≐ plus p m C D) (i : PTm n) :
    Γ ⊢[PRAAx] mul p m H z (plus p m (mul p m H (rem i p) C) D) ≐
      plus p m (mul p m H (rem (succ i) p) C) D := by
  have hp := positive h
  have r := lt_of_lt_of_le (rem_lt i p hp) (le_base_pw h.andE₂.andE₁)
  have v := (act_assoc h r hc hz).eqTrans (mul_congr_right p m H _ ((act_comm h C z).eqTrans fix))
  refine (act_comm h _ _).eqTrans ((act_add h _ _ _).eqTrans ?_)
  refine (congr_plus _ _ v ((act_comm h D z).eqTrans step)).eqTrans ?_
  exact (padd_assoc _ _ hp _ _ _).eqSymm.eqTrans (congr_plus _ _ (increment h hc i) (.eqRefl D))

theorem translated (h : Γ ⊢[PRAAx] ring p m H)
    (hz : Γ ⊢[PRAAx] lt z (pw p m)) (hc : Γ ⊢[PRAAx] lt C (pw p m))
    (hd : Γ ⊢[PRAAx] lt D (pw p m)) (fix : Γ ⊢[PRAAx] mul p m H z C ≐ C)
    (step : Γ ⊢[PRAAx] mul p m H z D ≐ plus p m C D) (i : PTm n) :
    Γ ⊢[PRAAx] mul p m H (power p m H z i) D ≐ plus p m (mul p m H (rem i p) C) D := by
  ipra_induct i using [subst_mul,subst_plus,subst_power]
  · have a := (act_comm h zero C).eqTrans (act_zero h C)
    ipra_rw [initial,act_one h hd,rem_zero_left (positive h),a,zero_sum h hd] using [subst_mul,subst_plus]
  · ipra_step [ih] with [h,hz,hc,hd,fix,step] using [subst_ring,subst_mul,subst_plus,subst_power]
    ipra_rw [advance,act_comm h (power _ _ _ _ _)] using [subst_mul]
    refine (act_assoc h hz (pow_bound h _ _) hd).eqTrans ?_
    exact (mul_congr_right _ _ _ _ ih).eqTrans (translated_step h hz hc fix step _)

#print axioms increment
#print axioms translated_step
#print axioms translated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
