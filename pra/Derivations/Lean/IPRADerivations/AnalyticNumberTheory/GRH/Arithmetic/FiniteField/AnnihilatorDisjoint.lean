import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorShift
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorTranslate
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorMultiple

/-! The image of X^j−1 contains no nonzero word fixed by
the shift X^j. After m+1 steps the shift acts once, whereas
the accumulated translation vanishes in characteristic p. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H C D z j : PTm n}

theorem absorb (h : Γ ⊢[PRAAx] ring p m H) (hc : Γ ⊢[PRAAx] lt C (pw p m))
    (e : Γ ⊢[PRAAx] plus p m C D ≐ D) : Γ ⊢[PRAAx] C ≐ zero := by
  have hp := positive h
  have z := padd_neg p (width m) hp D
  refine (padd_zero_right _ _ hp (lt_of_lt_of_le hc (pw_le_pw_exp hp (fits m)))).eqSymm.eqTrans ?_
  refine (congr_plus _ _ (.eqRefl _) z.eqSymm).eqTrans ((padd_assoc _ _ hp _ _ _).eqSymm.eqTrans ?_)
  exact (congr_plus _ _ e (.eqRefl _)).eqTrans z

theorem translation_zero (h : Γ ⊢[PRAAx] ring p m H)
    (hp : Γ ⊢[PRAAx] rem (succ m) p ≐ zero)
    (hz : Γ ⊢[PRAAx] lt z (pw p m)) (hc : Γ ⊢[PRAAx] lt C (pw p m))
    (hd : Γ ⊢[PRAAx] lt D (pw p m)) (cycle : Γ ⊢[PRAAx] power p m H z m ≐ one)
    (fix : Γ ⊢[PRAAx] mul p m H z C ≐ C)
    (step : Γ ⊢[PRAAx] mul p m H z D ≐ plus p m C D) :
    Γ ⊢[PRAAx] C ≐ zero := by
  have a := (advance p m H z m).eqTrans ((rmod_congr_arg
    (four_congr mulProg (.eqRefl _) (.eqRefl _) cycle (.eqRefl z))).eqTrans (act_one h hz))
  have t := translated h hz hc hd fix step (succ m)
  have u := (act_comm h zero C).eqTrans (act_zero h C)
  ipra_rw [a,hp,u,zero_sum h hd] at t using [subst_mul,subst_plus]
  exact absorb h hc (step.eqSymm.eqTrans t)

theorem disjoint (h : Γ ⊢[PRAAx] ring p m (monus p one))
    (hp : Γ ⊢[PRAAx] rem (succ m) p ≐ zero)
    (hj : Γ ⊢[PRAAx] le one j) (jm : Γ ⊢[PRAAx] lt j m)
    (hc : Γ ⊢[PRAAx] lt C (pw p m)) (hd : Γ ⊢[PRAAx] lt D (pw p m))
    (fix : Γ ⊢[PRAAx] mul p m (monus p one) (xw p j) C ≐ C)
    (image : Γ ⊢[PRAAx] C ≐ mul p m (monus p one) (binomial p j) D) :
    Γ ⊢[PRAAx] C ≐ zero := by
  have hz := full_lt_width h.andE₁ (zero_lt_pw (positive h) j) jm
  refine translation_zero h hp hz hc hd (period h hj jm) fix ?_
  have a := cyclic_step h.andE₁ hj (lt_of_lt_of_le jm (fits m))
  refine (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) a.eqSymm (.eqRefl D))).eqTrans ?_
  exact (act_add h _ _ _).eqTrans (congr_plus p m image.eqSymm (act_one h hd))

#print axioms absorb
#print axioms translation_zero
#print axioms disjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
