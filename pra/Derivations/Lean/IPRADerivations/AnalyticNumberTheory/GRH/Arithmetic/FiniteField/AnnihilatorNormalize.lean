import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorWitness

/-! Scale the least polynomial by the inverse of its leading
coefficient. The degree gives a numerical lower bound on
every nonzero annihilator of a nonzero residue in the ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degree (p m H A : PTm n) := sdeg p (succ m) (first p m H A)
def lowerWord (p m H A : PTm n) :=
  rem (nrm p (width m) (succ m) (first p m H A)) (pw p (degree p m H A))
def factor (p m H A : PTm n) := multiplier p m H A (first p m H A)

ipra_subst degree [sdeg,subst_wdeg]
theorem subst_lowerWord {r : ℕ} (σ : Fin n → PTm r) (p m H A : PTm n) :
    Syn.subst σ (lowerWord p m H A) =
      lowerWord (Syn.subst σ p) (Syn.subst σ m) (Syn.subst σ H) (Syn.subst σ A) := by
  simp only [lowerWord,rem,pw,subst_ap2,nrm,psmul,subst_four,subst_scl,subst_width,
    subst_degree,subst_first,ConciseIPRA.PTm.subst_succ]
ipra_subst factor

variable {p m H A F c : PTm n}

theorem room (m : PTm n) : Γ ⊢[PRAAx] lt m (width m) := by ipra_le! using [width]

theorem scale_zero (h : Γ ⊢[PRAAx] ring p m H)
    (z : Γ ⊢[PRAAx] mul p m H F c ≐ zero) (a : PTm n) :
    Γ ⊢[PRAAx] mul p m H (psmul p (width m) a F) c ≐ zero := by
  have hp := positive h
  refine (rmod_congr_arg (pmul_psmul_left _ _ hp _ _ _)).eqTrans ?_
  refine (red_smul h.andE₁ h.andE₂.andE₂ (fits m) a (pmul_lt _ _ _ _ hp)).eqTrans ?_
  refine (four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) z).eqTrans ?_
  exact (psmul_low_word hp hp (le_trans h.andE₂.andE₁ (fits m))).eqTrans
    ((congrAp2 remF (mul_zero a) (.eqRefl _)).eqTrans (rem_zero_left hp))

theorem floor_bound (h : Γ ⊢[PRAAx] ring p m H) (ha : Γ ⊢[PRAAx] member p m A) :
    Γ ⊢[PRAAx] le (pw p (degree p m H A)) (first p m H A) := by
  have f := (chosen h ha).andE₁
  have top := deg_top (ne_zero_gap (positive h) f.andE₁ f.andE₂)
  ipra_cases (lt_or_le (first p m H A) (pw p (degree p m H A))) as [bad,ok] with [h,top]
  · exact .botE _ (top.impE (coef_high_zero (positive h) bad (le_refl _)))
  · exact ok

theorem normalized (h : Γ ⊢[PRAAx] ring p m H) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ha : Γ ⊢[PRAAx] member p m A) :
    let c := mul p m H A (factor p m H A)
    Γ ⊢[PRAAx] mul p m H (fullWord p (degree p m H A) (lowerWord p m H A)) c ≐ zero := by
  intro c
  have t := chosen h ha
  have f := t.andE₁
  have u := nrm_full h.andE₁ hp (room m) f.andE₁ f.andE₂
  exact (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) u.eqSymm (.eqRefl c))).eqTrans
    (scale_zero h t.andE₂.andE₂.andE₂ _)

#print axioms scale_zero
#print axioms floor_bound
#print axioms normalized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
