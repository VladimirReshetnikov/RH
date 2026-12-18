import IPRADerivations.Analysis.Polynomials.Valuations.GaussValuationSpecialization

/-!
# Gauss valuation at successive prime-power radii

Write G(d) = minᵢ (vᵢ + i/d) and let j be the last minimizing index.
At any D ≥ 2d the same index gives G(D) ≤ G(d) − j/(2d).
Thus every failure of the bound b·j < d costs at least 1/(2b)
in Gauss valuation. The coefficients may have arbitrary nonnegative
rational valuations, including infinity.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {b d D m p : PTm n}

private theorem fraction_drop {j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le (two*d) D) (hj : Γ ⊢[PRAAx] le d (b*j)) :
    Γ ⊢[PRAAx] valLE (valAdd (valFin (j*one) D) (valFin one (two*b))) (valFin (j*one) d) := by
  have pos := le_trans (Common.one_le_two_mul d hd) hD
  have pos' := Common.one_le_two_mul b hb
  refine valLE_trans (valAdd_valFin _ _ _ _ pos pos').andE₁
    (valLE_valFin _ _ _ _ (Common.one_le_mul _ _ pos pos') hd ?_)
  ipra_le 𝔞 (b*j)*sl hD + 𝔞 D*sl hj

/-- A decrease in slope pays for a large last minimizing index. -/
theorem gaussVal_drop (f : PTm 2) (x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le (two*d) D)
    (hj : Γ ⊢[PRAAx] le d (b*gaussMaxIdx f m x one d)) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one D) (valFin one (two*b)))
      (gaussVal f m x one d) := by
  have h := gaussVal_le_weight f x one D (gaussMaxIdx_lt f x one d hm)
  exact valLE_trans (valAdd_mono h (valLE_refl _))
    (valLE_trans (valAdd_assoc _ _ _).andE₁
      (valLE_trans (valAdd_mono (valLE_refl _) (fraction_drop hd hb hD hj))
        (gaussVal_eq_maxIdx f x one d hm).andE₂))

namespace PrimePowerGauss

/-- The reciprocal of the valuation of 1−ζ at order p^(h+1). -/
def denom (p h : PTm n) := pred p * pw p h

@[simp] theorem subst_denom {k : ℕ} (σ : Fin n → PTm k) (p h : PTm n) :
    Syn.subst σ (denom p h) = denom (Syn.subst σ p) (Syn.subst σ h) := by
  simp only [denom, PTm.subst_mul, PTm.subst_pred, pw, subst_ap2]

theorem denom_pos (h : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (denom p h) := by
  have q := Common.pos_of_two_le hp
  exact Common.one_le_mul _ _ (by ipra_le sl hp with natEq q)
    (Common.one_le_of_pos (Common.pos_pw q h))

theorem denom_doubles (h : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (two*denom p h) (denom p (succ h)) := by
  unfold denom
  ipra_le 𝔞 (pred p*pw p h)*sl hp with 𝔞 (pred p)*natEq (pw_succ p h)

theorem drop (f : PTm 2) (x h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] le (denom p h) (b*gaussMaxIdx f m x one (denom p h))) :
    Γ ⊢[PRAAx] valLE (valAdd (gaussVal f m x one (denom p (succ h))) (valFin one (two*b)))
      (gaussVal f m x one (denom p h)) :=
  gaussVal_drop f x hm (denom_pos h hp) hb (denom_doubles h hp) hj

end PrimePowerGauss

#print axioms gaussVal_drop
#print axioms PrimePowerGauss.drop

end LeanProofs.IPRA.Analysis.Polynomials.Valuations
