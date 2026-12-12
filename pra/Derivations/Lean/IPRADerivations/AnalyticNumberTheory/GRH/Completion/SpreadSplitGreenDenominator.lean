import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenUnits

/-! Multiply the unit counts of the quotient rings in a
label tuple. Reduce the coefficient word modulo p^N so the
bounds also hold outside the selected list. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open Labels (accept)
open Labels.Tuples (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factors : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let N := fstT (sndT a)
  let w := value accept (sndT (sndT a)) (sndT (var 1)) (var 0)
  units p N (rem w (pw p N))

def denominator (p N s z u : PTm n) :=
  ap2 (prodF factors) s (pairT (parameters p N z) u)
ipra_subst denominator [subst_ap2]

theorem factor_at (p N z u i : PTm n) :
    Γ ⊢[PRAAx] inst2 factors i (pairT (parameters p N z) u) ≐
      units p N (rem (value accept z u i) (pw p N)) := by
  ipra_eval [factors,parameters,subst_units,subst_value]

private theorem grow_denominator (D E B C : PTm n)
    (h : Γ ⊢[PRAAx] le one D ⋏ le D E) (c : Γ ⊢[PRAAx] le one C ⋏ le C B) :
    Γ ⊢[PRAAx] le one (D*C) ⋏ le (D*C) (E*B) :=
  .andI (Common.one_le_mul _ _ h.andE₁ c.andE₁)
    (by ipra_le 𝔞 C*sl h.andE₂+𝔞 E*sl c.andE₂)

theorem bounds (p N s z u : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (denominator p N s z u) ⋏
      le (denominator p N s z u) (pw (pw p N) s) := by
  unfold denominator
  ipra_induct s (⟨trivial,trivial⟩) using [subst_parameters,subst_ap2]
  · ipra_rw* [prod_zero,pw_zero]
    exact .andI (le_refl _) (le_refl _)
  · ipra_step [ih] with [hp,hn] using [subst_parameters,subst_ap2]
    ipra_rw [SumTactics.prod_succ',pw_succ] using [subst_parameters,subst_ap2]
    refine grow_denominator _ _ _ _ ih ?_
    ipra_rw [factor_at] using [subst_parameters,subst_units,subst_value]
    have b := pw_one_le (le_trans Common.one_le_two hp) (Syn.shift N)
    exact unit_bounds _ _ _
      (.andI hp (.andI hn (div_mod_at (Common.pos_of_one_le b)).andE₂))

#print axioms factor_at
#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
