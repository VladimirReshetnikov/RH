import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorSearch

/-! The modulus itself kills every residue. This bounds
the search when the initial residue is nonzero and gives
both the least polynomial and a multiplier witnessing it. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_intro ex_elim ex_least ex_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H A F b : PTm n}

theorem monic_ne {p : PTm n} (hp : Γ ⊢[PRAAx] le one p) (m H : PTm n) :
    Γ ⊢[PRAAx] neg (fullWord p m H ≐ zero) := by
  have t := lt_of_lt_of_le (zero_lt_pw hp m) (le_add_left (pw p m) H)
  exact .impI ((Common.ne_of_lt t).wk.impE (Prf.hyp0.eqSymm.eqTrans (congrAdd (.eqRefl H) (one_mul _))))

theorem modulus_action (h : Γ ⊢[PRAAx] ring p m H) (hb : Γ ⊢[PRAAx] lt b (pw p m)) :
    Γ ⊢[PRAAx] mul p m H (fullWord p m H) b ≐ zero := by
  have room : Γ ⊢[PRAAx] le m (monus (width m) m) :=
    le_congr (.eqRefl _) (Common.monus_of_eq (add_comm (m+succ m) m)).eqSymm (le_add_right _ _)
  exact (act_comm h _ _).eqTrans (red_mul_zero h.andE₁ h.andE₂.andE₂ (fits m)
    (lt_of_lt_of_le hb (pw_le_pw_exp (positive h) room)))

theorem exists_word (h : Γ ⊢[PRAAx] ring p m H) (ha : Γ ⊢[PRAAx] member p m A) :
    Γ ⊢[PRAAx] exB test (pw p (succ m)) (args p m H A) ≐ one := by
  have e := (act_comm h A one).eqTrans (act_one h ha.andE₁)
  have c : Γ ⊢[PRAAx] neg (mul p m H A one ≐ zero) :=
    .impI (ha.andE₂.wk.impE (e.wk.eqSymm.eqTrans .hyp0))
  exact ex_intro _ (accepts (unit_lt h) (monic_ne (positive h) m H) c
    (modulus_action h (act_lt h _ _))) (full_lt h.andE₁ h.andE₂.andE₂)

private theorem left_ne {x y : PTm n} (h : Γ ⊢[PRAAx] neg (x*y ≐ zero)) :
    Γ ⊢[PRAAx] neg (x ≐ zero) :=
  .impI (h.wk.impE ((congrMul .hyp0 (.eqRefl y)).eqTrans (zero_mul _)))

private theorem right_ne {x y : PTm n} (h : Γ ⊢[PRAAx] neg (x*y ≐ zero)) :
    Γ ⊢[PRAAx] neg (y ≐ zero) :=
  .impI (h.wk.impE ((congrMul (.eqRefl x) .hyp0).eqTrans (mul_zero _)))

theorem chosen (h : Γ ⊢[PRAAx] ring p m H) (ha : Γ ⊢[PRAAx] member p m A) :
    let f := first p m H A
    let v := multiplier p m H A f
    let c := mul p m H A v
    Γ ⊢[PRAAx] member p (succ m) f ⋏ lt v (pw p m) ⋏ neg (c ≐ zero) ⋏ mul p m H f c ≐ zero := by
  intro f v c
  ipra_obtain ⟨hf,yes⟩ := ex_elim _ (exists_word h ha)
  have e := test_at (Γ := Γ) p m H A f
  have u := Prf.impI (yes.wk.impE (e.wk.eqTrans .hyp0))
  have ok : Γ ⊢[PRAAx] exB trial (pw p m) (pairT (args p m H A) f) ≐ one :=
    .orE (ex_cases _ _ _) (.botE _ ((right_ne u).wk.impE .hyp0)) .hyp0
  ipra_obtain ⟨hv,hit⟩ := ex_elim _ ok
  have t := trial_at (Γ := Γ) p m H A f v
  have r := Prf.impI (hit.wk.impE (t.wk.eqTrans .hyp0))
  exact .andI (.andI hf (left_ne u)) (.andI hv (.andI (left_ne r) (eq_of_eqb_ne_zero (right_ne r))))

#print axioms monic_ne
#print axioms modulus_action
#print axioms exists_word
#print axioms chosen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
