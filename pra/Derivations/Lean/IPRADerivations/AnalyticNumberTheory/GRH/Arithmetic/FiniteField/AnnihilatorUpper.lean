import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorSpan
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRoot

/-! For m = p^d−1, the class of X is fixed by the d-th
iterate of Frobenius. Apply the resulting identity to a
generator to bound the degree of the chosen factor by d. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d A e W b : PTm n}

theorem size_eq (hp : Γ ⊢[PRAAx] le one p) (d : PTm n) :
    Γ ⊢[PRAAx] pw p d ≐ succ (size p d) :=
  (eq_add_of_le (zero_lt_pw hp d)).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)

theorem size_lt (hp : Γ ⊢[PRAAx] le two p) (ed : Γ ⊢[PRAAx] lt e d) :
    Γ ⊢[PRAAx] lt (size p e) (size p d) := by
  have u := le_trans Common.one_le_two hp
  exact Order.le_of_lt_succ (lt_congr (size_eq u _) (size_eq u _) (pw_lt_exp hp ed))

theorem fixes_point (h : Γ ⊢[PRAAx] least p (size p d) (monus p one) A e W b)
    (f : Γ ⊢[PRAAx] valid p e W) :
    Γ ⊢[PRAAx] conjugate p e W (point p e W) d ≐ point p e W := by
  unfold conjugate
  ipra_rw [size_eq (pos f) d,advance,root h f] using [subst_power,subst_mul]
  exact left_one f (point_lt f)

theorem degree_le (h : Γ ⊢[PRAAx] least p (size p d) (monus p one) A e W b)
    (f : Γ ⊢[PRAAx] valid p e W) : Γ ⊢[PRAAx] le e d := by
  have a := maximal_mem f
  have t := iterate_field f (fixes_point h f) a.andE₁
  have back := repeat_gap f a (zero_lt_pw (pos f) d) ((at_one f a.andE₁).eqTrans t.eqSymm)
  have u : Γ ⊢[PRAAx] le (size p e) (size p d) :=
    le_congr (full_order f) (.eqRefl _) (minimal _ _ _ _ _ h.andE₁.andE₂.andE₁ back)
  ipra_cases (lt_or_le d e) as [bad,ok] with [f,u]
  · exact .botE _ (le_lt_absurd _ u (size_lt (base f) bad))
  · exact ok

#print axioms size_lt
#print axioms fixes_point
#print axioms degree_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
