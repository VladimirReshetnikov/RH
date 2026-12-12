import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorDisjoint
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorInvariant

/-! If the selected degree e were below d, the binomial
X^(p^e−1)−1 would occur in the sieve. Its image would contain
the selected nonzero fixed residue, which is impossible. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d e W b : PTm n}

def start (p d : PTm n) := sieve p (size p d) (monus p one) (pred d)
ipra_subst start [subst_sieve,subst_size]

theorem vanishing_count (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rem (succ (size p d)) p ≐ zero := by
  ipra_rw [(size_eq hp d).eqSymm,Common.pos_of_one_le hd,pw_succ] using [rem,subst_ap2]
  exact dvd_of_eq' (Common.pos_of_one_le hp) (mul_comm _ _)

theorem degree_ge (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] least p (size p d) (monus p one) (start p d) e W b)
    (f : Γ ⊢[PRAAx] valid p e W) : Γ ⊢[PRAAx] le d e := by
  have u := Common.pos_of_one_le hd
  have v : Γ ⊢[PRAAx] lt (pred d) d := le_congr u (.eqRefl _) (le_refl d)
  have fit := size_lt (base f) v
  ipra_cases (lt_or_le e d) as [bad,ok] with [h,f,hd,fit,u]
  · have r := h.andE₁
    have ne := h.andE₂.andE₁
    have t := h.andE₂.andE₂.andE₂.andE₂.andE₂
    have hi := size_lt (base f) bad
    have slot := Order.le_of_lt_succ (lt_congr (.eqRefl _) u bad)
    have image := multiple r ne slot fit t.andE₁
    have fix := fixes_residue h f (le_of_lt hi)
    exact .botE _ (t.andE₂.andE₁.impE (disjoint r (vanishing_count (pos f) hd)
      (size_pos f) hi (act_lt r _ _) (act_lt r _ _) fix image))
  · exact ok

#print axioms vanishing_count
#print axioms degree_ge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
