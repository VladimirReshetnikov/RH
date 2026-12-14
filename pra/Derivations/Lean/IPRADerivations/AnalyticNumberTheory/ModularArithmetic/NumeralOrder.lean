import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.Foundations.LabelledInvariant
import IPRADerivations.Core.BinderTactics

/-! # Certifying a lower bound on an order by finite computation

The arithmetic certificate lists all nonzero exponents below the bound.
It need not assert that the modulus is prime or that the base is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_pos num_lt shift_num)
open LeanProofs.IPRA.Foundations.LabelledInvariant (num_cases)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (dmu)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem numeral_power_rem (a j p : ℕ) (hp : 1 ≤ p) :
    Γ ⊢[PRAAx] rem (pw (num a : PTm n) (num j)) (num p) ≐ num (a ^ j % p) := by
  have div : Γ ⊢[PRAAx] (num (a ^ j) : PTm n) ≐ num p * num (a ^ j / p) + num (a ^ j % p) := by
    apply deriveNat
    ipra_simps
    have h := congrArg (fun t : ℕ => (t : Groth (Q Γ))) (Nat.div_add_mod (a ^ j) p)
    push_cast at h ⊢
    exact h.symm
  exact (congrAp2 remF (pw_numeral a j) (.eqRefl _)).eqTrans
    (dmu (num_pos hp) div (num_lt (Nat.mod_lt _ hp))).andE₂

theorem numeral_order_lower (a p m : ℕ) (hp : 1 ≤ p)
    (cert : ∀ j, j < m → 0 < j → a ^ j % p ≠ 1) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (num m : PTm n)) ⟶ neg (var 0 ≐ zero) ⟶
      neg (rem (pw (Syn.shift (num a)) (var 0)) (Syn.shift (num p)) ≐ one)) := by
  simp only [shift_num]
  ipra_enter [hi,ne,eq]
  refine num_cases m hi (fun j hj => ?_)
  by_cases hz : j = 0
  · subst j
    exact ne.wk.impE .hyp0
  have h := cert j hj (Nat.pos_of_ne_zero hz)
  ipra_branch e with [eq]
  have r := (congrAp2 remF (congrAp2 powF e (.eqRefl (num a))) (.eqRefl (num p))).eqTrans
    (numeral_power_rem a j p hp)
  have bad := r.eqSymm.eqTrans eq
  rcases lt_or_gt_of_ne h with lt | gt
  · exact (Common.ne_of_lt (num_lt lt)).impE bad
  · exact (Common.ne_of_lt (num_lt gt)).impE bad.eqSymm

#print axioms numeral_power_rem
#print axioms numeral_order_lower

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
