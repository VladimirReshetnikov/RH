import IPRADerivations.Core.SumTactics

/-!
# The potential method of amortized analysis

Packet: `foundations/ipra_complexity_foundations_2026-11-20`, `tex/extensions.tex`, "Worst case, finite averages,
and amortized costs": "If states `s_0, …, s_m`, nonnegative costs `c_i`, and a numerical potential `Φ` obey
`c_i + Φ(s_{i+1}) ≤ a_i + Φ(s_i)`, summing and canceling gives
`∑_{i<m} c_i + Φ(s_m) ≤ ∑_{i<m} a_i + Φ(s_0)`. The induction is an inequality between finite sums."

For bodies `c(i, x)` (actual costs), `a(i, x)` (amortized costs) and `P(i, x)` (the potential of the `i`-th
state), with the step inequalities as one object-level premise over `i < N`:

* `amortized`: `∑_{i<N} c_i + P_N ≤ ∑_{i<N} a_i + P_0`, by quantifier-free induction on the prefix length with
  the premise outside the induction matrix.
-/

namespace LeanProofs.IPRA.Foundations.AmortizedPotential

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The amortized bound: `∑_{i<N} c_i + P_N ≤ ∑_{i<N} a_i + P_0`. -/
theorem amortized (c a P : PTm 2) (x N : PTm n)
    (hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 c (var 0) (Syn.shift x) + inst2 P (succ (var 0)) (Syn.shift x))
        (inst2 a (var 0) (Syn.shift x) + inst2 P (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF c) N x + inst2 P N x) (ap2 (sumF a) N x + inst2 P zero x) := by
  ipra_sum_lin [hlt]
  have h1 := hp.allOpen.wk.impE hlt
  ipra_le! with [h1] using [Syn.shift]

end LeanProofs.IPRA.Foundations.AmortizedPotential
