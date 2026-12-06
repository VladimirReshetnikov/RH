import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumReflect
import IPRADerivations.Core.Header
import IPRADerivations.Core.BinderTactics

/-!
# Summing a pointwise linear relation (`ipra_coherent_methods_2026-11-15`, `prop:weighted-dimension`)

Packet: `foundations/ipra_coherent_methods_2026-11-15`, proposition `prop:weighted-dimension`:
"Write `L - d j = m q_j + r_j` ... Summing these `m` equations gives ... Every calculation is an
identity of finite sums".

The summation step, separated from the particular equations:

* `sum_linear`: if `A_j + λ + α B_j = κ + β E_j + F_j` for every `j < N`, then
  `∑ A + N λ + α ∑ B = N κ + β ∑ E + ∑ F` (sums over `j < N`). The hypothesis is a bounded
  universal statement; the proof is quantifier-free induction in a context containing it;
* `tri`: `2 ∑_{j<N} j + N = N²`;
* `bd X`, `bd_at`: a body reading three parameters `L`, `m`, `d` from a packed pair, with its
  evaluation, so that bodies can be written as terms in four variables.
-/

namespace LeanProofs.IPRA.Foundations.SumLinear

open_ipra exports

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ## A pointwise linear relation, summed -/

/-- The induction formula; variable `0` is the upper limit of the sums. -/
abbrev linF (A B E F : PTm 2) (N lam al kap be x : PTm k) : Fm PTm (k + 1) :=
  le (var 0) (Syn.shift N) ⟶
    (ap2 (sumF A) (var 0) (Syn.shift x) + var 0 * Syn.shift lam +
        Syn.shift al * ap2 (sumF B) (var 0) (Syn.shift x) ≐
      var 0 * Syn.shift kap + Syn.shift be * ap2 (sumF E) (var 0) (Syn.shift x) +
        ap2 (sumF F) (var 0) (Syn.shift x))

/-- `∑ A + N λ + α ∑ B = N κ + β ∑ E + ∑ F` from the same relation at every `j < N`. -/
theorem sum_linear (A B E F : PTm 2) {N lam al kap be x : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 A (var 0) (Syn.shift x) + Syn.shift lam +
          Syn.shift al * inst2 B (var 0) (Syn.shift x) ≐
        Syn.shift kap + Syn.shift be * inst2 E (var 0) (Syn.shift x) +
          inst2 F (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF A) N x + N * lam + al * ap2 (sumF B) N x ≐
      N * kap + be * ap2 (sumF E) N x + ap2 (sumF F) N x := by
  let P : Fm PTm (k + 1) :=
    ap2 (sumF A) (var 0) (Syn.shift x) + var 0 * Syn.shift lam +
        Syn.shift al * ap2 (sumF B) (var 0) (Syn.shift x) ≐
      var 0 * Syn.shift kap + Syn.shift be * ap2 (sumF E) (var 0) (Syn.shift x) +
        ap2 (sumF F) (var 0) (Syn.shift x)
  ipra_qfind_upto N with P (trivial) [P, subst_ap2]
  · ipra_lc natEq (sum_zero (Γ := Γ) A x) + 𝔞 al * natEq (sum_zero (Γ := Γ) B x) -
      𝔞 be * natEq (sum_zero (Γ := Γ) E x) - natEq (sum_zero (Γ := Γ) F x)
  · let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    ipra_lc natEq (sum_succ' (Γ := Δ) A (var 0) (Syn.shift x)) +
      𝔞 (Syn.shift al) * natEq (sum_succ' (Γ := Δ) B (var 0) (Syn.shift x)) -
      𝔞 (Syn.shift be) * natEq (sum_succ' (Γ := Δ) E (var 0) (Syn.shift x)) -
      natEq (sum_succ' (Γ := Δ) F (var 0) (Syn.shift x)) +
      natEq (Prf.hyp1 : Δ ⊢[PRAAx] P) +
      natEq (Prf.impE h.allOpen.wk.wk (Prf.hyp0 : Δ ⊢[PRAAx] _))

/-! ## The triangular sum -/

/-- The body `j`. -/
def idB : PTm 2 := var 0

theorem inst2_idB (j x : PTm k) : inst2 idB j x = j := by simp [inst2, idB]

/-- Variables: `0 = N`, `1 = x`. -/
private abbrev triF : Fm PTm 2 :=
  ap2 (sumF idB) (var 0) (var 1) + ap2 (sumF idB) (var 0) (var 1) + var 0 ≐ var 0 * var 0

private theorem tri₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] triF := by
  ipra_ind [subst_ap2]
  · ipra_lc 2 * natEq (sum_zero (Γ := ([] : List (Fm PTm 1))) idB (var 0))
  · have s₀ := sum_succ' (Γ := [triF]) idB (var 0) (var 1)
    rw [inst2_idB] at s₀
    ipra_lc 2 * natEq s₀ + natEq (Prf.hyp0 : [triF] ⊢[PRAAx] triF)

/-- `2 ∑_{j<N} j + N = N²`. -/
theorem tri (N x : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF idB) N x + ap2 (sumF idB) N x + N ≐ N * N := by
  simpa using inst (Γ := Γ) tri₀ (![N, x] : Fin 2 → PTm k)

/-! ## Bodies with three packed parameters -/

/-- The body reading `1 = L`, `2 = m`, `3 = d` of a four-variable term from the packed
parameter `⟨L, ⟨m, d⟩⟩`. -/
def bd (X : PTm 4) : PTm 2 :=
  Syn.subst ![var 0, fstT (var 1), fstT (sndT (var 1)), sndT (sndT (var 1))] X

theorem bd_at (X : PTm 4) (j L m d : PTm k) :
    Γ ⊢[PRAAx] inst2 (bd X) j (pairT L (pairT m d)) ≐ Syn.subst ![j, L, m, d] X := by
  simpa [inst2, bd, pairVector, pairVectorField] using
    (subst_pairVector_eq (Γ := Γ) X j ![L, m, d])

end LeanProofs.IPRA.Foundations.SumLinear
