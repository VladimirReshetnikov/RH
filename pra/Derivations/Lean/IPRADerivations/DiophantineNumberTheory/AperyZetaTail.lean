import IPRADerivations.Core.OrderCertificates
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.Core.BinderTactics

/-!
# Finite zeta tails

Packet: `diophantine-number-theory/apery_ipra`, `apery_ipra.tex`, Lemma `lem:zeta-tail` ("Finite zeta tails"):
for `T ≥ M ≥ 1`, `0 ≤ Z_T − Z_M ≤ 1/(2M²)`, where `Z_N = ∑_{t ≤ N} 1/t³`. "For `t ≥ 2`,
`1/t³ ≤ ½ (1/(t−1)² − 1/t²)`. After multiplication by `2t³(t−1)²`, the difference of the right numerator and
the left numerator is `3t − 2 ≥ 0`. Sum from `t = M+1` to `T`; the right side telescopes."

Denominators are cleared by a common multiple `F` with exact quotients (the convention of
`Analysis/BaselAverages`): `u(i) = F/(M+1+i)³` and `v(i) = F/(2(M+i)²)`, given by the equations
`(M+1+i)³ u(i) = F` and `2 (M+i)² v(i) = F`.

* `term_le`: from `t³ q = F`, `2t² p = F`, `2s² p' = F` with `t = s + 1`, `s ≥ 1`: `q + p ≤ p'`
  (the slack after multiplying by `W = 2t³s²` is `F (3s + 1)`, the paper's `3t − 2`; then `W` is cancelled);
* `telescope` (generic): if `u(i) + v(i+1) ≤ v(i)` for `i < r`, then `∑_{i<r} u(i) + v(r) ≤ v(0)`;
* `zeta_tail` (`eq:zeta-tail`, with `T = M + r`): `2M² ∑_{i<r} u(i) ≤ F`, i.e.
  `Z_T − Z_M ≤ 1/(2M²)`; nonnegativity is that of natural numbers.
-/

namespace LeanProofs.IPRA.DiophantineNumberTheory.AperyZetaTail

open_ipra exports

variable {k : ℕ} {Γ : List (Fm PTm k)}

set_option hygiene false in

local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

@[simp] theorem subst_two' {m : ℕ} (σ : Fin k → PTm m) : Syn.subst σ (two : PTm k) = two := by
  simp only [two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- One term: `t³ q = F`, `2t² p = F`, `2s² p' = F` with `t = s + 1` and `s ≥ 1` give `q + p ≤ p'`. -/
theorem term_le {s q p p' F : PTm k} (hs : Γ ⊢[PRAAx] le one s)
    (hq : Γ ⊢[PRAAx] succ s * succ s * succ s * q ≐ F) (hp : Γ ⊢[PRAAx] two * succ s * succ s * p ≐ F)
    (hp' : Γ ⊢[PRAAx] two * s * s * p' ≐ F) : Γ ⊢[PRAAx] le (q + p) p' := by
  -- `W = 2 t³ s² ≥ 1`
  have ht : Γ ⊢[PRAAx] le one (succ s) := by ipra_le 𝔞 s
  have hW : Γ ⊢[PRAAx] le one (two * (succ s * succ s * succ s) * (s * s)) := by
    have a := le_mul_mono (le_mul_mono ht ht) ht
    have b := le_mul_mono hs hs
    have c := le_mul_mono a b
    ipra_le 2 * sl c + 1
  refine .orE (zero_or_succ (two * (succ s * succ s * succ s) * (s * s))) ?_ ?_
  · ipra_branch h0 with [hW]
    exact not_succ_le_self zero _ (le_congr (.eqRefl _) h0 hW)
  · ipra_branch hw with [hq, hp, hp']
    refine mul_le_cancel (d' := pred (two * (succ s * succ s * succ s) * (s * s))) ?_
    have ew := natEq hw; have eq := natEq hq; have ep := natEq hp; have ep' := natEq hp'
    ipra_le 𝔟 F * (3 * 𝔟 s + 1) using
      linear_combination (𝔟 p - 𝔟 p' + 𝔟 q) * ew - (2 * 𝔟 s * 𝔟 s) * eq -
        (𝔟 s * 𝔟 s * 𝔟 s + 𝔟 s * 𝔟 s) * ep + ((𝔟 s + 1) * (𝔟 s + 1) * (𝔟 s + 1)) * ep'

/-- Generic telescoping: `u(i) + v(i+1) ≤ v(i)` for `i < r` gives `∑_{i<r} u(i) + v(r) ≤ v(0)`. -/
theorem telescope (u v : PTm 2) {x r : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (Syn.var 0) (Syn.shift r) ⟶
      le (inst2 u (Syn.var 0) (Syn.shift x) + inst2 v (succ (Syn.var 0)) (Syn.shift x))
        (inst2 v (Syn.var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF u) r x + inst2 v r x) (inst2 v zero x) := by
  ipra_qfind_upto r with
    (le (ap2 (sumF u) (Syn.var 0) (Syn.shift x) + inst2 v (Syn.var 0) (Syn.shift x))
      (inst2 v zero (Syn.shift x))) (le_QF _ _)
  · ipra_le 0 using rw [natEq (sum_zero (Γ := Γ) u x)]; ipra_simps; ring
  · ipra_step [ih, hlt]
    have st := h.allOpen.wk.wk.impE hlt
    simp only [Syn.shift] at st
    ipra_le sl ih + sl st using rw [natEq (sum_succ' u (Syn.var 0) _)]; ipra_simps; ring

/-- `eq:zeta-tail` with `M = M' + 1`, `T = M + r`: if `(M+1+i)³ u(i) = F` for `i < r` and
`2 (M+i)² v(i) = F` for `i ≤ r`, then `2M² ∑_{i<r} u(i) ≤ F`, i.e. `Z_T − Z_M ≤ 1/(2M²)`. -/
theorem zeta_tail (u v : PTm 2) {x r M' F : PTm k}
    (hu : Γ ⊢[PRAAx] Fm.all (lt (Syn.var 0) (Syn.shift r) ⟶
      succ (succ (Syn.shift M') + Syn.var 0) * succ (succ (Syn.shift M') + Syn.var 0) *
        succ (succ (Syn.shift M') + Syn.var 0) * inst2 u (Syn.var 0) (Syn.shift x) ≐ Syn.shift F))
    (hv : Γ ⊢[PRAAx] Fm.all (le (Syn.var 0) (Syn.shift r) ⟶
      two * (succ (Syn.shift M') + Syn.var 0) * (succ (Syn.shift M') + Syn.var 0) *
        inst2 v (Syn.var 0) (Syn.shift x) ≐ Syn.shift F)) :
    Γ ⊢[PRAAx] le (two * succ M' * succ M' * ap2 (sumF u) r x) F := by
  have step : Γ ⊢[PRAAx] Fm.all (lt (Syn.var 0) (Syn.shift r) ⟶
      le (inst2 u (Syn.var 0) (Syn.shift x) + inst2 v (succ (Syn.var 0)) (Syn.shift x))
        (inst2 v (Syn.var 0) (Syn.shift x))) := by
    ipra_enter [hl] with [hv]
    refine term_le ?_ (by simpa only [Syn.shift] using hu.allOpen.wk.impE hl)
      ((congrMul (congrMul (congrMul (.eqRefl _) (add_succ _ _).eqSymm) (add_succ _ _).eqSymm) (.eqRefl _)).eqTrans ?_) ?_
    · ipra_le 𝔟 (Syn.subst (fun i => var i.succ) M') + 𝔟 (Syn.var 0)
    · ipra_elim hv at (succ (Syn.var 0)) with [hl] using [Syn.subst_subst, lt]
    · ipra_elim hv at (Syn.var 0) with [le_trans (le_succ_self _) hl] using [Syn.subst_subst]
  have t := telescope u v step
  have h0 : Γ ⊢[PRAAx] two * (succ M' + zero) * (succ M' + zero) * inst2 v zero x ≐ F := by
    ipra_elim hv at zero with [zero_le r]
  have e0 := natEq h0
  ipra_le 2 * (𝔞 M' + 1) * (𝔞 M' + 1) * sl t + 2 * (𝔞 M' + 1) * (𝔞 M' + 1) * 𝔞 (inst2 v r x) using
    linear_combination -e0

end LeanProofs.IPRA.DiophantineNumberTheory.AperyZetaTail
