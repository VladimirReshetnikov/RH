import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.SymmetricProduct
import IPRADerivations.Topology.CollisionScales
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockChain

/-!
# The harmonic budget and the logarithm absorption (`riemann_ipra_prime_criteria_2026-11-20`, `thm:powerdivisor`)

Packet: `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`, `new-growth.tex`, proof of Theorem
`thm:powerdivisor`: "The sum of the absolute values up to `2^j` is at most `(j+1)X` … In each subsequent block
`2^j < d ≤ 2^{j+1}`, every term satisfies `2^j|t_d| ≤ X` and there are `2^j` terms. Add those inequalities and
cancel the positive factor `2^j`." and "write `ℓ = kz + s` with `s < k`. Since `z + 1 ≤ 2^z`, we have
`ℓ + 2 ≤ 2k(z+1) ≤ 2k 2^z`. Raising to the `k`th power and using `kz ≤ ℓ` yields `(ℓ+2)^k ≤ (2k)^k N`."

For a body `v(i, z)` with `(i+1) v(i, z) ≤ X` for every `i` (`Budget`):

* `block_tail`: `M · Σ_{i<M} v(M + i) ≤ M · X` (every term of the block has weight `≥ M`);
* `dyadic_budget`: `Σ_{i<2^e} v(i) ≤ (e+1) X`, by quantifier-free induction on `e`, splitting `2^{e+1} = 2^e + 2^e`
  and cancelling `2^e ≥ 1` in `block_tail` (`mul_le_cancel`);
* `budget_below`: the cut-off form used by the theorem: if `(i+1) u(i, y) ≤ X` only for `i < N` and `N ≤ 2^e`, then
  `Σ_{i<N} u(i, y) ≤ (e+1) X` (the masked body `u(i, y)·sg(N ∸ i)` satisfies `Budget`);
* `log_absorb`: `(e+2)^k ≤ (2k)^k 2^e` for `k ≥ 1`, through `e = kz + s` (`div_mod_at`), `z + 1 ≤ 2^z`
  (`lt_pw_two`), `(ab)^k = a^k b^k` (`pw_mul_base`), `(2^z)^k = 2^{zk}` (`pw_mul`) and `zk ≤ e` (`pw_le_exp`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerBudget

open_ipra exports
open LeanProofs.IPRA.Probability.Lotus (cmB inst2_cmB sum_const_mul)
open LeanProofs.IPRA.Foundations.IntervalPacking (sg_one_of_lt)
open LeanProofs.IPRA.Topology.CollisionScales (lt_pw_two)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Signum (sg sg_zero)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias mul_one' := Common.mul_one_right

/-! ## The dyadic budget -/

section Dyadic

variable (v : PTm 2)

/-- The hypothesis `(i+1) v(i, z) ≤ X` for every `i`. -/
abbrev Budget (z X : PTm n) : Fm PTm n :=
  Fm.all (le (succ (var 0) * inst2 v (var 0) (Syn.shift z)) (Syn.shift X))

theorem budget_shift (z X : PTm n) : Fm.shift (Budget v z X) = Budget v (Syn.shift z) (Syn.shift X) := by
  ipra_ind_simp [Budget, Fm.shift, Fm.subst_all, subst_le, Syn.up_zero, subst_inst2, subst_up_shift_pal]
  rfl

theorem budget_at {z X : PTm n} (hv : Γ ⊢[PRAAx] Budget v z X) (t : PTm n) :
    Γ ⊢[PRAAx] le (succ t * inst2 v t z) X := by
  simpa [Budget, subst_le, Syn.subst_inst_shift] using Prf.allE t hv

/-- Every term of the block `[M, 2M)` has weight at least `M`: `M · Σ_{i<M} v(M + i) ≤ M · X`. -/
theorem block_tail {z X : PTm n} (hv : Γ ⊢[PRAAx] Budget v z X) (M : PTm n) :
    Γ ⊢[PRAAx] le (M * ap2 (sumF (offB v)) M (pairT M z)) (M * X) := by
  refine le_congr (sum_const_mul (Γ := Γ) (offB v) M M (pairT M z)) (.eqRefl _) (sum_le_const (cmB (offB v)) (.allI (.impI ?_)))
  have hv' := hv.shift; rw [budget_shift] at hv'
  rw [show Syn.shift (pairT M (pairT M z)) = pairT (Syn.shift M) (pairT (Syn.shift M) (Syn.shift z)) by
    simp [Syn.shift], inst2_cmB, inst2_offB]
  exact le_congr (congrMul (fst_pair _ _)
      (congrInst2 v (congrAdd (Prf.fstE (snd_pair _ _)) (.eqRefl _)) (Prf.sndE (snd_pair _ _)))).eqSymm (.eqRefl _)
    (le_trans (mul_le_mul_right _ (by ipra_le 𝔞 (var 0) + 1)) (budget_at v hv'.wk (Syn.shift M + var 0)))

/-- `Σ_{i<2^e} v(i, z) ≤ (e+1) X`. -/
theorem dyadic_budget {z X : PTm n} (hv : Γ ⊢[PRAAx] Budget v z X) (e : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF v) (pw two e) z) (succ e * X) := by
  have hall : Γ ⊢[PRAAx] Fm.all (le (ap2 (sumF v) (pw two (var 0)) (Syn.shift z)) (succ (var 0) * Syn.shift X)) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_ap2]
    · have s1 : Γ ⊢[PRAAx] ap2 (sumF v) (pw two zero) z ≐ ap2 (sumF v) one z := congrAp2 (sumF v) (pw_zero two) (.eqRefl _)
      have s2 : Γ ⊢[PRAAx] ap2 (sumF v) one z ≐ ap2 (sumF v) zero z + inst2 v zero z := sum_succ v zero z
      ipra_le sl (budget_at v hv zero) with -natEq s1 - natEq s2 - natEq (sum_zero v z)
    · let P : PTm (n + 1) := pw two (var 0)
      let Δ : List (Fm PTm (n + 1)) := le (ap2 (sumF v) P (Syn.shift z)) (succ (var 0) * Syn.shift X) :: Γ.map Fm.shift
      have hv' := hv.shift; rw [budget_shift] at hv'
      have hP : Δ ⊢[PRAAx] P ≐ succ (pred P) := pos_of_one_le (one_le_pw' (by ipra_le 1) _)
      have tl := mul_le_cancel (le_congr (congrMul hP (.eqRefl _)) (congrMul hP (.eqRefl _))
        (block_tail v (hv'.wk : Δ ⊢[PRAAx] _) P))
      ipra_le sl (Prf.hyp0 : Δ ⊢[PRAAx] _) + sl tl with
        -natEq ((congrAp2 (sumF v) ((pw_succ two (var 0)).eqTrans (by ipra_ring)) (.eqRefl _)).eqTrans
          (sum_split v P P (Syn.shift z)))
  simpa [subst_le, Syn.subst_inst_shift] using Prf.allE e hall

end Dyadic

/-! ## The cut-off budget -/

section Cutoff

variable (u : PTm 2)

/-- The masked body `u(i, y) · sg(N ∸ i)` over `0 = i`, `1 = ⟨N, y⟩`. -/
def maskB : PTm 2 := Syn.subst ![var 0, sndT (var 1)] u * sg (monus (fstT (var 1)) (var 0))

theorem inst2_maskB (i P : PTm n) : inst2 (maskB u) i P = inst2 u i (sndT P) * sg (monus (fstT P) i) := by
  simp only [inst2, maskB, PTm.subst_mul, PTm.subst_monus, subst_reindex2]; simp

theorem maskB_at (i N y : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskB u) i (pairT N y) ≐ inst2 u i y * sg (monus N i) := by
  rw [inst2_maskB]
  exact congrMul (congrInst2 u (.eqRefl _) (snd_pair _ _)) (congrSg (congrMonus (fst_pair _ _) (.eqRefl _)))

/-- The hypothesis `(i+1) u(i, y) ≤ X` for every `i < N`. -/
abbrev BudgetBelow (N y X : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ le (succ (var 0) * inst2 u (var 0) (Syn.shift y)) (Syn.shift X))

theorem mask_budget {N y X : PTm n} (hu : Γ ⊢[PRAAx] BudgetBelow u N y X) :
    Γ ⊢[PRAAx] Budget (maskB u) (pairT N y) X := by
  refine .allI ?_
  rw [show Syn.shift (pairT N y) = pairT (Syn.shift N) (Syn.shift y) by simp [Syn.shift]]
  have hm := maskB_at (Γ := Γ.map Fm.shift) u (var 0) (Syn.shift N) (Syn.shift y)
  exact .orE (lt_or_le (var 0) (Syn.shift N))
    (le_congr (congrMul (.eqRefl _) (hm.wk.eqTrans ((congrMul (.eqRefl _) (sg_one_of_lt Prf.hyp0)).eqTrans (mul_one' _)))).eqSymm
      (.eqRefl _) (Prf.impE hu.allOpen.wk Prf.hyp0))
    (le_congr (mul_eq_zero_of_right (hm.wk.eqTrans (mul_eq_zero_of_right ((congrSg Prf.hyp0).eqTrans sg_zero)))).eqSymm
      (.eqRefl _) (by ipra_le 𝔞 (Syn.shift X)))

/-- `Σ_{i<N} u(i, y) ≤ (e+1) X` when `(i+1) u(i, y) ≤ X` for `i < N` and `N ≤ 2^e`. -/
theorem budget_below {N y X e : PTm n} (hu : Γ ⊢[PRAAx] BudgetBelow u N y X) (hN : Γ ⊢[PRAAx] le N (pw two e)) :
    Γ ⊢[PRAAx] le (ap2 (sumF u) N y) (succ e * X) := by
  have eq : Γ ⊢[PRAAx] ap2 (sumF u) N y ≐ ap2 (sumF (maskB u)) N (pairT N y) := by
    refine sum_congr_bounded u (maskB u) y (pairT N y) N (.allI (.impI ?_))
    rw [show Syn.shift (pairT N y) = pairT (Syn.shift N) (Syn.shift y) by simp [Syn.shift]]
    exact ((maskB_at u (var 0) (Syn.shift N) (Syn.shift y)).eqTrans
      ((congrMul (.eqRefl _) (sg_one_of_lt Prf.hyp0)).eqTrans (mul_one' _))).eqSymm
  ipra_le sl (dyadic_budget (maskB u) (mask_budget u hu) e) +
    𝔞 (ap2 (sumF (offB (maskB u))) (monus (pw two e) N) (pairT N (pairT N y))) with
    natEq ((congrAp2 (sumF (maskB u)) (eq_add_of_le hN) (.eqRefl (pairT N y))).eqTrans
      (sum_split (Γ := Γ) (maskB u) N (monus (pw two e) N) (pairT N y))) - natEq eq

end Cutoff

/-! ## Absorbing the logarithm -/

/-- `(e+2)^k ≤ (2k)^k 2^e` for `k ≥ 1`. -/
theorem log_absorb {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) (e : PTm n) :
    Γ ⊢[PRAAx] le (pw (e + two) k) (pw (two * k) k * pw two e) := by
  let q := quo e k
  have d := div_mod_at (Γ := Γ) (x := e) (y := k) (c := pred k) (pos_of_one_le hk)
  exact le_trans (pw_le_pw k (by ipra_le sl d.andE₂ + sl hk + 𝔞 (k * q) with -natEq d.andE₁))
    (le_congr ((pw_mul_base (two * k) (succ q) k).eqTrans (mul_comm _ _)).eqSymm (mul_comm _ _)
      (mul_le_mul_right _ (le_trans (pw_le_pw k (lt_pw_two q))
        (le_congr (pw_mul two q k).eqSymm (.eqRefl _)
          (pw_le_exp (c := two) (pos_of_one_le (by ipra_le 1)) (by ipra_le 𝔞 (rem e k) with natEq d.andE₁))))))

end LeanProofs.IPRA.AnalyticNumberTheory.PowerBudget
