import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueChain

/-!
# A large logarithmic derivative from a small value, by a finite search along a chain

Notation of `LargeValueChain`. The data are programs of a datum `x`: the table
`C = table(x)` (a `PTm 1`), the threshold `A = thr(x)` (a `PTm 1`) and the chain
`z_k = point(k, x)` (a `PTm 2`). The decidable test at the node `k` is the Boolean checker of
`|P'(z_k)/P(z_k)| ≤ A` (`GaussianRationalMetric.check`); `largeIndex table thr point N x` is the
least `k < N` where the test fails (bounded search `Search.mu`), and `N` if there is none.

**`large_log_deriv`.** Suppose (with `c₂ = c + 2`, all of `u, v, c, b, f ≥ 1`)

* `|P(z_0)| ≥ u/v` (a margin at the start of the chain, e.g. a grid point that passed its floor);
* `|P(z_N)| ≤ e/f` (the small value: the failed floor at the end of the chain), with
  `e/f < (u c^N)/(v c₂^N)` (hypothesis `gap`);
* the chain stays in the contractive disk `|z| ≤ p/(p+1)` of the coefficient bound `M` and has
  steps `|z_{k+1} - z_k| ≤ a/b` (`chainData`);
* `a·A·c₂ ≤ b` (the step is short against the threshold) and
  `a·K_M·(v c₂)·c₂^N ≤ u·b²·c^N`, `K_M = M(p+1)²·a·(p+1)` (the second-order Taylor remainder of
  each step is paid by the floor).

Then `k = largeIndex …` satisfies `k < N`, `|P(z_k)| ≥ (u c^N)/(v c₂^N)` (in particular
`P(z_k) ≠ 0`) and `|P'(z_k)/P(z_k)| ≥ A`.

Proof: before `k` the logarithmic derivative is tame, so `LargeValueChain.floor_along` keeps
`|P(z_k)| ≥ (u c^k)/(v c₂^k)`; if the search found nothing (`k = N`) this contradicts the small
value at `z_N`; otherwise the test fails at `k`, and by totality of the rational order the
quotient is at least `A`.

**Size of the threshold.** With `ℓ = N·a/b` the length of the chain, the two payments allow
`A ≈ b/(a c₂)` and `(c/c₂)^N ≈ e^{-2N/c₂} = e^{-2Aℓ}` roughly: the theorem gives a point with
`|P'/P| ≥ A` as soon as the small value is below `e^{-2Aℓ}` times the margin at the start (up to
the remainder payment, which is met by taking the steps fine enough). This is the finite form of
`log|P(z_0)| - log|P(z_N)| ≤ ∫_chain |P'/P|`; it is the honest rate: a single small value at a
point does not force a large `P'/P` at that point (`P = z² - ε` at `0`), nor near it without a
margin somewhere (`P ≡ ε`).

Not proved here: all hypotheses above are explicit arguments; for a concrete table they are a
finite check (the margin, the small value and the chain geometry) plus the coefficient bound `M`,
which `PrimeRemainderCauchyScaledCircle.normalized_coefficient_bounds` derives from a cap on a
circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueSearch

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded check checker_boolean checker_reflection
  qnormSq squaredTolerance)
open LargeValueChain (logDeriv chainData tameUpTo floor_along power_ratio)
open LargeValueStep (lower_weaken bound_against_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The decidable test and the search -/

/-- The Boolean test at the node `var 0` of the datum `var 1`: `1` iff
`|P'(z_k)/P(z_k)| ≤ A`. -/
def largeBody (table thr : PTm 1) (point : PTm 2) : PTm 2 :=
  check (logDeriv (inst1 table (var 1)) point) (inst1 thr (var 1)) one

/-- The first node `k < N` where the logarithmic derivative exceeds the threshold (`N` if none). -/
abbrev largeIndex (table thr : PTm 1) (point : PTm 2) (N x : PTm n) : PTm n :=
  Search.mu (largeBody table thr point) N x

theorem body_at (table thr : PTm 1) (point : PTm 2) (i x : PTm n) :
    inst2 (largeBody table thr point) i x =
      check (logDeriv (inst1 table x) (inst2 point i x)) (inst1 thr x) one := by
  simp only [largeBody, inst2, check, subst_ap3, LargeValueChain.subst_logDeriv, subst_inst1,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem shift_inst1 (β : PTm 1) (x : PTm n) : Syn.shift (inst1 β x) = inst1 β (Syn.shift x) := by
  simp only [Syn.shift, subst_inst1]

/-- Before the search index the logarithmic derivative is tame. -/
theorem tame_before (table thr : PTm 1) (point : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] tameUpTo (inst1 table x) (inst1 thr x) point (largeIndex table thr point N x) x := by
  unfold tameUpTo
  refine .allI (.impI ?_)
  rw [shift_inst1, shift_inst1]
  have hlt : (lt (var 0) (Syn.shift (largeIndex table thr point N x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (largeIndex table thr point (Syn.shift N) (Syn.shift x)) := by
    simpa only [Syn.shift, subst_ap2] using
      (Prf.hyp0 : (lt (var 0) (Syn.shift (largeIndex table thr point N x)) :: Γ.map Fm.shift)
        ⊢[PRAAx] lt (var 0) (Syn.shift (largeIndex table thr point N x)))
  have ne := Search.search_minimal (f := largeBody table thr point) hlt
  rw [body_at] at ne
  exact .orE (checker_boolean _ _ _) (.botE _ (.impE ne.wk Prf.hyp0))
    ((checker_reflection _ _ _).wk.iffMp Prf.hyp0)

/-- Where the test fails, the logarithmic derivative is at least the threshold. -/
theorem large_of_failed (L A : PTm n) (h : Γ ⊢[PRAAx] check L A one ≐ zero) :
    Γ ⊢[PRAAx] lower L A one := by
  refine .orE (RationalArgmin.total (qnormSq L) (squaredTolerance A one)) ?_ Prf.hyp0
  have ok : (bounded L A one :: Γ) ⊢[PRAAx] check L A one ≐ one :=
    (checker_reflection L A one).wk.iffMpr Prf.hyp0
  exact .botE _ (succ_ne_zero (a := zero) (ok.eqSymm.eqTrans h.wk))

/-! ## The large value -/

/-- **A large logarithmic derivative by finite search.** See the module documentation. -/
theorem large_log_deriv (table thr : PTm 1) (point : PTm 2) (M p a b c u v N e f x : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds (inst1 table x) M)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hc : Γ ⊢[PRAAx] le one c)
    (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] le one f)
    (chain : Γ ⊢[PRAAx] chainData point p a b N x)
    (start : Γ ⊢[PRAAx] lower (evaluate (inst1 table x) (inst2 point zero x)) u v)
    (small : Γ ⊢[PRAAx] bounded (evaluate (inst1 table x) (inst2 point N x)) e f)
    (gap : Γ ⊢[PRAAx] lt (e*(v*pw (succ (succ c)) N)) (u*pw c N*f))
    (slopePay : Γ ⊢[PRAAx] le (a*inst1 thr x*succ (succ c)) b)
    (remainderPay : Γ ⊢[PRAAx]
      le (a*(M*succ p*succ p*a*succ p)*(v*succ (succ c))*pw (succ (succ c)) N)
        (u*(b*b)*pw c N)) :
    Γ ⊢[PRAAx] lt (largeIndex table thr point N x) N ⋏
      (lower (evaluate (inst1 table x) (inst2 point (largeIndex table thr point N x) x))
          (u*pw c N) (v*pw (succ (succ c)) N) ⋏
        lower (logDeriv (inst1 table x) (inst2 point (largeIndex table thr point N x) x))
          (inst1 thr x) one) := by
  have s := Search.search_spec (Γ := Γ) (f := largeBody table thr point) N zero x
  have hμN : Γ ⊢[PRAAx] le (largeIndex table thr point N x) N := s.andE₁
  have hcc : Γ ⊢[PRAAx] le c (succ (succ c)) := le_trans (le_succ_self c) (le_succ_self (succ c))
  have hc₂ : Γ ⊢[PRAAx] le one (succ (succ c)) := Common.one_le_succ (succ c)
  have floorμ := floor_along (inst1 table x) M point p a b (inst1 thr x) c u v
    (largeIndex table thr point N x) N x hC hu hv hc hb hμN chain (tame_before table thr point N x)
    start slopePay remainderPay
  have fit : Γ ⊢[PRAAx] le ((u*pw c N)*(v*pw (succ (succ c)) (largeIndex table thr point N x)))
      ((u*pw c (largeIndex table thr point N x))*(v*pw (succ (succ c)) N)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (u*v) (power_ratio c (succ (succ c)) _ N hcc hμN))
  have hYN : Γ ⊢[PRAAx] le one (v*pw (succ (succ c)) N) := positive_product _ _ hv (pw_one_le hc₂ N)
  have floorN : Γ ⊢[PRAAx] lower (evaluate (inst1 table x) (inst2 point (largeIndex table thr point N x) x))
      (u*pw c N) (v*pw (succ (succ c)) N) :=
    lower_weaken _ _ _ _ _ hYN (positive_product _ _ hv (pw_one_le hc₂ _)) fit floorμ
  refine .orE (lt_or_eq_of_le hμN) ?_ ?_
  · -- the search found a node below `N`
    have zeroAt : (lt (largeIndex table thr point N x) N :: Γ) ⊢[PRAAx]
        check (logDeriv (inst1 table x) (inst2 point (largeIndex table thr point N x) x))
          (inst1 thr x) one ≐ zero := by
      have z := (s.andE₂.andE₁.wk : (lt (largeIndex table thr point N x) N :: Γ) ⊢[PRAAx] _).impE Prf.hyp0
      rw [body_at] at z
      exact z
    exact .andI Prf.hyp0 (.andI floorN.wk (large_of_failed _ _ zeroAt))
  · -- no node below `N`: the floor at `z_N` contradicts the small value
    have atN : ((largeIndex table thr point N x ≐ N) :: Γ) ⊢[PRAAx]
        evaluate (inst1 table x) (inst2 point (largeIndex table thr point N x) x) ≐
          evaluate (inst1 table x) (inst2 point N x) := by
      ipra_congr (evaluate (var 0) (inst2 point (var 1) (var 2)) : PTm 3)
        with [Prf.eqRefl (inst1 table x), Prf.hyp0, Prf.eqRefl x]
    exact bound_against_lower _ e f (u*pw c N) (v*pw (succ (succ c)) N) _ hf.wk hYN.wk small.wk
      (lower_congr atN (.eqRefl _) (.eqRefl _) floorN.wk) gap.wk

#print axioms large_log_deriv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LargeValueSearch
