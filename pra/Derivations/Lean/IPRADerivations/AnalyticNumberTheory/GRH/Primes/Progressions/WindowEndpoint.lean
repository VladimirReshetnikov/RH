import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ProgressionEndpoint
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The exact prime-product window for GRH in iPRA

At the literal inputs `m = d + 1`, `n = t + 100`, let `A` be the compiled allowance,
`k = 2 b(A_m(n))`, and `T = floor(sqrt(n A²))`. The matrix of `RiemannIPRA.GRH` is equivalent to

    2^(k ∸ T) ≤ A_m(2n) < 2^(k + T + 1).

Here `b` is the binary floor logarithm and `∸` is truncated subtraction. This ports the
exact window of the translation report's `artifacts/part-10/arithmetic/ExactWindow.lean`
to the library's compiled product and proof calculus. The degree budget and the elementary
cutoff bound give the same equivalence with the window required only on `largeRange`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_le le_absd_l le_absd_r)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem outer_factor_one_le (p : PTm k) (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] le (succ zero) (bodyAt outerBody p w) := by
  ipra_rw [readOuter]
  ipra_rcases zero_or_succ (ap1 primeCode p) as h0 | hs
  · ipra_rw [ite_of_zero h0]
    exact le_refl _
  · have hp := le_trans le_one_two (test_facts (Common.one_le_of_pos hs)).andE₁
    ipra_rw [ite_of_succ hs]
    refine agg_prod_one_le innerBody (Fin.cases p w) (blog (w 4)) ?_
    ipra_rw [readInner]
    exact one_le_ite (pw_one_le (Order.shift_one_le hp).wk _) (le_refl _)

/-- The literal nested prime product is positive at every input. -/
theorem primeProduct_one_le (w : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] le (succ zero) (app primeProduct w) :=
  le_congr (.eqRefl _) (readPrimeProduct w).eqSymm
    (agg_prod_one_le outerBody w (w 4 + num 1)
      (outer_factor_one_le (var 0) (fun i => Syn.shift (w i))))

/-- The actual prime product at the upper cutoff. -/
abbrev windowProduct (d t : PTm k) : PTm k :=
  app primeProduct (five (degreeTm d) zero zero (succ zero) (num 2 * cutoffTm t))

/-- The center `2 b(A_m(n))` in binary exponent coordinates. -/
abbrev windowCenter (d t : PTm k) : PTm k := loTm d t + loTm d t

/-- The full integer radius from the square budget in the compiled excess. -/
abbrev windowRadius (d t : PTm k) : PTm k :=
  isqrt (cutoffTm t * (budgetTm d t * budgetTm d t))

/-- The exact half-open integer window. -/
abbrev exactWindow (d t : PTm k) : Fm PTm k :=
  le (pw (num 2) (monus (windowCenter d t) (windowRadius d t))) (windowProduct d t) ⋏
  lt (windowProduct d t) (pw (num 2) (succ (windowCenter d t + windowRadius d t)))

private theorem window_product_floor (d t : PTm k) :
    Γ ⊢[PRAAx] le (pw (num 2) (hiTm d t)) (windowProduct d t) ⋏
      lt (windowProduct d t) (pw (num 2) (succ (hiTm d t))) := by
  have read := readLogProduct (Γ := Γ) (degreeTm d) (num 2 * cutoffTm t)
  have pos := Common.pos_of_one_le
    (primeProduct_one_le (Γ := Γ) (five (degreeTm d) zero zero (succ zero) (num 2 * cutoffTm t)))
  ipra_rw [read]
  exact .andI (blog_le_of_succ pos) (lt_blog_all _)

private theorem le_root_of_sq_le {a B : PTm k} (h : Γ ⊢[PRAAx] le (a * a) B) :
    Γ ⊢[PRAAx] le a (isqrt B) := by
  ipra_rcases lt_or_le (isqrt B) a as hlt | hle with [h]
  · exact le_lt_absurd _ (le_trans (sq_le_sq (by ipra_le! with [hlt])) h) (lt_isqrt_succ_sq B)
  · exact hle

/-- A vanishing excess places the literal product in the exact window. -/
theorem window_of_excess (d t : PTm k)
    (h : Γ ⊢[PRAAx] app excess (five d zero zero (succ zero) t) ≐ zero) :
    Γ ⊢[PRAAx] exactWindow d t := by
  have gap := le_root_of_sq_le ((readExcess d t).eqSymm.eqTrans h)
  have upper := le_trans (le_absd_l (hiTm d t) (windowCenter d t)) (add_le_add_left _ gap)
  have lower := le_trans (le_absd_r (hiTm d t) (windowCenter d t)) (add_le_add_left _ gap)
  have floor := window_product_floor (Γ := Γ) d t
  exact .andI (le_trans (pw_le_pw_exp le_one_two (Order.monus_le_of_le_add (by ipra_le! with [lower]))) floor.andE₁)
    (lt_of_lt_of_le floor.andE₂ (pw_le_pw_exp le_one_two (Order.succ_le_succ upper)))

/-- Both exact window inequalities imply the original excess equation, including at the endpoints. -/
theorem excess_of_window (d t : PTm k) (h : Γ ⊢[PRAAx] exactWindow d t) :
    Γ ⊢[PRAAx] app excess (five d zero zero (succ zero) t) ≐ zero := by
  have floor := window_product_floor (Γ := Γ) d t
  have upper := le_of_pw_two_lt_succ (lt_of_le_of_lt floor.andE₁ h.andE₂)
  have left := le_of_pw_two_lt_succ (lt_of_le_of_lt h.andE₁ floor.andE₂)
  have lower := le_trans (Common.le_add_monus (windowCenter d t) (windowRadius d t))
    (add_le_add_left _ left)
  have gap := absd_le upper (by ipra_le! with [lower])
  exact (readExcess d t).eqTrans (le_trans (sq_le_sq gap) (isqrt_le _))

/-- The exact window under the original two offset binders. -/
abbrev windowSentence : Fm PTm 0 := .all (.all (exactWindow (var 1) (var 0)))

/-- The exact window only at cutoffs outside the elementary range. -/
abbrev largeWindowSentence : Fm PTm 0 :=
  .all (.all (largeRange ⟶ exactWindow (var 1) (var 0)))

theorem exact_window_equiv : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    (RiemannIPRA.GRH ⟶ windowSentence) ⋏ (windowSentence ⟶ RiemannIPRA.GRH) := by
  refine .andI (.impI (.allI (.allI ?_))) (.impI (.allI (.allI ?_)))
  · exact window_of_excess _ _
      (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := RiemannIPRA.GRH)).allOpen.allOpen
  · exact excess_of_window _ _
      (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := windowSentence)).allOpen.allOpen

private theorem excess_in_elementary_range (d t : PTm k)
    (h : Γ ⊢[PRAAx] le (cutoffTm t) (wideK (degreeTm d) * wideK (degreeTm d))) :
    Γ ⊢[PRAAx] app excess (five d zero zero (succ zero) t) ≐ zero := by
  have hdeg := degree_of_factor (factor_of_word factor_word_bound)
  have gap := absd_le (wide_forward hdeg d t h) (wide_backward hdeg d t h)
  exact (readExcess d t).eqTrans (excess_zero_of_gap gap (isqrt_le _))

/-- The omitted cutoffs are settled by the checked degree budget and elementary bound. -/
theorem exact_large_window_equiv : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    (RiemannIPRA.GRH ⟶ largeWindowSentence) ⋏ (largeWindowSentence ⟶ RiemannIPRA.GRH) := by
  refine .andI (.impI (.allI (.allI (.impI ?_)))) (.impI (.allI (.allI ?_)))
  · exact window_of_excess _ _
      (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := RiemannIPRA.GRH)).allOpen.allOpen.wk
  · have window :=
      (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := largeWindowSentence)).allOpen.allOpen
    ipra_rcases lt_or_le (wideK (degreeTm (var 1 : PTm 2)) * wideK (degreeTm (var 1))) (cutoffTm (var 0))
      as hlt | hle with [window]
    · exact excess_of_window _ _ (.impE window hlt)
    · exact excess_in_elementary_range _ _ hle

/-- An iPRA derivation of the remaining quantifier-free window gives the closed judgment. -/
theorem grh_of_large_window
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ exactWindow (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  .impE exact_large_window_equiv.andE₂ (.allI (.allI h))

/-- A classical-PRA derivation of the same quantifier-free premise also suffices. -/
theorem grh_of_classical_large_window
    (h : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ exactWindow (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_large_window (qf_conservative ⟨lt_QF _ _, le_QF _ _, lt_QF _ _⟩ h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
