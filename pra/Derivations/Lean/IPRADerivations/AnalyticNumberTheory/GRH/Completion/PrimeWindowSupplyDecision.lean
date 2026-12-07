import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowSupplyReduction

/-!
# Deciding whether a closed interval contains a prime of the progression

The existence statement `intervalAvailable Q lo hi` is decided by the bounded search
`selectInterval Q lo hi`: either the search returns a prime `p ≡ 1 (mod Q)` in `[lo, hi]`, or no
such prime exists (`interval_decision`). Hence the existence statement follows from a refutation of
the empty interval (`interval_available_of_refutation`), and the supply of primes in dyadic windows
with a free start follows from a refutation of an empty window under the two range hypotheses
(`start_supply_of_refutation`). An argument by contradiction, such as a contour estimate that is
violated when a window contains no prime of the progression, is therefore sufficient for
`startSupply`.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyDecision

open_ipra
open PrincipalLevelPrimeWindowScan (intervalAvailable intervalRow selectInterval
  select_interval_spec subst_selectInterval)
open PrimeWindowSupplyReduction (interval_available_intro startSupply subst_intervalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- No prime `p ≡ 1 (mod Q)` lies in the closed interval `[lo, hi]`. -/
def intervalEmpty (Q lo hi : PTm n) : Fm PTm n :=
  .all (neg (intervalRow (var 0) (Syn.shift Q) (Syn.shift lo) (Syn.shift hi)))

/-- An empty interval contains no prime of the progression. -/
theorem interval_empty_at (Q lo hi p : PTm n) (empty : Γ ⊢[PRAAx] intervalEmpty Q lo hi)
    (row : Γ ⊢[PRAAx] intervalRow p Q lo hi) : Γ ⊢[PRAAx] Fm.bot := by
  have none : Γ ⊢[PRAAx] neg (intervalRow p Q lo hi) := by
    ipra_elim empty at p using [intervalEmpty, neg, subst_intervalRow]
  exact none.impE row

/-- If the bounded search does not return a prime of the progression in the interval, the
interval is empty. -/
theorem interval_empty_of_select (Q lo hi : PTm n)
    (h : Γ ⊢[PRAAx] neg (intervalRow (selectInterval Q lo hi) Q lo hi)) :
    Γ ⊢[PRAAx] intervalEmpty Q lo hi := by
  refine .allI (.impI ?_)
  let ψ := intervalRow (var 0) (Syn.shift Q) (Syn.shift lo) (Syn.shift hi)
  have row : (ψ :: Γ.map Fm.shift) ⊢[PRAAx] ψ := Prf.hyp0
  have found := select_interval_spec (Syn.shift Q) (Syn.shift lo) (Syn.shift hi)
    (interval_available_intro _ _ _ (var 0) row)
  have h' : (ψ :: Γ.map Fm.shift) ⊢[PRAAx]
      neg (intervalRow (selectInterval (Syn.shift Q) (Syn.shift lo) (Syn.shift hi))
        (Syn.shift Q) (Syn.shift lo) (Syn.shift hi)) := by
    simpa only [Fm.shift, Syn.shift, neg, Fm.subst_imp, Fm.subst_bot, subst_intervalRow,
      subst_selectInterval] using h.shift.wk (ψ := ψ)
  exact h'.impE found

private theorem and_em {φ ψ : Fm PTm n} (h₁ : Γ ⊢[PRAAx] φ ⋎ neg φ) (h₂ : Γ ⊢[PRAAx] ψ ⋎ neg ψ) :
    Γ ⊢[PRAAx] (φ ⋏ ψ) ⋎ neg (φ ⋏ ψ) := by
  refine .orE h₁ ?_ (.orI₂ (.impI (.impE Prf.hyp1 (Prf.andE₁ Prf.hyp0))))
  refine .orE h₂.wk ?_ (.orI₂ (.impI (.impE Prf.hyp1 (Prf.andE₂ Prf.hyp0))))
  exact .orI₁ (.andI Prf.hyp1 Prf.hyp0)

private theorem le_em (a c : PTm n) : Γ ⊢[PRAAx] le a c ⋎ neg (le a c) :=
  eq_or_ne (monus a c) zero

/-- The four conditions on a candidate prime are decidable. -/
theorem interval_row_decision (Q lo hi p : PTm n) :
    Γ ⊢[PRAAx] intervalRow p Q lo hi ⋎ neg (intervalRow p Q lo hi) :=
  and_em (le_em _ _) (and_em (eq_or_ne _ _) (and_em (le_em _ _) (le_em _ _)))

/-- A closed interval contains a prime of the progression or it contains none. -/
theorem interval_decision (Q lo hi : PTm n) :
    Γ ⊢[PRAAx] intervalAvailable Q lo hi ⋎ intervalEmpty Q lo hi := by
  let p := selectInterval Q lo hi
  refine .orE (interval_row_decision Q lo hi p) ?_ ?_
  · exact .orI₁ (interval_available_intro Q lo hi p Prf.hyp0)
  · exact .orI₂ (interval_empty_of_select Q lo hi Prf.hyp0)

/-- Existence of a prime of the progression in an interval follows from a refutation of the empty
interval. -/
theorem interval_available_of_refutation (Q lo hi : PTm n)
    (refute : (intervalEmpty Q lo hi :: Γ) ⊢[PRAAx] Fm.bot) :
    Γ ⊢[PRAAx] intervalAvailable Q lo hi :=
  .orE (interval_decision Q lo hi) Prf.hyp0 (.botE _ refute)

/-- The supply of primes in dyadic windows with a free start follows from a refutation of an empty
window: in the context of the two range hypotheses on the start `L = var 0` and of the hypothesis
that `[L, 2^W·L]` contains no prime `p ≡ 1 (mod Q)`, derive falsity. -/
theorem start_supply_of_refutation (Q W E : PTm n)
    (refute : (intervalEmpty (Syn.shift Q) (var 0) (pw two (Syn.shift W)*var 0) ::
      le (var 0) (pw two (pw (Syn.shift W) (Syn.shift E))) ::
      le (pw two (Syn.shift W)) (var 0) :: Γ.map Fm.shift) ⊢[PRAAx] Fm.bot) :
    Γ ⊢[PRAAx] startSupply Q W E :=
  .allI (.impI (.impI (interval_available_of_refutation _ _ _ refute)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowSupplyDecision
