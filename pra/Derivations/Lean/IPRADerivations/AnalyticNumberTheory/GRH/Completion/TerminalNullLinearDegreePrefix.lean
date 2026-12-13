import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreePower

/-! Accumulate the powers of the sparse linear forms. The degree
of every prefix is bounded by the total for all slots. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_prefix_zero (M m A T U : PTm n) :
    let H := pw (succ T) U
    Γ ⊢[PRAAx] degreeSupport (linearPrefix M m (succ T) H A zero)
      (totalDegree A zero * H) T U (totalDegree A zero) := by
  intro H
  ipra_rw [linear_prefix_zero M m (succ T) H A,degree_zero A,zero_mul H]
    using [subst_degreeSupport]
  exact degree_support_unit _ _

theorem degree_prefix_next (M m A T U i : PTm n)
    (h : Γ ⊢[PRAAx] rowInRange M m i U)
    (room : Γ ⊢[PRAAx] le (totalDegree A (succ i)) T)
    (prev : Γ ⊢[PRAAx] degreeSupport (linearPrefix M m (succ T) (pw (succ T) U) A i)
      (totalDegree A i * pw (succ T) U) T U (totalDegree A i)) :
    let H := pw (succ T) U
    Γ ⊢[PRAAx] degreeSupport (linearPrefix M m (succ T) H A (succ i))
      (totalDegree A (succ i) * H) T U (totalDegree A (succ i)) := by
  intro H
  have step := le_congr (degree_succ A i) (.eqRefl _) room
  have factor := linear_power_support M m A i T U h (le_trans (le_add_left _ _) step)
  ipra_rw [linear_prefix_step M m (succ T) H A i,degree_succ A i,add_mul]
    using [subst_degreeSupport]
  exact degree_support_product _ _ _ _ _ _ _ _ prev factor step

theorem linear_prefix_support (M m A T U N i : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (room : Γ ⊢[PRAAx] le (totalDegree A N) T) (hi : Γ ⊢[PRAAx] le i N) :
    let H := pw (succ T) U
    Γ ⊢[PRAAx] degreeSupport (linearPrefix M m (succ T) H A i)
      (totalDegree A i * H) T U (totalDegree A i) := by
  change Γ ⊢[PRAAx] boundedDegree (linearPrefix M m (succ T) (pw (succ T) U) A i)
    (totalDegree A i * pw (succ T) U) T U (totalDegree A i)
  ipra_binduct_upto i using [subst_boundedDegree,subst_linearPrefix,totalDegree]
  · exact degree_prefix_zero M m A T U
  · ipra_step [ih,hs] with [room,hi] using [subst_boundedDegree,subst_linearPrefix,totalDegree]
    ipra_scope j sh Δ
    have hj := le_trans hs hi
    exact degree_prefix_next (sh M) (sh m) (sh A) (sh T) (sh U) j
      (h.allOpen.wk.wk.impE hj) (le_trans (degree_mono _ _ _ hj) room) ih

#print axioms degree_prefix_zero
#print axioms degree_prefix_next
#print axioms linear_prefix_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
