import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricAt

/-! The two diagonal tests and basis chains on the actual raw
slots suffice for the metric premise of the dimension bound.
All ranks share one reference identity and one reference pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborFiniteGroup (subst_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def level (K : Chart) (Z : Family) (A : Program) (i x : PTm n) :=
  let y := pairT i x
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶
    lt zero (inst1 A.params.forms (Syn.shift y)) ⋏
      K.bounds Z (var 0) (Syn.shift i) (Syn.shift x) (inst1 A.params.limit (Syn.shift y)))

def checks (K : Chart) (Z : Family) (A : Program) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.height (Syn.shift x)) ⟶ K.level Z A (var 0) (Syn.shift x))

theorem stage (K : Chart) (Z : Family) (A : Program) (i x : PTm n)
    (u : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] K.level Z A i x) :
    Γ ⊢[PRAAx] ((K.install Z A).withFamily Z.generated).metricLevel (pairT i x) := by
  ipra_enter [ht] with [u] using [subst_metric,subst_root,subst_inst1]
  have h₀ := v.allOpen
  simp only [Syn.shift,subst_pairT] at h₀
  have h := h₀.wk.impE ht
  exact .andI h.andE₁ (metric_at K Z _ _ _ _ u h.andE₂)

theorem tested (K : Chart) (Z : Family) (A : Program) (x : PTm n)
    (u : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] K.checks Z A x) :
    Γ ⊢[PRAAx] ((K.install Z A).withFamily Z.generated).metrics x := by
  ipra_enter [hi] with [u] using [subst_root,subst_inst1]
  exact stage K Z A _ _ u (v.allOpen.wk.impE hi)

theorem installed (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (F G : PTm 2) (x : PTm n) :
    let J := (K.install Z A).installedFamily Z.generated seed F G
    (Γ ⊢[PRAAx] K.root Z x) →
    (Γ ⊢[PRAAx] K.checks Z (J.sized seed) x) →
    (Γ ⊢[PRAAx] (J.sized seed).metrics x) := by
  intro J u v
  exact tested K Z (J.sized seed) x u v

#print axioms installed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart
