import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyDescent

/-! The stored ambient entries are canonical because the program
multiplies every input entry by the prime square. Thus the frame
check only needs the metric data and a positive component count. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul_canonical)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianTranslatedNonconstant (recode_eq recode_congr subst_recode)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborIdentity (normal subst_normal regular)
open SpreadNeighborTraceScale (scaled subst_scaled entry)
open SpreadNeighborFiniteGroup (metric subst_metric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normal_of_scaled {S X N c : PTm n} (h : Γ ⊢[PRAAx] scaled X S c N) :
    Γ ⊢[PRAAx] normal X N := by
  ipra_enter [hi,hj] with [h] using [subst_scaled,subst_cell,subst_recode]
  have a := entry h hi hj
  exact (recode_congr a).eqTrans ((recode_eq _ (qmul_canonical _ _)).eqTrans a.eqSymm)

theorem regular_of_family (Z : Family) (t y L : PTm n) :
    Γ ⊢[PRAAx] regular Z.forms L (inst1 Z.size y) (pairT t y) := by
  ipra_enter [hj] using [subst_normal,subst_inst1]
  exact normal_of_scaled (Z.scaled_at _ _ _)

def metricLevel (A : Program) (y : PTm n) :=
  let L := inst1 A.params.forms y
  let N := inst1 A.base.size y
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶
    lt zero (Syn.shift L) ⋏ metric A.base.frames A.base.forms
      (inst1 A.frameRows (Syn.shift y)) (Syn.shift N) (inst1 A.params.limit (Syn.shift y))
      (var 0) (Syn.shift y))

def metrics (A : Program) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.height (Syn.shift x)) ⟶ A.metricLevel (pairT (var 0) (Syn.shift x)))

theorem level_of_metrics (A : Program) (Z : Family) (y : PTm n)
    (h : Γ ⊢[PRAAx] (A.withFamily Z).metricLevel y) :
    Γ ⊢[PRAAx] (A.withFamily Z).level y := by
  ipra_enter [ht] using [subst_checked,subst_inst1]
  have g := h.allOpen.wk.impE ht
  simp only [Syn.shift,subst_inst1] at g
  exact .andI g.andE₁ (.andI g.andE₂ (regular_of_family Z _ _ _))

theorem frames_of_metrics (A : Program) (Z : Family) (x : PTm n)
    (h : Γ ⊢[PRAAx] (A.withFamily Z).metrics x) :
    Γ ⊢[PRAAx] (A.withFamily Z).frames x := by
  ipra_enter [hi] using [subst_level,subst_inst1]
  exact level_of_metrics A Z _ (h.allOpen.wk.impE hi)

#print axioms frames_of_metrics

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
