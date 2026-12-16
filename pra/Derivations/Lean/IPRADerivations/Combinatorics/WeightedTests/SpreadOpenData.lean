import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenDegreeProduct

/-! # Inputs to the open-cell table from scale bounds alone

The one-variable programs can be used at the original argument.
All place products then read the same clocks as the dimension test. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts subst_lifts)
open SpreadBesselColumns (numerator subst_numerator)
open SpreadBesselFactorials (series subst_series)
open SpreadNeighborRankWeights.Program (factorials)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PlaceData

def scales (s : PlaceData) (f y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    let M := inst2 s.scale (var 0) (Syn.shift y)
    let D := inst2 s.den (var 0) (Syn.shift y)
    le one D ⋏ le D M ⋏ le M (D*pw (inst1 s.base (Syn.shift y)) (num 23)))

ipra_subst scales [Syn.shift_subst,Syn.subst_shift,subst_inst1]

theorem inputs (s : PlaceData) {y f : PTm n}
    (hb : Γ ⊢[PRAAx] le one (inst1 s.base y)) (hw : Γ ⊢[PRAAx] le one (inst1 s.off y))
    (hk : Γ ⊢[PRAAx] le one (inst1 s.order y)) (hh : Γ ⊢[PRAAx] le (inst1 s.order y) (inst1 s.gap y))
    (hv : Γ ⊢[PRAAx] le one (inst1 s.piBottom y)) (h : Γ ⊢[PRAAx] s.scales f y) :
    Γ ⊢[PRAAx] s.table.inputs f y := by
  unfold PlaceTable.inputs
  ipra_enter [hi] with [hb,hw,hk,hh,hv] using [subst_inst1,subst_inst2]
  ipra_rcases h.allOpen.wk.impE hi as ⟨hd,dm,cap⟩
  exact .andI hd (.andI dm (.andI cap (s.degree_positive _ hb hw hk hh hv)))

theorem ready (s : PlaceData) {Δ : List (Fm PTm 1)} {q p a g f : PTm 1}
    (arith : Δ ⊢[PRAAx] SpreadLinkConditions.tests s.base q p s.prime s.order f s.rank s.off
      s.marked s.gap a g)
    (gap : Δ ⊢[PRAAx] le s.order s.gap) (hv : Δ ⊢[PRAAx] le one s.piBottom)
    (h : Δ ⊢[PRAAx] s.scales f (var 0)) :
    Δ ⊢[PRAAx] s.table.matchesAt (var 0) s.rank s.order s.prime s.base ⋏
      s.table.inputs f (var 0) ⋏
      degreeBound (ap2 (prodF s.table.degree) f (var 0)) (ap2 (prodF s.table.unit) f (var 0))
        s.piTop s.piBottom s.base s.off s.gap s.marked s.order f s.rank := by
  unfold SpreadLinkConditions.tests at arith
  ipra_rcases arith as ⟨_,_,_,_,_,hk,hw,wb,hu,_⟩
  have u : Δ ⊢[PRAAx] le (inst1 s.marked (var 0)) f := by rw [inst1_var]; exact hu
  have prod := s.degree_bound u
  simp only [inst1_var] at prod
  refine .andI ?_ (.andI (s.inputs ?_ ?_ ?_ ?_ ?_ h) prod)
  · simp only [PlaceTable.matchesAt,inst1_var]
    exact .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)))
  all_goals simp only [inst1_var]
  all_goals first | assumption | exact le_trans hw wb

#print axioms ready

end PlaceData
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
