import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutInputs

/-! # Gain tests at an arbitrary row of a cut table

Use the configuration of the rate program to identify the level,
the exponent and the diagonal factor at the selected row. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11200

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates (mixedData sameData)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (subst_gain subst_squared subst_peak)
open RationalMatrixFamilies (PairData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {cfg : PTm 1} {out piece left right : PTm 2}
variable {N w u b C A v z : PTm n}

theorem mixed_gain (a : PairRow 2)
    (h : Γ ⊢[PRAAx] a.mixedTable N u) (hw : Γ ⊢[PRAAx] lt w N) :
    let p := a.programs cfg out piece left right
    let r := a.read w u
    (Γ ⊢[PRAAx] inst1 cfg u ≐ mixedData b (r.k*r.f) r.M C A v) →
    (Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) →
    (Γ ⊢[PRAAx] r.cleared ⋏ PairData.gainAt p.mixed.rates p.firstGauge p.secondGauge w u) := by
  intro p r config hk
  ipra_specialize h at w as row with [hw] using [mixedTable,mixedEntry,cleared,disc,first,second,rank,
    tag,index,read,Side.read,Cut.read,Side.value,Cut.width,Cut.gauge,Cut.maximum,
    RationalCommonIndex.subst_pairValue,subst_gain,subst_squared,subst_peak,subst_inst2]
  refine .andI row.andE₂.andE₁ ?_
  obtain ⟨d,t,i,_,g,f⟩ := a.evaluate cfg out piece left right w u
  refine PairData.mixed_gain (d := p.d) (T := p.T) (rank := p.rank) (D := r.disc)
    (t := r.T) (i := r.rank) (G := r.first) (F := r.second) config hk ?_ ?_ ?_ ?_ ?_
    row.andE₂.andE₂.andE₂
  all_goals
    simp only [p,d,t,i,g,f]
    exact .eqRefl _

theorem same_gain (a : PairRow 2)
    (h : Γ ⊢[PRAAx] a.sameTable N u z) (hw : Γ ⊢[PRAAx] lt w N) :
    let p := a.programs cfg out piece left right
    let r := a.read w u
    (Γ ⊢[PRAAx] inst1 cfg u ≐ sameData (pw z r.k) v C) →
    (Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) →
    (Γ ⊢[PRAAx] r.cleared ⋏ PairData.gainAt p.diagonal.rates p.firstGauge p.secondGauge w u) := by
  intro p r config hk
  ipra_specialize h at w as row with [hw] using [sameTable,sameEntry,cleared,disc,first,second,tag,
    read,Side.read,Cut.read,Side.value,Cut.gauge,Cut.maximum,RationalCommonIndex.subst_pairValue,
    subst_gain,subst_squared,subst_peak,subst_inst2]
  refine .andI row.andE₂.andE₁ ?_
  obtain ⟨d,t,_,_,g,f⟩ := a.evaluate cfg out piece left right w u
  refine PairData.same_gain (d := p.d) (T := p.T) (D := r.disc) (t := r.T)
    (G := r.first) (F := r.second) config hk ?_ ?_ ?_ ?_ row.andE₂.andE₂.andE₂
  all_goals
    simp only [p,d,t,g,f]
    exact .eqRefl _

#print axioms mixed_gain
#print axioms same_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
