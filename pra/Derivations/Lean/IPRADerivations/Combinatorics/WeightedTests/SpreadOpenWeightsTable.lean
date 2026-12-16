import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenMeasure
import IPRADerivations.Foundations.TwoBlockProduct

/-! # Compute the degree and cell constant at each place

Use the large weight at the first marked places and the off weight
at all others. Only the numerator changes between the two blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts subst_lifts)
open SpreadBesselColumns (numerator subst_numerator)
open SpreadBesselFactorials (series subst_series)
open SpreadNeighborRankWeights.Program (factorials)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure PlaceData where
  rank : PTm 1
  order : PTm 1
  prime : PTm 1
  base : PTm 1
  off : PTm 1
  marked : PTm 1
  gap : PTm 1
  piTop : PTm 1
  piBottom : PTm 1
  scale : PTm 2
  den : PTm 2
  count : PTm 2

namespace PlaceData

def degreeAt (s : PlaceData) (a : PTm 1) : PTm 1 :=
  numerator s.order (lifts s.rank) a s.gap * cellNum s.piBottom s.order s.rank

def unit (s : PlaceData) : PTm 2 :=
  inst1 (series (pred s.order) (lifts s.rank) * cellDen s.piTop s.order s.rank) (var 1)

def table (s : PlaceData) : PlaceTable :=
  ⟨s.rank,s.order,s.prime,s.base,s.scale,s.den,
    TwoBlock.row s.marked (s.degreeAt s.base) (s.degreeAt s.off),s.unit,s.count⟩

theorem degree_at (s : PlaceData) (a : PTm 1) (y : PTm n) :
    inst1 (s.degreeAt a) y =
      numerator (inst1 s.order y) (lifts (inst1 s.rank y)) (inst1 a y) (inst1 s.gap y) *
        cellNum (inst1 s.piBottom y) (inst1 s.order y) (inst1 s.rank y) := by
  simp only [inst1,degreeAt,PTm.subst_mul,subst_numerator,subst_lifts,subst_cellNum]

theorem unit_at (s : PlaceData) (i y : PTm n) :
    inst2 s.unit i y =
      series (pred (inst1 s.order y)) (lifts (inst1 s.rank y)) *
        cellDen (inst1 s.piTop y) (inst1 s.order y) (inst1 s.rank y) := by
  change Syn.subst ![i,y] (unit s) = _
  simp only [unit,subst_inst1,Syn.subst_var,Matrix.cons_val_one]
  simp only [inst1,PTm.subst_mul,subst_series,subst_lifts,subst_cellDen,Matrix.cons_val_zero]
  simp

theorem unit_product (s : PlaceData) (f y : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF s.table.unit) f y ≐
      factorials (inst1 s.order y) f (inst1 s.rank y) *
        pw (cellDen (inst1 s.piTop y) (inst1 s.order y) (inst1 s.rank y)) f := by
  unfold factorials
  refine Prf.eqTrans ?_ (pw_mul_bases _ _ _)
  ipra_prod_const [_hi] using [subst_inst1,subst_series,subst_lifts,subst_cellDen]
  rw [show s.table.unit = s.unit from rfl,unit_at]
  exact Prf.eqRefl _

#print axioms unit_product

end PlaceData
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
