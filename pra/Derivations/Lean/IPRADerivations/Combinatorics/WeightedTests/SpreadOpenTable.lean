import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenGeometry

/-! # Open-cell tables over the places

The base, rank and prime come from unary programs. Only the rational
real scale, degree factor and coordinate count vary with the place.
Compute both frame products and both sides of the rational bound. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9900

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure PlaceTable where
  rank : PTm 1
  order : PTm 1
  prime : PTm 1
  base : PTm 1
  scale : PTm 2
  den : PTm 2
  degree : PTm 2
  unit : PTm 2
  count : PTm 2

namespace PlaceTable

def data (s : PlaceTable) (i y : PTm n) :=
  columnData (inst1 s.rank y) (inst2 s.scale i y) (inst2 s.den i y) (inst1 s.prime y)

def width (s : PlaceTable) (y : PTm n) := succ (inst1 s.rank y)

def frame (s : PlaceTable) (a : PTm 2) : PTm 2 :=
  weightedProduct a columnShift (s.data (var 0) (var 1)) (inst1 s.order (var 1)) (s.width (var 1))

def top (s : PlaceTable) : PTm 2 :=
  let t := s.width (var 1)
  let T := ap2 (prodF columnDen) t (s.data (var 0) (var 1))
  costNum s.unit s.count (inst1 s.base (var 1)) T t (inst1 s.order (var 1))

def bottom (s : PlaceTable) : PTm 2 :=
  let t := s.width (var 1)
  let S := ap2 (prodF columnNum) t (s.data (var 0) (var 1))
  costDen s.degree S t (inst1 s.order (var 1))

ipra_subst data [subst_columnData,subst_inst1]
ipra_subst width [subst_inst1]

theorem frame_at (s : PlaceTable) (a : PTm 2) (i y : PTm n) :
    inst2 (s.frame a) i y =
      weightedProduct a columnShift (s.data i y) (inst1 s.order y) (s.width y) := by
  change Syn.subst ![i,y] (s.frame a) = _
  simp only [frame,subst_weightedProduct,subst_data,subst_inst1,subst_width,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem top_at (s : PlaceTable) (i y : PTm n) :
    inst2 s.top i y = costNum (inst2 s.unit i y) (inst2 s.count i y) (inst1 s.base y)
      (ap2 (prodF columnDen) (s.width y) (s.data i y)) (s.width y) (inst1 s.order y) := by
  change Syn.subst ![i,y] s.top = _
  simp only [top,subst_costNum,subst_ap2,subst_data,subst_inst1,subst_width,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem bottom_at (s : PlaceTable) (i y : PTm n) :
    inst2 s.bottom i y = costDen (inst2 s.degree i y)
      (ap2 (prodF columnNum) (s.width y) (s.data i y)) (s.width y) (inst1 s.order y) := by
  change Syn.subst ![i,y] s.bottom = _
  simp only [bottom,subst_costDen,subst_ap2,subst_data,subst_inst1,subst_width,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

end PlaceTable
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
