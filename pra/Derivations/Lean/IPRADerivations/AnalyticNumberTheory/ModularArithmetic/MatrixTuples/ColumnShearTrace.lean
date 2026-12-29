import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearCountRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDecoratedCounts

/-! # Testing a trace by counting reversible shear moves

Each tensor slot can have its own finite set of presentations,
normalization and family of retained arrows. Equalities of
matrix products and symmetry of the incidence matrix are derived
from the count data. The trace decomposition itself is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 22600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalInnerInverse (inRows subst_inRows)
open RationalMatrixAlgebra
open RationalTensorPower (tensorSlot subst_tensorSlot slotRows)

structure TraceReaders where
  shear : ShearMoves
  table : CountReaders
  bound : PTm 2
  source : PTm 2
  target : PTm 2
  forward : PTm 2
  backward : PTm 2
  vertices : PTm 2
  edges : PTm 2
  values : PTm 2
  weights : PTm 2
  normalizer : PTm 2
  countData : PTm 2
  reversalData : PTm 2

namespace TraceReaders

variable (a : TraceReaders) {n : ℕ} {Γ : List (Fm PTm n)} {q d f B j D l x : PTm n}

def traceAt (q d f B j D l x : PTm n) :=
  let N := pw (Tuple.total q d one) f*B
  let t := a.table
  let r := inst2 a.vertices j x
  let E := inst2 a.edges j x
  let F := inst2 a.values j x
  let W := inst2 a.weights j x
  let Z := inst2 a.normalizer j x
  let y := inst2 a.countData j x
  a.shear.counted t q d f B j F r y ⋏
    normalizedCounts t.count t.flat t.degree t.flatData E Z W r r l y ⋏
    reversibleCounts t.count t.flat t.degree t.flatData a.bound a.source a.target
      a.forward a.backward r y (inst2 a.reversalData j x) ⋏
    matEq D (matMul (transpose W r l) F l r N) l N

def trace (q d f B D l x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ a.traceAt (Syn.shift q) (Syn.shift d)
    (Syn.shift f) (Syn.shift B) (var 0) (Syn.shift D) (Syn.shift l) (Syn.shift x))

ipra_subst traceAt [subst_inst2,Tuple.subst_total,subst_ap2,subst_counted,subst_normalizedCounts,
  subst_reversibleCounts,subst_matEq,subst_matMul,subst_transpose]
ipra_subst trace [Syn.shift_subst,Syn.subst_shift,subst_traceAt]

theorem rows_at (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] a.traceAt q d f B j D l x) :
    let m := Tuple.total q d one
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) m f B j) D N N l := by
  dsimp only [traceAt] at h
  ipra_obtain ⟨blocks,counts,rev,total⟩ := h
  exact a.shear.weighted_rows hj (a.shear.moves_of_counted a.table hj blocks counts)
    (normalizedCounts.symmetric counts rev) (normalizedCounts.product counts) total

theorem rows (h : Γ ⊢[PRAAx] a.trace q d f B D l x) :
    Γ ⊢[PRAAx] slotRows D (radicalGram q d) l (Tuple.total q d one) f B := by
  dsimp only [slotRows]
  ipra_enter [hj] using [subst_inRows,subst_tensorSlot,subst_radicalGram,Tuple.subst_total,subst_ap2]
  exact a.rows_at hj (h.allOpen.wk.impE hj)

#print axioms rows_at
#print axioms rows

end TraceReaders

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves
