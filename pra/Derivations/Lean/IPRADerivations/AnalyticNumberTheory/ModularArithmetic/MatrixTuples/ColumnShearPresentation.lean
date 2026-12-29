import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDecoratedReversal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedSummands

/-! # Finite presentations of tensor rows

A presentation supplies counts, a rule for reversing one arrow, and
the transport law for the raw trace values. A different finite list
may be used for every summand and slot. Only the arithmetic readers
are fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 27900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Combinatorics.DecoratedBijection (Side)
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalInnerInverse (inRows subst_inRows)
open RationalMatrixAlgebra
open RationalProjectedEnergy.Regular (eachSlotRows)
open RationalTensorPower (tensorSlot subst_tensorSlot slotRows subst_slotRows)

structure Presentation where
  shear : ShearMoves
  count : PTm 2
  ordinary : PTm 2
  degree : PTm 2
  move : PTm 2
  start : PTm 2
  bound : PTm 2
  reverse : Side
  vertices : PTm 2
  values : PTm 2
  weights : PTm 2

namespace Presentation

variable (a : Presentation) {n : ℕ} {Γ : List (Fm PTm n)}
  {F : PTm 2} {q d f B j D l x k : PTm n}

def atSlot (q d f B j D l x : PTm n) :=
  let r := inst2 a.vertices j x
  let V := inst2 a.values j x
  let W := inst2 a.weights j x
  let N := pw (Tuple.total q d one) f*B
  balancedCounts a.count a.ordinary a.degree a.move a.start W r l x ⋏
    decoratedReversal a.count a.move a.degree a.start a.bound a.reverse r x x ⋏
    a.shear.rawTests a.count a.degree a.move a.start q d f B j V r x ⋏
    matEq D (matMul (transpose W r l) (massQuotient a.count a.ordinary V r N x) l r N) l N

def realizes (q d f B j D l : PTm n) :=
  Fm.ex (a.atSlot (Syn.shift q) (Syn.shift d) (Syn.shift f) (Syn.shift B) (Syn.shift j)
    (Syn.shift D) (Syn.shift l) (var 0))

def allSlots (q d f B D l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ a.realizes (Syn.shift q) (Syn.shift d) (Syn.shift f)
    (Syn.shift B) (var 0) (Syn.shift D) (Syn.shift l))

def summands (F : PTm 2) (q d f B l k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ a.allSlots (Syn.shift q) (Syn.shift d) (Syn.shift f)
    (Syn.shift B) (inst2 F (var 0) (Syn.shift x)) (Syn.shift l))

ipra_subst atSlot [subst_inst2,subst_ap2,Tuple.subst_total,subst_balancedCounts,
  subst_decoratedReversal,subst_rawTests,subst_matEq,subst_matMul,subst_massQuotient,subst_transpose]
ipra_subst realizes [Syn.shift_subst,Syn.subst_shift,subst_atSlot]
ipra_subst allSlots [Syn.shift_subst,Syn.subst_shift,subst_realizes]
ipra_subst summands [Syn.shift_subst,Syn.subst_shift,subst_allSlots,subst_inst2]

theorem realizes_of_atSlot (h : Γ ⊢[PRAAx] a.atSlot q d f B j D l x) :
    Γ ⊢[PRAAx] a.realizes q d f B j D l := by
  unfold realizes
  ipra_witness x using [subst_atSlot]
  exact h

theorem rows_at (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] a.realizes q d f B j D l) :
    let m := Tuple.total q d one
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) m f B j) D N N l := by
  dsimp only
  unfold realizes at h
  ipra_rcases h as ⟨w⟩ with [hj] using [subst_inRows,subst_tensorSlot,subst_radicalGram,
    Tuple.subst_total,subst_ap2]
  dsimp only [atSlot] at w
  ipra_obtain ⟨m,rev,t,total⟩ := w
  exact a.shear.weighted_of_transport hj m (decoratedReversal.reversible rev) t total

theorem rows (h : Γ ⊢[PRAAx] a.allSlots q d f B D l) :
    Γ ⊢[PRAAx] slotRows D (radicalGram q d) l (Tuple.total q d one) f B := by
  dsimp only [slotRows]
  ipra_enter [hj] using [subst_inRows,subst_tensorSlot,subst_radicalGram,Tuple.subst_total,subst_ap2]
  exact a.rows_at hj (h.allOpen.wk.impE hj)

theorem each (h : Γ ⊢[PRAAx] a.summands F q d f B l k x) :
    Γ ⊢[PRAAx] eachSlotRows F k x (radicalGram q d) l (Tuple.total q d one) f B := by
  unfold eachSlotRows
  ipra_enter [hi] using [subst_slotRows,subst_radicalGram,Tuple.subst_total,subst_inst2]
  exact a.rows (h.allOpen.wk.impE hi)

#print axioms realizes_of_atSlot
#print axioms rows_at
#print axioms rows
#print axioms each

end Presentation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves
