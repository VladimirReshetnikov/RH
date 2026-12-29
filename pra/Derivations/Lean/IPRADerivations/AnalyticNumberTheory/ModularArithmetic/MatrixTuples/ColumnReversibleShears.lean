import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearTestRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReversibleRows

/-! # Testing a weighted trace row by reversible shears at one slot

Rows of F are the framed contributions. Row i of E lists the
weights of moves from i, including repetitions. Only the resulting
row of EF must factor through the specified shear sum. Symmetry
and the outgoing totals then recover the original weighted trace. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 21400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open PackedRectangle (constantShearCounts subst_constantShearCounts)
open RationalInnerInverse (inRows subst_inRows inRows_mul inRows_of_matEq productTests
  aggregate_of_symmetry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalSymmetricFactorization (symmetric)
open RationalTensorPower (tensorSlot subst_tensorSlot tensorSlot_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d f B j E F r i x D W Z l : PTm n}

structure ShearMoves where
  width : PTm 2
  frame : PTm 2
  modulus : PTm 2
  top : PTm 2
  bottom : PTm 2
  multiplier : PTm 2
  weight : PTm 2

namespace ShearMoves

variable (s : ShearMoves)

def outgoing (q d f B j E F r i x : PTm n) :=
  let m := Tuple.total q d one
  let N := pw m f*B
  let b := inst2 s.width i x
  let g := inst2 s.frame i x
  let M := inst2 s.modulus i x
  let U := inst2 s.top i x
  let V := inst2 s.bottom i x
  let H := inst2 s.multiplier i x
  let R := shearTranslate q d b g M U V H
  le one b ⋏ lt b d ⋏ lt g m ⋏ constantShearCounts q M b (monus d b) U V H ⋏
    matEq (matMul (nextRow E i r) F one r N)
      (matMul (inst2 s.weight i x) (tensorSlot R m f B j) one N N) one N

def moves (q d f B j E F r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ s.outgoing (Syn.shift q) (Syn.shift d)
    (Syn.shift f) (Syn.shift B) (Syn.shift j) (Syn.shift E) (Syn.shift F) (Syn.shift r)
    (var 0) (Syn.shift x))

ipra_subst outgoing [Tuple.subst_total,subst_inst2,subst_ap2,subst_constantShearCounts,
  subst_matEq,subst_matMul,subst_nextRow,subst_tensorSlot,subst_shearTranslate]
ipra_subst moves [Syn.shift_subst,Syn.subst_shift,subst_outgoing]

theorem outgoing_rows (hj : Γ ⊢[PRAAx] lt j f) (h : Γ ⊢[PRAAx] s.outgoing q d f B j E F r i x) :
    let m := Tuple.total q d one
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) m f B j)
      (matMul (nextRow E i r) F one r N) N N one := by
  dsimp only [outgoing] at h
  ipra_obtain ⟨lo,hi,hg,counts,eq⟩ := h
  exact inRows_of_matEq eq (inRows_mul _ _ (tensorSlot_rows B hj
    (shearTranslate_rows_of_counts counts lo hi hg)))

theorem tests (hj : Γ ⊢[PRAAx] lt j f) (h : Γ ⊢[PRAAx] s.moves q d f B j E F r x) :
    let m := Tuple.total q d one
    let N := pw m f*B
    Γ ⊢[PRAAx] productTests (tensorSlot (radicalGram q d) m f B j) E F N N r r := by
  dsimp only [productTests]
  ipra_enter [hi] with [hj] using [subst_inst2,subst_inRows,subst_tensorSlot,subst_ap2,
    subst_radicalGram,Tuple.subst_total,subst_matMul,subst_nextRow]
  exact s.outgoing_rows hj (h.allOpen.wk.impE hi)

theorem weighted_rows (hj : Γ ⊢[PRAAx] lt j f) (h : Γ ⊢[PRAAx] s.moves q d f B j E F r x)
    (sym : Γ ⊢[PRAAx] symmetric E r)
    (total : Γ ⊢[PRAAx] matEq W (matMul E Z r r l) r l)
    (sum : let N := pw (Tuple.total q d one) f*B
      Γ ⊢[PRAAx] matEq D (matMul (transpose W r l) F l r N) l N) :
    let m := Tuple.total q d one
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) m f B j) D N N l :=
  aggregate_of_symmetry (s.tests hj h) sym total sum

#print axioms outgoing_rows
#print axioms tests
#print axioms weighted_rows

end ShearMoves

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
