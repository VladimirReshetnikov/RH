import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearCountFactors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountBlocks

/-! # Shear tests from one list of count rows

Use the same list for normalization and for the outgoing test.
For the test, regroup its indices into blocks of homogeneous
solutions, one block for each residue label. The number of labels
and the block length may both vary with the source. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open PackedRectangle (constantShearCounts subst_constantShearCounts)
open RationalMatrixAlgebra

/-- Readers for the counts before and after grouping by residue label. -/
structure CountReaders where
  count : PTm 2
  flat : PTm 2
  degree : PTm 2
  flatData : PTm 2
  withinBlock : PTm 2
  block : PTm 2
  blockData : PTm 2
  total : PTm 2
  totalData : PTm 2

variable (s : ShearMoves) (t : CountReaders) {n : ℕ} {Γ : List (Fm PTm n)}
  {q d f B j E F r i x Z W l : PTm n}

def countedRow (q d f B j F r i x : PTm n) :=
  let b := inst2 s.width i x
  let k := s.labels q d i x
  let H := s.multiplicity d i x
  le one b ⋏ lt b d ⋏ lt (inst2 s.frame i x) (Tuple.total q d one) ⋏
    constantShearCounts q (inst2 s.modulus i x) b (monus d b) (inst2 s.top i x)
      (inst2 s.bottom i x) (inst2 s.multiplier i x) ⋏
    inst2 t.degree i x ≐ k*H ⋏
    countBlocks t.withinBlock t.flat t.block k H (inst2 t.blockData i x) (inst2 t.flatData i x) ⋏
    s.factors t.total t.count t.withinBlock t.block q d f B j F r i x
      (inst2 t.totalData i x) (inst2 t.blockData i x)

def counted (q d f B j F r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ s.countedRow t (Syn.shift q) (Syn.shift d)
    (Syn.shift f) (Syn.shift B) (Syn.shift j) (Syn.shift F) (Syn.shift r) (var 0) (Syn.shift x))

ipra_subst countedRow [subst_labels,subst_multiplicity,subst_factors,subst_countBlocks,
  Tuple.subst_total,subst_constantShearCounts,subst_inst2,subst_ap2]
ipra_subst counted [Syn.shift_subst,Syn.subst_shift,subst_countedRow]

theorem outgoing_of_counted (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] s.countedRow t q d f B j F r i x)
    (c : Γ ⊢[PRAAx] normalizedCountRow t.count t.flat E Z W i (inst2 t.degree i x) r l
      (inst2 t.flatData i x)) :
    Γ ⊢[PRAAx] s.outgoing q d f B j E F r i x := by
  dsimp only [countedRow] at h
  ipra_obtain ⟨lo,hi,hg,counts,degree,blocks,values⟩ := h
  refine s.outgoing_of_factors hj lo hi hg counts values ?_
  dsimp only [factors] at values
  refine normalizedFactors.total values blocks ?_
  ipra_rw [degree.eqSymm] using [subst_matEq,subst_matMul,RationalRowSampling.subst_ones,
    subst_naturalRows]
  exact c.andE₂.andE₁

theorem moves_of_counted (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] s.counted t q d f B j F r x)
    (c : Γ ⊢[PRAAx] normalizedCounts t.count t.flat t.degree t.flatData E Z W r r l x) :
    Γ ⊢[PRAAx] s.moves q d f B j E F r x := by
  unfold moves
  ipra_enter [hi] with [hj,c] using [subst_outgoing,subst_normalizedCounts]
  exact s.outgoing_of_counted t hj (h.allOpen.wk.impE hi) (normalizedCounts.row c hi)

#print axioms outgoing_of_counted
#print axioms moves_of_counted

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves
