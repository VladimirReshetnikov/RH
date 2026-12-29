import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnShearTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountTransport

/-! # Testing a shear trace from the action on raw values

Each move has one index in the source list. Its block specifies
the residue shear. Only the raw value at each supported endpoint
has to transform by that shear. Construct the incidence matrix,
the normalized value matrix and the normalizer from the list. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose)
open PackedRectangle (constantShearCounts subst_constantShearCounts)
open RationalInnerInverse (inRows)
open RationalMatrixAlgebra
open RationalSignedPairing (moved)
open RationalTensorPower (tensorSlot subst_tensorSlot slotFamily slotData subst_slotData)
open RationalTranslatedRank (tupleAction)

variable (s : ShearMoves) {n : ℕ} {Γ : List (Fm PTm n)}
  {c o h e y b P Q A G : PTm 2} {q d f B j V W r i x z l D : PTm n}

def rawRow (c h e y : PTm 2) (q d f B j V r i x : PTm n) :=
  let m := Tuple.total q d one
  let a := pairT m (Tuple.args q d one)
  let u := inst2 s.width i x
  let T := inst2 tupleAction (inst2 s.frame i x) a
  let v := pairT (radicalData q d u) a
  let k := s.labels q d i x
  let H := s.multiplicity d i x
  le one u ⋏ lt u d ⋏ lt (inst2 s.frame i x) m ⋏
    constantShearCounts q (inst2 s.modulus i x) u (monus d u) (inst2 s.top i x)
      (inst2 s.bottom i x) (inst2 s.multiplier i x) ⋏
    inst2 h i x ≐ k*H ⋏
    transportBlocks (slotFamily (moved radicalTupleAt tupleAction)) c e V (inst2 s.weight i x)
      (tensorSlot T m f B j) k (slotData v m f B j) H r (pw m f*B) (inst2 y i x)

def rawTests (c h e y : PTm 2) (q d f B j V r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ s.rawRow c h e y (Syn.shift q) (Syn.shift d)
    (Syn.shift f) (Syn.shift B) (Syn.shift j) (Syn.shift V) (Syn.shift r) (var 0) (Syn.shift x))

ipra_subst rawRow [subst_labels,subst_multiplicity,subst_transportBlocks,subst_inst2,subst_ap2,
  Tuple.subst_total,Tuple.subst_args,subst_constantShearCounts,subst_tensorSlot,subst_slotData,
  subst_radicalData,subst_pairT]
ipra_subst rawTests [Syn.shift_subst,Syn.subst_shift,subst_rawRow]

theorem rawRow_outgoing (hj : Γ ⊢[PRAAx] lt j f) (hi : Γ ⊢[PRAAx] lt i r)
    (m : Γ ⊢[PRAAx] balancedMoves c o h e W r l i (inst2 y i x) x)
    (t : Γ ⊢[PRAAx] s.rawRow c h e y q d f B j V r i x) :
    let N := pw (Tuple.total q d one) f*B
    Γ ⊢[PRAAx] s.outgoing q d f B j (countMatrix c e h y r r x) (massQuotient c o V r N x)
      r i x := by
  dsimp only [rawRow] at t
  ipra_obtain ⟨lo,up,hg,counts,deg,block⟩ := t
  have values := transportBlocks.factors m deg block
  refine s.outgoing_of_factors hj lo up hg counts values ?_
  refine normalizedFactors.total values (flatBlocks e _ _ _) ?_
  ipra_rw [deg.eqSymm] using [subst_matEq,subst_matMul,RationalRowSampling.subst_ones,
    subst_naturalRows]
  exact countMatrix_row c e h y r x hi

theorem rawTests_moves (hj : Γ ⊢[PRAAx] lt j f)
    (m : Γ ⊢[PRAAx] balancedCounts c o h e y W r l x)
    (t : Γ ⊢[PRAAx] s.rawTests c h e y q d f B j V r x) :
    let N := pw (Tuple.total q d one) f*B
    Γ ⊢[PRAAx] s.moves q d f B j (countMatrix c e h y r r x) (massQuotient c o V r N x) r x := by
  dsimp only [moves]
  ipra_enter [hi] with [hj] using [subst_outgoing,subst_countMatrix,subst_massQuotient,
    subst_ap2,Tuple.subst_total]
  exact s.rawRow_outgoing hj hi (m.allOpen.wk.impE hi).andE₂ (t.allOpen.wk.impE hi)

theorem weighted_of_transport (hj : Γ ⊢[PRAAx] lt j f)
    (m : Γ ⊢[PRAAx] balancedCounts c o h e y W r l x)
    (rev : Γ ⊢[PRAAx] reversibleCounts c e h y b P Q A G r x z)
    (t : Γ ⊢[PRAAx] s.rawTests c h e y q d f B j V r x)
    (sum : let N := pw (Tuple.total q d one) f*B
      Γ ⊢[PRAAx] matEq D (matMul (transpose W r l) (massQuotient c o V r N x) l r N) l N) :
    let a := Tuple.total q d one
    let N := pw a f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram q d) a f B j) D N N l :=
  s.weighted_rows hj (s.rawTests_moves hj m t)
    (normalizedCounts.symmetric (balancedCounts.normalized m) rev) (balancedCounts.product m) sum

#print axioms rawRow_outgoing
#print axioms rawTests_moves
#print axioms weighted_of_transport

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves
