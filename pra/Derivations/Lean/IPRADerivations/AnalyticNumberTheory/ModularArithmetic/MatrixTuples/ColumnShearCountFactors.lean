import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnReversibleShears
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountFactors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSum
import IPRADerivations.Core.Conjunction

/-! # From normalized counts to one outgoing shear test

The rows indexed by each residue label are counts of retained
arrows. After normalization each such row acts by the residue
shear followed by the same frame translation. The homogeneous
Sylvester count supplies the multiplicity of every label. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open PackedRectangle (homCount subst_homCount constantShearCounts shearWeights_constant_of_counts
  shearWeight shearWeightData)
open RationalGaussianEmbedding (scalarOne)
open RationalGreedySubspaceSelection (matSum)
open RationalLevelPrefix (nextRow)
open RationalMatrixAlgebra
open RationalSignedPairing (moved)
open RationalTensorPower (tensorSlot subst_tensorSlot slotFamily slotData subst_slotData
  tensorSlot_weighted_mul)
open RationalTranslatedRank (tupleAction)

variable (s : ShearMoves) {n : ℕ} {Γ : List (Fm PTm n)}
  {A c e y : PTm 2} {q d f B j E F r i x a z : PTm n}

def labels (q d i x : PTm n) :=
  let b := inst2 s.width i x
  PackedRectangle.size q b (monus d b)

def multiplicity (d i x : PTm n) :=
  let b := inst2 s.width i x
  homCount (inst2 s.modulus i x) b (monus d b) (inst2 s.top i x) (inst2 s.bottom i x)

ipra_subst labels [PackedRectangle.subst_size,subst_inst2,subst_ap2]
ipra_subst multiplicity [subst_homCount,subst_inst2,subst_ap2]

def factors (A c e y : PTm 2) (q d f B j F r i x a z : PTm n) :=
  let m := Tuple.total q d one
  let p := pairT m (Tuple.args q d one)
  let u := pairT (radicalData q d (inst2 s.width i x)) p
  let T := inst2 tupleAction (inst2 s.frame i x) p
  normalizedFactors A (slotFamily (moved radicalTupleAt tupleAction)) c e y F
    (inst2 s.weight i x) (tensorSlot T m f B j) (s.labels q d i x) a
    (slotData u m f B j) z (s.multiplicity d i x) r (pw m f*B)

ipra_subst factors [subst_normalizedFactors,subst_inst2,subst_tensorSlot,subst_slotData,
  subst_labels,subst_multiplicity,subst_radicalData,subst_pairT,Tuple.subst_total,
  Tuple.subst_args,subst_ap2]

theorem outgoing_of_factors (hj : Γ ⊢[PRAAx] lt j f)
    (lo : Γ ⊢[PRAAx] le one (inst2 s.width i x))
    (hi : Γ ⊢[PRAAx] lt (inst2 s.width i x) d)
    (hg : Γ ⊢[PRAAx] lt (inst2 s.frame i x) (Tuple.total q d one))
    (counts : Γ ⊢[PRAAx] constantShearCounts q (inst2 s.modulus i x)
      (inst2 s.width i x) (monus d (inst2 s.width i x))
      (inst2 s.top i x) (inst2 s.bottom i x) (inst2 s.multiplier i x))
    (h : Γ ⊢[PRAAx] s.factors A c e y q d f B j F r i x a z)
    (row : Γ ⊢[PRAAx] matEq (nextRow E i r) (matSum A (s.labels q d i x) a (one+r)) one r) :
    Γ ⊢[PRAAx] s.outgoing q d f B j E F r i x := by
  dsimp only [factors] at h
  have eq := normalizedFactors.weighted_mul h (shearWeights_constant_of_counts q counts) row
  let m := Tuple.total q d one
  let p := pairT m (Tuple.args q d one)
  let b := inst2 s.width i x
  let u := pairT (radicalData q d b) p
  let T := inst2 tupleAction (inst2 s.frame i x) p
  let w := shearWeightData q (inst2 s.modulus i x) b (monus d b)
    (inst2 s.top i x) (inst2 s.bottom i x) (inst2 s.multiplier i x) scalarOne
  have slot := tensorSlot_weighted_mul (shearWeight (var 1)) (moved radicalTupleAt tupleAction)
    (s.labels q d i x) w u T m B hj
  dsimp only [outgoing]
  exact ipra_and [lo,hi,hg,counts,matEq_trans eq (matMul_congr_right _ _ _ _ (matEq_symm slot))]

#print axioms outgoing_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily.ShearMoves
