import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalConstantRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTranslate

/-! # Summing the packet along two different radicals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing
open RationalFiniteFubini (row column)
open GaussianRationalFubini (row_entry column_entry)
open PackedRectangle (size subst_size)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b i g X Y z : PTm n} {D W : PTm 2}

def gridData (p N a b z i g : PTm n) :=
  pairT (pairT p N) (pairT (pairT a b) (pairT z (pairT i g)))

def gridValue (D W : PTm 2) (p N a b z i g Y X : PTm n) :=
  inst2 (tuplePacket D W)
    (tupleMul p N (tupleMul p N i (tupleMul p N (radicalTuple p N a Y) g)) (radicalTuple p N b X)) (tupleData p N z)

ipra_subst gridValue [subst_inst2,subst_tupleData,subst_tupleMul,subst_radicalTuple]

def radicalGrid (D W : PTm 2) : PTm 3 :=
  let u := fstT (var 2)
  let p := fstT u
  let N := sndT u
  let v := fstT (sndT (var 2))
  let w := sndT (sndT (var 2))
  gridValue D W p N (fstT v) (sndT v) (fstT w) (fstT (sndT w)) (sndT (sndT w)) (var 0) (var 1)

ipra_subst gridData

theorem radicalGrid_at (D W : PTm 2) (p N a b z i g Y X : PTm n) :
    Γ ⊢[PRAAx] inst3 (radicalGrid D W) Y X (gridData p N a b z i g) ≐
      gridValue D W p N a b z i g Y X := by
  unfold gridData
  ipra_eval [radicalGrid,subst_gridValue]

theorem radicalGrid_row (D W : PTm 2) (p N a b z i g Y : PTm n) :
    Γ ⊢[PRAAx] row (radicalGrid D W) Y (size p b (monus N b)) (gridData p N a b z i g) ≐
      cosetSum D W p N b z (tupleMul p N i (tupleMul p N (radicalTuple p N a Y) g)) := by
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hx] using [subst_pairT,subst_size,subst_inst2,subst_gridData,
    subst_leftData,subst_tupleData,subst_tupleMul,subst_radicalTuple]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((radicalGrid_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  unfold gridValue
  exact (congrInst2 _ (leftRadical_at _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans (moved_at _ _ _ _ _).eqSymm

theorem radicalGrid_column (b X : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b N) (v : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] column (radicalGrid D W) X (size p a (monus N a)) (gridData p N a b z i g) ≐
      cosetSum D W p N a z (tupleMul p N (tupleMul p N g (radicalTuple p N b X)) i) := by
  have r := radical_tuple_lt X hf hb
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hy] with [hf,ha,hi,hg,r,v] using [subst_field,Tuple.subst_total,subst_components,subst_pairT,
    subst_size,subst_inst2,subst_gridData,subst_leftData,subst_tupleData,subst_tupleMul,subst_radicalTuple]
  have l := radical_tuple_lt (var 0) hf ha
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((radicalGrid_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  unfold gridValue
  have e := (Tuple.permutation_assoc hf.andE₁ hi (tupleMul_lt hf l hg) r).eqTrans
    (tupleMul_eq _ _ (.eqRefl _) (Tuple.permutation_assoc hf.andE₁ l hg r))
  refine (congrInst2 _ e (.eqRefl _)).eqTrans ?_
  exact (Tuple.rotate_product hf.andE₁ (tuple_packet_rotate hf v) hi l (tupleMul_lt hf hg r)).eqTrans
    ((congrInst2 _ (leftRadical_at _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans (moved_at _ _ _ _ _).eqSymm)

#print axioms radicalGrid_row
#print axioms radicalGrid_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
