import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTupleClass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixPermutation
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleRotation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCosetCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Reducing two-sided radical sums to the single translate by ji

Centrality rotates i(Uj) to (ji)U without a change of summation index. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalProjectedEnergy (cosetIndex cosetData subst_cosetData coset_index_at)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b i j z : PTm n} {D W : PTm 2}

private theorem rotate_one (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let u := Tuple.args p N one
    let x := cosetData i j (radicalData p N b) u
    let g := inst2 (Tuple.permutation false) i (pairT j u)
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    Γ ⊢[PRAAx] inst2 (moved idx (tuplePacket D W)) X (pairT x (tupleData p N z)) ≐
      inst2 (moved leftRadical (tuplePacket D W)) X
        (pairT (leftData p N b g) (tupleData p N z)) := by
  have hx := lt_congr (radicalTuple_at p N b X).eqSymm (.eqRefl _) (radical_tuple_lt X hf hb)
  have r := Tuple.rotate_product hf.andE₁ (tuple_packet_rotate hf v) hi hx hj
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  refine (congrInst2 _ (coset_index_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (r.eqTrans ?_)
  exact congrInst2 _ (moved_at _ _ _ _ _).eqSymm (.eqRefl _)

theorem radical_rotate (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let m := pw (pw p b) (monus N b)
    let u := Tuple.args p N one
    let x := cosetData i j (radicalData p N b) u
    let g := inst2 (Tuple.permutation false) i (pairT j u)
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket D W)) m (pairT x (tupleData p N z)) ≐
      sum (moved leftRadical (tuplePacket D W)) m
        (pairT (leftData p N b g) (tupleData p N z)) := by
  apply RationalKernel.sum_eq
  ipra_enter [_hx] with [hf,hb,hi,hj,v] using [subst_field,Tuple.subst_total,Tuple.subst_args,
    subst_inst2,subst_cosetData,subst_radicalData,subst_pairT,subst_tupleData,subst_leftData,subst_components]
  exact rotate_one _ hf hb hi hj v

#print axioms radical_rotate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
