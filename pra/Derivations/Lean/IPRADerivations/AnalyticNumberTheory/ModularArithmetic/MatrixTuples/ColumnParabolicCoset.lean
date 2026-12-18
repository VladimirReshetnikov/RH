import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnParabolicReindex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalRotate

/-! # Two-sided radical sums when the reversed product is parabolic

A single translate by a block triangular matrix is an affine
reindexing of the block family. Rotate the class function to obtain
the result for two-sided translates. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_mul
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open PackedRectangle (size subst_size triangular subst_triangular frameInverse_spec subst_frameInverse
  affineLeft_permutation subst_affineLeftData reverse_inverse subst_mul subst_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m A T Z g i j z : PTm n} {D W : PTm 2}

theorem parabolic_coset_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one m) (hm : Γ ⊢[PRAAx] lt m N)
    (ha : Γ ⊢[PRAAx] lt A (size p m m))
    (ht : Γ ⊢[PRAAx] lt T (size p (monus N m) (monus N m)))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] tupleWord p N g ≐ triangular p N m (monus N m) A Z T)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] sum (moved leftRadical (tuplePacket D W)) (size p m (monus N m))
      (pairT (leftData p N m g) (tupleData p N z)) ≐ scalarZero := by
  have h := le_of_lt hm
  have l := (frameInverse_spec (parabolic_frame hf h hg a)).andE₂
  have r := reverse_inverse hf.andE₁ ha l
  have u := affineLeft_permutation (monus N m) Z hf.andE₁ l r
  refine (tuple_sample_sum _ _ _ _ _ _ _ (.andI u.andE₂.andE₁
    (.andI u.andE₁ (.andI u.andE₂.andE₂.andE₂ u.andE₂.andE₂.andE₁)))).eqTrans ?_
  refine parabolic_packet_zero (eq_add_of_le h) hl (Common.one_le_monus_of_lt _ _ hm) ha ht ?_ v
  unfold readsBlock
  ipra_enter [hx] with [hf,h,hg,ht,a,r] using [subst_field,Tuple.subst_total,subst_size,
    subst_tupleWord,subst_triangular,subst_mul,subst_frameInverse,subst_unit,subst_packedWord,
    subst_inst2,subst_sampleData,subst_leftData,subst_affineLeftData]
  exact parabolic_read hf h hg ht a r hx

theorem parabolic_two_sided (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one m) (hm : Γ ⊢[PRAAx] lt m N)
    (ha : Γ ⊢[PRAAx] lt A (size p m m))
    (ht : Γ ⊢[PRAAx] lt T (size p (monus N m) (monus N m)))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] tupleWord p N
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one))) ≐
        triangular p N m (monus N m) A Z T)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N m) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket D W)) (size p m (monus N m))
      (pairT x (tupleData p N z)) ≐ scalarZero := by
  have hg := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hj).andE₁ hi
  exact (radical_rotate hf (le_of_lt hm) hi hj v).eqTrans (parabolic_coset_zero hf hl hm ha ht hg a v)

#print axioms parabolic_coset_zero
#print axioms parabolic_two_sided

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
