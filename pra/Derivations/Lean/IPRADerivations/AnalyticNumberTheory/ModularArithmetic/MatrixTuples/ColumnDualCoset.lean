import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryDual
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalDual
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalRotate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransposePermutation

/-! # Interchanging the dimensions of a radical translate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (range_at)
open RationalFiniteSum (sum)
open RationalSignedPairing (moved moved_at)
open PackedRectangle (size subst_size transpose blockDual subst_blockDual transpose_permutes
  transpose_size writeTranspose_at subst_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t g g' X z : PTm n} {D W : PTm 2}

theorem dual_coset_at (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hg' : Γ ⊢[PRAAx] lt g' (Tuple.total p N one))
    (e : Γ ⊢[PRAAx] tupleWord p N g' ≐ blockDual p N m t (tupleWord p N g))
    (v : Γ ⊢[PRAAx] components D W p N z) (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    let f := moved leftRadical (tuplePacket D W)
    let y := tupleData p N z
    Γ ⊢[PRAAx] inst2 f (transpose p m t X) (pairT (leftData p N t g') y) ≐
      inst2 f X (pairT (leftData p N m g) y) := by
  have hm := le_congr (.eqRefl _) hn.eqSymm (le_add_right _ _)
  have ht := le_congr (.eqRefl _) hn.eqSymm (le_add_left _ _)
  have a := radical_tuple_lt X hf hm
  have b := radical_tuple_lt (transpose p m t X) hf ht
  have l := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ hg).andE₁ a
  have r := range_at _ _ _ _ (Tuple.permutes_ranks hf.andE₁ b).andE₁ hg'
  have q := tuple_packet_dual hf v hn l r (radical_product_dual hf hn hg hg' e hx)
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  exact (congrInst2 _ (leftRadical_at _ _ _ _ _) (.eqRefl _)).eqTrans
    ((tuple_packet_rotate hf v hg' b).eqTrans
      (q.eqTrans (congrInst2 _ (leftRadical_at _ _ _ _ _).eqSymm (.eqRefl _))))

theorem dual_coset_sum (hf : Γ ⊢[PRAAx] field p N) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) (hg' : Γ ⊢[PRAAx] lt g' (Tuple.total p N one))
    (e : Γ ⊢[PRAAx] tupleWord p N g' ≐ blockDual p N m t (tupleWord p N g))
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let f := moved leftRadical (tuplePacket D W)
    let y := tupleData p N z
    Γ ⊢[PRAAx] sum f (size p m t) (pairT (leftData p N m g) y) ≐
      sum f (size p t m) (pairT (leftData p N t g') y) := by
  refine Prf.eqSymm ((RationalSumSegments.sum_congr _ (transpose_size _ _ _) (.eqRefl _)).eqTrans ?_)
  refine RationalPermutationSum.sum_eq (transpose_permutes m t (le_trans Common.one_le_two hf.andE₁)) ?_
  unfold RationalPermutationSum.reindexes
  ipra_enter [hx] with [hf,hn,hg,hg',e,v] using [subst_field,Tuple.subst_total,subst_inst2,subst_leftData,
    subst_pairT,subst_tupleData,subst_tupleWord,subst_blockDual,subst_components,subst_size,subst_shape]
  exact (congrInst2 _ (writeTranspose_at _ _ _ _) (.eqRefl _)).eqTrans (dual_coset_at hf hn hg hg' e v hx)

#print axioms dual_coset_at
#print axioms dual_coset_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
