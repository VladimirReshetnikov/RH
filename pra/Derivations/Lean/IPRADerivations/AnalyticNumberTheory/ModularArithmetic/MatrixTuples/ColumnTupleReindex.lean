import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTuple
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleProduct

/-! # Sampling the packet in a permuted order

The samples in the tuple group may first be reordered by a permutation
of their own parameter. Reading them on the survivor list then exposes
the packed matrices used by the primary block sum. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field toGroup toGroupBody toGroup_at)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalSignedPairing (moved moved_at)
open RationalPermutationSum (permutes reindexes sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t s f : PTm 2} {p N M w v i : PTm n}

def samplesAt (t s : PTm 2) := moved s (moved t toGroupBody)

def sampleData (p N v w : PTm n) := pairT w (pairT v (Tuple.args p N one))

ipra_subst sampleData [Tuple.subst_args]

theorem sample_at (t s : PTm 2) (p N v w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (samplesAt t s) i (sampleData p N v w) ≐
      toGroup p N one (inst2 t (inst2 s i w) v) :=
  (moved_at _ _ _ _ _).eqTrans ((moved_at _ _ _ _ _).eqTrans (toGroup_at _ _ _ _))

theorem sample_word (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] lt (inst2 t (inst2 s i w) v) (Tuple.total p N one)) :
    Γ ⊢[PRAAx] packedWord p N (inst2 (samplesAt t s) i (sampleData p N v w)) ≐
      tupleWord p N (inst2 t (inst2 s i w) v) := by
  ipra_rw [sample_at] using [subst_packedWord]
  exact tupleWord_read hf h

theorem tuple_sample_sum (D W t : PTm 2) (p N z v : PTm n)
    (perm : Γ ⊢[PRAAx] permutes s f M w) :
    Γ ⊢[PRAAx] sum (moved t (tuplePacket D W)) M (pairT v (tupleData p N z)) ≐
      sum (moved (samplesAt t s) (packet D W)) M (pairT (sampleData p N v w) (packetData p N z)) := by
  refine sum_eq perm ?_
  unfold reindexes
  ipra_enter [_hi] using [subst_sampleData,subst_tupleData,subst_packetData,subst_inst2,subst_pairT]
  refine (moved_at _ _ _ _ _).eqTrans ((tuplePacket_at _ _ _ _ _ _).eqTrans ?_)
  exact (congrInst2 _ (sample_at _ _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans (moved_at _ _ _ _ _).eqSymm

#print axioms sample_at
#print axioms sample_word
#print axioms tuple_sample_sum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
