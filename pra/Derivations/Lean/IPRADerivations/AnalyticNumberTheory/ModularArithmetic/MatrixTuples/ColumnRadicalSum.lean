import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTuple
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTuple
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Cancellation on the block radical in tuple order

Sampling in tuple order recovers the same rank in the survivor order.
Thus the packet used by the representation vanishes on averaging over
the radical, without changing the indexing of the subgroup. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field group_tuple)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b : PTm n}

private theorem read_tuple (D W : PTm 2) (z X : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] inst2 (moved radicalTupleAt (tuplePacket D W)) X
      (pairT (radicalData p N b) (tupleData p N z)) ≐
      inst2 (moved radicalAt (packet D W)) X (pairT (radicalData p N b) (packetData p N z)) := by
  refine (moved_at _ _ _ _ _).eqTrans ((tuplePacket_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm
  apply congrInst2 _ _ (.eqRefl _)
  ipra_rw [radicalTuple_at,radical_at] using [GRH.SpreadSingular.subst_toGroup]
  exact group_tuple hf (radical_rank X hf hb).andE₁

theorem tuple_radical_sum (D W : PTm 2) (z : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    let M := pw (pw p b) (monus N b)
    Γ ⊢[PRAAx] sum (moved radicalTupleAt (tuplePacket D W)) M
      (pairT (radicalData p N b) (tupleData p N z)) ≐
      sum (moved radicalAt (packet D W)) M (pairT (radicalData p N b) (packetData p N z)) := by
  apply RationalKernel.sum_eq
  ipra_enter [_hx] with [hf,hb] using [subst_field,subst_pairT,subst_radicalData,subst_tupleData,
    subst_packetData,subst_inst2]
  exact read_tuple D W _ _ hf hb

theorem tuple_radical_zero (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] sum (moved radicalTupleAt (tuplePacket degreeCode lowerCode))
      (pw (pw p b) (monus N b))
      (pairT (radicalData p N b) (tupleData p N (canonicalData p N))) ≐ scalarZero :=
  (tuple_radical_sum _ _ _ hf (le_of_lt hb)).eqTrans (canonical_radical_zero hf hl hb)

#print axioms tuple_radical_sum
#print axioms tuple_radical_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
