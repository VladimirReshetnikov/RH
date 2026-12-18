import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPacket
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReindexedBudget

/-! # Reading the unit-exponent packet in tuple order

The two enumerations place the identity first but use different
permutations afterward. Read each matrix at its actual survivor
rank when passing to the tuple action. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field survivors toGroupBody toGroup toGroup_at toGroup_zero tuple_permutation tuple_total)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis.RationalSignedPairing (moved moved_at)
open LeanProofs.IPRA.Analysis.RationalTranslatedRank (budget subst_budget moved_budget)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z K : PTm n}

def tuplePacket (D W : PTm 2) := moved toGroupBody (packet D W)

def tupleData (p N z : PTm n) := pairT (Tuple.args p N one) (packetData p N z)

ipra_subst tupleData [Tuple.subst_args,subst_packetData]

theorem tuplePacket_at (D W : PTm 2) (p N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (tuplePacket D W) i (tupleData p N z) ≐
      inst2 (packet D W) (toGroup p N one i) (packetData p N z) :=
  (moved_at _ _ _ _ _).eqTrans (congrInst2 _ (toGroup_at _ _ _ _) (.eqRefl _))

theorem tuple_budget (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] labels D W p N z)
    (a : Γ ⊢[PRAAx] phi (size p N) ≐ N*K) :
    Γ ⊢[PRAAx] budget (tuplePacket D W) (Tuple.total p N one) (tupleData p N z) (mass p N K) := by
  refine moved_budget (tuple_permutation one hf) ((toGroup_at _ _ _ _).eqTrans (toGroup_zero _ hf)) ?_
  ipra_rw [tuple_total _ hf] using [subst_budget]
  exact packet_budget hf h a

#print axioms tuple_budget

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
