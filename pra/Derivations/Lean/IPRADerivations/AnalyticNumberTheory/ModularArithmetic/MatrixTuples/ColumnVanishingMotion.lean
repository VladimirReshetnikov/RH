import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTupleClass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryLabels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleClassMotion

/-! # Stability of the primary packet projector

Rotation of the packet on a product of two tuple ranks gives
two-sided stability of the projector onto its translate span.
The canonical labels need only the field hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.RationalTranslatedRank (rotates part stable_part)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z : PTm n}

theorem tuple_packet_rotates (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] rotates (tuplePacket D W) p N one (tupleData p N z) := by
  unfold rotates
  ipra_enter [hi,hj] with [hf,h] using [subst_field,subst_components,Tuple.subst_total,
    Tuple.subst_move,subst_tupleData,subst_inst2]
  have e := tuple_packet_rotate hf h hi hj
  ipra_rw* [Tuple.permutation_at] at e using [subst_inst2]
  exact e

theorem tuple_stable_part (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] Analysis.RationalTensorPower.stable (part (tuplePacket D W) p N one (tupleData p N z)) p N one :=
  stable_part hf.andE₁ (tuple_packet_rotates hf h)

theorem canonical_stable_part (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] Analysis.RationalTensorPower.stable (part (tuplePacket degreeCode lowerCode) p N one
      (tupleData p N (canonicalData p N))) p N one :=
  tuple_stable_part hf (canonical_labels hf.andE₂.andE₂ hf.andE₂.andE₁).andE₁

#print axioms tuple_packet_rotates
#print axioms tuple_stable_part
#print axioms canonical_stable_part

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
