import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetFactorial

/-! The working precision of the adaptive test covers the required slot row precision. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)
open Valuation (val)
open Products (fact)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_precision {Δ : List (Fm PTm 1)} (p Q b V r i U D H J : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) :
    let d := traceHeightSum V r r
    let N := slotCount Q b
    let c := inst2 (slotFactor Q b V r) i (var 0)
    (Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d) →
    (Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) →
      (Δ ⊢[PRAAx] le (D + val p c) (succ (H + VectorGrid.depth (succ H + D) J zero))) := by
  intro d N c degree wide
  have fee := FamilyNetwork.slot_precision p Q b V r i hp degree
  exact le_trans (add_le_add_left D fee) (factorial_room p d D H J
    (degree_le_width d N U i J degree wide))

theorem row_identity {Δ : List (Fm PTm 1)} (p F S H M U Q b V r i J : PTm 1) (A : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p) :
    let d := traceHeightSum V r r
    let N := slotCount Q b
    let D := guardDigits p A J
    let P := H + VectorGrid.depth (succ H + D) J zero
    let k := D + val p (inst2 (slotFactor Q b V r) i (var 0))
    (Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d) →
    (Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J) →
      (Δ ⊢[PRAAx] VectorJet.rowVector p k F A (matrix p F S P M d U N) J i ≐
        pulled p F S P M d U N i k J A) := by
  intro d N D P k degree wide
  have hk := row_precision p Q b V r i U D H J hp degree wide
  exact row_vector p F S P M d U N i k J A hp hk wide

#print axioms row_precision
#print axioms row_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
