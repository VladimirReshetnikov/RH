import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstPrecision

/-! Equivalence of the row tests on the actual substitution matrix and its sparse expansion. -/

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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)
open Valuation (val)
open Products (fact)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowTest (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (H M U b S V r J : PTm 1)
    (A : PTm 2) : Prop :=
  let d := traceHeightSum V r r
  let N := slotCount a.Q b
  let D := guardDigits a.p A J
  let P := H + VectorGrid.depth (succ H + D) J zero
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i N) N ≐ d) ∈ Ω →
    let k := D + val a.p (inst2 (slotFactor a.Q b V r) i (var 0))
    (pulled a.p a.degree a.S P M d U N i k J A ≐ sequence zero a.degree zero) ∈ Ω

theorem rows_of_test {K : PRAModel} {v : K.V} (a : FamilyNetwork 1)
    (H M U b S V r J : PTm 1) (A : PTm 2) (hp : prime a.p ∈ theory K v)
    (test : rowTest a (theory K v) H M U b S V r J A) :
    let d := traceHeightSum V r r
    let N := slotCount a.Q b
    let P := H + VectorGrid.depth (succ H + guardDigits a.p A J) J zero
    lt (pw (succ d) U * d * N) J ∈ theory K v →
      VectorJet.rows a (theory K v) b S V r A (matrix a.p a.degree a.S P M d U N) J := by
  intro d N P wide i hi live degree
  have ctx := prepend hp (prepend degree (prepend wide (prepend (test i hi live degree)
    (by simp [Uses] : Uses (theory K v) []))))
  exact close (maximal K v) ctx
    ((row_identity a.p a.degree a.S H M U a.Q b V r i J A (item ctx 0)
      (item ctx 1) (item ctx 2)).eqTrans (item ctx 3))

theorem test_of_rows {K : PRAModel} {v : K.V} (a : FamilyNetwork 1)
    (H M U b S V r J : PTm 1) (A : PTm 2) (hp : prime a.p ∈ theory K v) :
    let d := traceHeightSum V r r
    let N := slotCount a.Q b
    let P := H + VectorGrid.depth (succ H + guardDigits a.p A J) J zero
    lt (pw (succ d) U * d * N) J ∈ theory K v →
      VectorJet.rows a (theory K v) b S V r A (matrix a.p a.degree a.S P M d U N) J →
      rowTest a (theory K v) H M U b S V r J A := by
  intro d N P wide rows i hi live degree
  have ctx := prepend hp (prepend degree (prepend wide (prepend (rows i hi live degree)
    (by simp [Uses] : Uses (theory K v) []))))
  exact close (maximal K v) ctx
    ((row_identity a.p a.degree a.S H M U a.Q b V r i J A (item ctx 0)
      (item ctx 1) (item ctx 2)).eqSymm.eqTrans (item ctx 3))

#print axioms rows_of_test
#print axioms test_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
