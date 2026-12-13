import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionMatrix

/-! Apply the transposed basis matrix to a projected reading of all marked products. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData tuple_body_at expansion_total rowProduct subst_rowProduct)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (column columnBody row rowBody column_entry row_entry fubini
  column_sum_at row_sum_at rowFirst columnFirst subst_column)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def projected (W : PTm 2) (Y : PTm 3) (v T : PTm 1) :=
  GaussianRationalFiniteSum.sum
    (sampleValues a.base a.Q W (qmul Y (fixedFactors (wordFactor a.records a.fullBase v))))
    T (var 0 : PTm 1)

theorem pivot_projection (f : ZB) (y v T : PTm 1) (W : PTm 2) (Y : PTm 3)
    (read : Γ ⊢[PRAAx] projectedReads a.base a.Q W Y (atPoint (integerLiftBody f) y) T (var 0)) :
    Γ ⊢[PRAAx] embed (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0)) ≐
      a.projected W Y v T := by
  have h := matrix_projection (Γ := Γ) a.records a.Q a.base a.fullBase v
    (atPoint (integerLiftBody f) y) W Y T (var 0 : PTm 1) read
  simp only [slot_inst] at h
  unfold schurPolynomial
  rw [column_action_at,slot_inst]
  exact h

#print axioms pivot_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
