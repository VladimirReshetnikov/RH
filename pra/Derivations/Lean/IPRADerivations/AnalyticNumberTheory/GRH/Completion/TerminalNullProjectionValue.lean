import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionSites

/-! Use all the original marked product readings at once, including words outside the support of the matrix. -/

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

variable (a : FamilyNetwork 1) (H b l : PTm 1)

def outputWeights :=
  projectionWeights a.p a.degree a.S H a.Q (a.commonFactor H b) l

def markedSamples (M : FamilyNetwork 1) (k : PTm 1) :=
  coordinateSamples M.degree (M.replayFactors k)

def coordinateValue (i : PTm 1) :=
  projectedSum a.p a.degree a.S H a.Q (a.commonFactor H b) (entry (a.factors H) i) l

theorem value_column (i : PTm 1) (hi : Γ ⊢[PRAAx] lt i a.words) :
    Γ ⊢[PRAAx] visibleNat (a.coordinateValue H b l i) ≐
      column (samples a.base a.Q (a.outputWeights H b l) (a.markedSamples H)) i
        (pw a.degree a.Q) (var 0) := by
  have h := visible_column (Γ := Γ) a.p a.degree a.S H a.Q (a.commonFactor H b) l a.base
    (a.replayFactors H) (entry (a.factors H) i) i (var 0 : PTm 1)
    (by simpa only [slot_inst] using a.replay_factors_read H i hi)
  simp only [slot_inst] at h
  exact h

#print axioms value_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
