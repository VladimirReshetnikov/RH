import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeContraction

/-! Use the computed transpose in the network pairing. A scalar
product of evaluations is changed by acting separately at each site. -/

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
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_canonical)
open GaussianRationalProductAlgebra (product_zero_at)
open TerminalIntegralCoefficientCertificate (integerScalar subst_integerScalar)
open SourceCoefficientReductionIntegerReading (integral integral_mul integral_zero integral_congr
  integral_of_reading subst_integral)
open SourceCoefficientReductionSignedScalar (signed_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianRealPart (real_zero embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply embed_recode subst_embed)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalFiniteSum (sum_congr_bounded)
open RationalArithmetic (multiply subst_multiply)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def pivotMatrix := basisMatrix a.records a.Q a.base a.fullBase

theorem pivot_at (i v : PTm 1) :
    inst3 a.pivotMatrix i v (var 0) =
      fstT (changeProduct a.records a.Q a.base a.fullBase i v) := by
  simp only [pivotMatrix,basis_matrix_at,slot_inst]

theorem pivot_scalar_product (f : ZB) (y v : PTm 1) (Y : PTm 3)
    (read : Γ ⊢[PRAAx] productReads (atPoint (integerLiftBody f) y) Y a.base a.Q (var 0)) :
    Γ ⊢[PRAAx] embed (inst2 (a.schurPolynomial a.pivotMatrix f y) v (var 0)) ≐
      GaussianRationalTupleExpansion.rowProduct (qmul Y (wordFactor a.records a.fullBase v))
        a.base a.Q (var 0) := by
  have h := matrix_choice_sum (Γ := Γ) a.records a.Q a.base a.fullBase v
    (atPoint (integerLiftBody f) y) Y (var 0 : PTm 1) (by simpa only [slot_inst] using read)
  simp only [slot_inst] at h
  unfold schurPolynomial
  rw [column_action_at,slot_inst]
  exact h

#print axioms pivot_at
#print axioms pivot_scalar_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
