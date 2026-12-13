import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionTable

/-! Read the projected coordinate of a tabulated retained product. -/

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
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer integerCode)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadCodedPAdicIntegrality (sDivisible_of_represents sDivisible_normalize sDivisible_zero_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFubini (rowBody row_entry rowSumBody row_sum_at)
open GaussianRationalTupleExpansion (rowProduct subst_rowProduct)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIntegralCoefficientCertificate (integerScalar subst_integerScalar)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral qDivisible_congr)
open RationalGaussianRealPart (embedBody)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H v : PTm 1)

def retainedRows := sequence (a.retainedBody H v) a.Q (var 0 : PTm 1)

theorem retained_rows_at (s : PTm 1) (hs : Γ ⊢[PRAAx] lt s a.Q) :
    Γ ⊢[PRAAx] entry (a.retainedRows H v) s ≐ a.retainedAt H s (digit a.fullBase v s) := by
  have h := sequence_decode (a.retainedBody H v) (x := var 0) hs
  rw [a.retained_body_at] at h
  exact h

theorem projected_retained (b l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] rem (projectedSum a.p a.degree a.S H a.Q (a.commonFactor H b)
      (a.retainedRows H v) l) (pw a.p (succ H)) ≐
      entry (liftMul a.p a.degree a.S H (a.commonFactor H b) (a.retainedProduct H v)) l :=
  (projected_product _ _ _ _ _ _ _ _ hp (a.positive hp) hl).eqTrans (entry_congr
    (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) (band_sequence _ _ _ _ _ _ _))
    (.eqRefl _))

#print axioms retained_rows_at
#print axioms projected_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
