import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetTail

/-! Each entry in the common table computes the jet at the exact
horizon of that word. The extra columns cancel by rational sum induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)
open TerminalJetChain (pulls value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalJetDivisibility (coordinates factorialTerms coefficient)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)
open RationalSupMetric (rowDenominator)
open TerminalJetDivisibility (coordinates_at subst_coefficient)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalJetExponential (rationalJet rational_body_at)
open RationalArithmetic (multiply_guard)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length)
open TerminalFillingPolynomialProduct (fillingHorizon)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalFillingPolynomialProduct (subst_fillingHorizon)
open GaussianRationalLowCoefficientConvolution (exponent_outside)
open TerminalJetExponential (rationalBody add_zero_right multiply_zero_left)
open RationalFiniteSum (subst_sum sum_succ sum_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)
  (A : PTm 2) (r d U : PTm 1) (G : PTm 2)

def fullDerivativeRow := derivativeRow a A r d U G (commonWidth A r d a.words)

theorem full_derivative_at (i : PTm 1) (hi : Δ ⊢[PRAAx] lt i a.words) :
    let F := inst2 A i (var 0 : PTm 1)
    Δ ⊢[PRAAx] entry (fullDerivativeRow a A r d U G) i ≐
      rowJet A r d U G i (succ (fillingHorizon F (succ d) r)) (var 0) := by
  intro F
  let c := factorialTerms (TerminalJetDivisibility.exponents d U) U
  let J := commonWidth A r d a.words
  have width := width_covered A r d a.words i hi
  have tail := jet_tail (Γ := Δ) F r d c G (monus J (succ (fillingHorizon F (succ d) r))) (var 0 : PTm 1)
  simp only [jetWidth,slot_inst] at tail
  exact (derivative_row_at a A r d U G J i hi).eqTrans
    ((RationalSumSegments.sum_congr _ (eq_add_of_le width) (.eqRefl _)).eqTrans tail)

theorem full_derivative_gaussian (i : PTm 1) (hi : Δ ⊢[PRAAx] lt i a.words) :
    let F := inst2 A i (var 0 : PTm 1)
    let c := factorialTerms (TerminalJetDivisibility.exponents d U) U
    Δ ⊢[PRAAx] GaussianRationalFiniteSum.sum (gaussianJetBody F r d c G)
      (succ (fillingHorizon F (succ d) r)) (var 0) ≐
      pairT (entry (fullDerivativeRow a A r d U G) i) scalarZero := by
  intro F c
  have h := full_derivative_at a A r d U G i hi
  refine (embed_filling_jet F r d c G _ _).eqSymm.eqTrans (congrPairT ?_ (.eqRefl _))
  exact (RationalNormalForm.normalize_fixed_point _ (sum_well_formed _ _ _)).eqTrans h.eqSymm

#print axioms full_derivative_at
#print axioms full_derivative_gaussian

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
