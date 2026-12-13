import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionCoefficient

/-! Insert the common factor and project each product term onto the output coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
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
open GaussianRationalFubini (column columnBody column_entry columnSumBody column_sum_at subst_column)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1) (fit : a.fullFits v ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x)

def retainedData :=
  pairT (projectData a.p a.degree a.S (succ P) a.Q (a.commonFactor (succ P) b)
    (a.retainedRows (succ P) v)) l

include g hp ok fit

theorem grid_term_agrees (t : PTm 1) :
    qAgrees a.p (succ (succ P))
      (inst2 (embedBody (natCode projectedTerm)) t (a.retainedData P b l v))
      (inst2 (columnBody (a.projectionGrid P b l)) t (pairT v (var 0))) ∈ theory M x := by
  have ctx := prepend hp (prepend (a.word_weight_agrees g hp ok (succ P) v t fit)
    (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) ctx
  rw [visible_body_at]
  have e := column_entry (Γ := []) (a.projectionGrid P b l) t v (var 0 : PTm 1)
  unfold projectionGrid outputWeights at e
  simp only [grid_sample_at,projection_weight_at,slot_inst] at e
  refine q_agree_congr ((visible_congr (projected_term_at _ _ _ _ _ _ _ _ _)).eqTrans
    ((visible_mul _ _).eqTrans (qmul_commutative _ _))).eqSymm e.wk.wk.eqSymm ?_
  exact q_agree_mul (item ctx 0) (visible_integral _ _ (item ctx 0))
    (visible_integral _ _ (item ctx 0)) (q_agree_self _ _ (item ctx 0)) (item ctx 1)

#print axioms grid_term_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
