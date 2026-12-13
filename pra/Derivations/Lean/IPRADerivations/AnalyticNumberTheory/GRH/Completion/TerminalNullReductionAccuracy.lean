import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionCoefficient

/-! Reduce the substitution comparison to the original retained products with their natural multiplicative scale. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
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
open RationalGaussianRealPart (embed_congr)
open RationalGaussianEmbedding (embed_zero scalarZero)
open RationalArithmetic (recode recode_guard multiply subst_multiply)
open RationalNormalForm (normalize_fixed_point)
open RationalAlgebra (multiply_add multiply_negative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open SpreadCodedPAdicIntegrality (sDivisible_congr sDivisible_multiply sDivisible_congr_exp)
open RationalSupMetric (denominatorOf)
open RationalFiniteFubini (column)
open GaussianRationalFubini (columnBody column_entry)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def retainedAccuracy (Ω : Set (Fm PTm 1)) (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ P)
      (multiply (normalize (ZT.ofNat c) one)
        (a.retainedCoefficient P b l A s (traceHeightSum V r r) j))
      (column (TerminalJetChain.first (slotPolynomial a.Q b S V r) Z)
        j (slotTerms b S V r) (var 0)) ∈ Ω

theorem accuracy_of_retained (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (P b l S V r : PTm 1) (hl : lt l a.degree ∈ theory M x)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1)
    (h : a.retainedAccuracy (theory M x) P b l S V r A s Z J c) :
    a.coefficientAccuracy (theory M x) P b l S V r (fillingMatrix A s (traceHeightSum V r r))
      Z J c := by
  intro j hj
  have e := a.retained_coefficient_agrees g hp ok P b l hl A s (traceHeightSum V r r) j
  have ctx := prepend hp (prepend e (prepend (h j hj) (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  have primeP := item ctx 0
  have back := agrees_of_q_embed (q_agree_symm primeP (q_agree_embed primeP (item ctx 1)))
  refine agree_chain primeP (agree_integral_factor primeP ?_
    (SpreadCodedPAdicIntegrality.sDivisible_mono primeP (le_of_lt (le_refl (succ (succ P)))) back)) (item ctx 2)
  refine .impI ?_
  exact .botE _ (.impE (ValuationMul.not_dvd_one primeP.andE₁.wk)
    (dvd_congr (RationalIntegerNormalization.normalize_unit_denominator _) Prf.hyp0))

#print axioms accuracy_of_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
