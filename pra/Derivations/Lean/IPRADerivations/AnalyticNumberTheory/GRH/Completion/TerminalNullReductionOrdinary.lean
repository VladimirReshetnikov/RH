import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionActions

/-! Use the ordinary substitution coefficients for both comparisons. Only the derivative action carries the multi-index factorial. -/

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
open RationalArithmetic (multiply_guard)
open RationalNormalForm (normalize_well_formed)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalGaussianEmbedding (scalarOne)
open RationalSumConstants (multiply_one_right)
open RationalIntegerNormalization (subst_normalize)
open TerminalJetDivisibility (multiFact multiFact_succ subst_multiFact exponents exponents_at
  factorialTerms factorial_terms_at coordinate coefficient coordinates coordinates_at)
open LeanProofs.IPRA.Probability.SortingBound (fact_pos)
open TerminalJetChain (first first_at second second_at polynomial_at)
open TerminalFillingTraceLabelCounts (degreeCounts)
open GaussianRationalFubini (rowBody row_entry)
open RationalFiniteFubini (row)
open TerminalNullFrame.FamilyNetwork (slotPolynomial)
open RationalSumLinearity (sum_homogeneous scaled_term)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def ordinaryAccuracy (Ω : Set (Fm PTm 1)) (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ P)
      (multiply (natCode c) (a.retainedCoefficient P b l A s (traceHeightSum V r r) j))
      (column (first (slotScalar b S V r) Z) j (slotTerms b S V r) (var 0)) ∈ Ω

theorem ordinary_to_retained (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1)
    (h : a.ordinaryAccuracy (theory M x) P b l S V r A s Z J c) :
    a.retainedAccuracy (theory M x) P b l S V r A s (dividedMatrix a.Q b V r Z) J c := by
  intro j hj
  have ctx := prepend (h j hj) (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (agree_congr (.eqRefl _)
    (divided_column a.Q b S V r Z j _ _).eqSymm (item ctx 0))

def ordinaryAction (D I : PTm 1) (Ω : Set (Fm PTm 1)) (b S V r P : PTm 1)
    (F : PTm 2) (Z : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (coefficient (slotFilling b S V r) r d i ≐ GaussianRationalHorner.qzero) ∉ Ω →
    (TerminalFillingKronecker.totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    ∃ t : PTm 1, a.poweredCoefficient D I Ω P t ∧
      (RationalFiniteFubini.row (second F Z) i J (var 0) ≐
        multiply (natCode (inst2 (slotFactor a.Q b V r) i (var 0))) t) ∈ Ω

theorem ordinary_to_powered (D I b S V r P : PTm 1) (F : PTm 2) (Z : PTm 3) (J : PTm 1)
    (h : a.ordinaryAction D I (theory M x) b S V r P F Z J) :
    a.poweredAction D I (theory M x) b S V r P F (dividedMatrix a.Q b V r Z) J := by
  intro i hi live degree
  obtain ⟨t,⟨L,T,rows,eq⟩,value⟩ := h i hi live degree
  refine ⟨L,T,rows,?_⟩
  have ctx := prepend value (prepend eq (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) ctx
  refine (divided_row a.Q b V r Z F i J (var 0)).eqTrans
    ((multiply_congr (.eqRefl _) ((item ctx 0).eqTrans
      (multiply_congr (.eqRefl _) (item ctx 1)))).eqTrans ?_)
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  have pos := slot_factor_positive (Γ := []) a.Q b V r i (var 0 : PTm 1)
  exact (multiply_congr ((multiply_commutative _ _).eqTrans (inverse_nat _ pos.wk.wk))
    (.eqRefl _)).eqTrans ((multiply_commutative _ _).eqTrans
      (multiply_one_right _ (RationalFiniteSum.sum_well_formed _ _ _)))

#print axioms ordinary_to_retained
#print axioms ordinary_to_powered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
