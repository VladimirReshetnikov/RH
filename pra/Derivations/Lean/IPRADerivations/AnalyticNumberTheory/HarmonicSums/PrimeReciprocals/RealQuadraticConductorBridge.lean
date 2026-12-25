import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ConductorFrobeniusEulerBridge
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder
import IPRADerivations.Core.IntCancel
import IPRADerivations.DiophantineNumberTheory.FourSquares

/-! # Real quadratic conductor tower and all-odd-prime Frobenius-Euler bridge

Extends `ConductorFrobeniusEulerBridge` from `d + 1 = 4 c_d` (`d ≡ 3 (mod 4)`) to
`d = 4 c_d + 1` (`d ≡ 1 (mod 4)`) and hence to **every** odd prime `d > q`:

1. **Section 1 (`RealQuadraticTraceOrder`)**:
   Constructs `realQuadraticTraceOrder c d` representing `ℤ[(1 + √d)/2]` (`ω² - ω - c = 0`,
   `d = 4c + 1`). With the trivial involution `S = identityMat two`, the trace Gram matrix
   `[[2, 1], [1, 2c + 1]]` is positive definite of determinant `4c + 1 = d` (**odd / unramified
   at `2`**), with integral dual frame `RationalQuadratic.frame` built from
   `FourSquares.Wf (two * c) 0..3`. Proves `realQuadratic_star`, `realQuadratic_trace_metric`,
   `realQuadratic_valid`, `realQuadratic_entries`, `realQuadratic_field`, `realQuadratic_goodAt`,
   and `realQuadratic_tower`.
2. **Section 2 (`PosSquareWitnessAndProduct`)**:
   Introduces `PosSquareWitness Γ E e d d₀` (`W² = d₀ · e`), proves
   `PosSquareWitness.realQuadratic` via `W = 2ω - 1`, lifts it via
   `PosSquareWitness.tensorRight`, and combines it with `NegSquareWitness Γ E e d one` via
   `NegSquareWitness.of_negOne_and_posSquare` (`(i W)² = -d₀`).
3. **Section 3 (`RealQuadraticConductorTower`)**:
   Proves `conductor_realQuadratic_exists_frobSplitOrder`,
   `conductor_realQuadratic_natEuler_split_lower`, and
   `quadTwist_geomShell_of_conductor_and_modOneDisc` for `d = 4 c_d + 1`.
4. **Section 4 (`AllOddPrimeConductorBridge`)**:
   Splits every odd prime `d` modulo `4` (`odd_prime_mod_four_cases`) to prove
   `conductor_allOddPrime_exists_frobSplitOrder`,
   `conductor_allOddPrime_natEuler_split_lower`, and
   `quadTwist_geomShell_of_conductor` for **every** odd prime `d > q` with no mod-4 hypothesis.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr multiply_congr negative_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq subst_rationalEq rationalLE_congr subst_rationalLE)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative represents)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left matNeg matNeg_congr_matEq zeroMat)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalDeterminantFamily (boundedEntries)
open LeanProofs.IPRA.Analysis.RationalDeterminantOrder
  (border_diag_at diagLe diagLe_congr dualWitness dual_bounds dual_congr)
open LeanProofs.IPRA.Analysis.RationalDivision
  (rationalEq_add_congr rationalEq_add_zero_left rationalEq_multiply_congr rationalEq_of_eq
   rationalEq_recode rationalEq_refl rationalEq_symm rationalEq_trans
   rationalEq_zero_of_zabs_eq_zero)
open LeanProofs.IPRA.Analysis.RationalEmbeddedLength (entries identity_entries)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (term)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_fraction_iff embed embed_congr scalarOne scalarZero subst_scalarOne subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalImageProjector
  (connected scalar_coordinates subst_trivialIdempotent)
open LeanProofs.IPRA.Analysis.RationalIndependentColumns (subst_idempotent)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerBasis integerRect integer_add integer_identity integer_mul integer_neg integer_regular subst_integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_congr_matEq matKron_scale_right matMul_matKron)
open LeanProofs.IPRA.Analysis.RationalLocalSmith (nonzero_or_rationalEq_zero)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat identityMat_diag identityMat_off matEq matEq_at matEq_of_eq matEq_refl
   matEq_symm matEq_trans matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
   matMul_id_right subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_right scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (diagSumBody inst2_diagSumBody matSub matSub_congr_matEq matSub_self matTrace matTrace_congr_matEq
   metricGram)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalMetricGraph
  (TraceOrder boundedOrder simpleTensor simple_vector tensor_action tensor_height_one)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
  (IndexData Tower standard_unit tensor_unit)
open LeanProofs.IPRA.Analysis.RationalRepresentations (represents_add represents_multiply represents_self)
open LeanProofs.IPRA.Analysis.RationalRepresentationOrder (zt_eq_of_rationalEq_repr)
open LeanProofs.IPRA.Analysis.RationalSelectedTests (algMul_assoc algMul_left_comm)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_represents subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algCoords_regRep algMul basisTraceGram basisTraceGram_symmetric colOfMat isCommRatAlg
   isRatAlg isRatAlg_leftUnit isStarAlg isStarAlgBasis matMul_stdCol regRep
   regRep_congr_matEq regRep_stdCol stdCol subst_basisTraceGram subst_inRegAlg subst_stdCol)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf denominatorOf_positive numeratorOf)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo
  (at00 at01 at10 at11 dot first high integer_generators integer_negative integer_square
   low of_entries pair product second square stack subst_pair subst_square sum_square sum_two)
open LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees (binary_degree odd_degree product_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors (Away Chain Conductor)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (not_dvd_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ReciprocalWindow (layer layerInput width)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul val_unique_all)
open LeanProofs.IPRA.DiophantineNumberTheory.FourSquares (Wf four_squares)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.WeightedSelection (denominator weight)
open LeanProofs.IPRA.IntOrder (zabs_mul)

-- ============================================================================
-- Section 1: Real quadratic trace order `ℤ[(1 + √d)/2]` (`d = 4c + 1`)
-- ============================================================================

section RealQuadraticTraceOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Companion matrix `[[0, c], [1, 1]]` for `ω² - ω - c = 0`. -/
def realCompanion (c : PTm n) : PTm n :=
  square scalarZero (natCode c) scalarOne scalarOne

/-- Basis table `[I₂, realCompanion c]` for `ℤ[(1 + √d)/2]`. -/
def realBasis (c : PTm n) : PTm n :=
  pair (identityMat two) (realCompanion c)

/-- Trace Gram matrix `[[2, 1], [1, 2c + 1]]` (with trivial involution `I₂`). -/
def realMetric (c : PTm n) : PTm n :=
  square (natCode two) scalarOne scalarOne (natCode (two * c + one))

/-- Integral adjugate `[[2c + 1, -1], [-1, 2]]` with `realMetric c * realAdjugate c = d · I₂`. -/
def realAdjugate (c : PTm n) : PTm n :=
  square (natCode (two * c + one)) (negative scalarOne) (negative scalarOne) (natCode two)

/-- Parameterized `TraceOrder` for `ℤ[(1 + √d)/2]` with trivial involution `I₂`
and `RationalQuadratic.frame x y z t` (`x² + y² + z² + t² = 2c`). -/
def realQuadraticTables (c d x y z t : PTm n) : TraceOrder n :=
  ⟨realBasis c, stdCol two zero, identityMat two, two,
    RationalQuadratic.frame x y z t, two + two + two, d⟩

/-- Canonical `TraceOrder` for `ℤ[(1 + √d)/2]` using `FourSquares.Wf (two * c)`. -/
def realQuadraticTraceOrder (c d : PTm n) : TraceOrder n :=
  realQuadraticTables c d (Wf (two * c) 0) (Wf (two * c) 1) (Wf (two * c) 2) (Wf (two * c) 3)

private theorem subst_realCompanion {m : ℕ} (σ : Fin n → PTm m) (c : PTm n) :
    Syn.subst σ (realCompanion c) = realCompanion (Syn.subst σ c) := by
  simp only [realCompanion, subst_square, subst_scalarZero, subst_scalarOne, subst_natCode]

private theorem subst_realBasis {m : ℕ} (σ : Fin n → PTm m) (c : PTm n) :
    Syn.subst σ (realBasis c) = realBasis (Syn.subst σ c) := by
  simp only [realBasis, subst_pair, subst_identityMat, subst_realCompanion,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_realAdjugate {m : ℕ} (σ : Fin n → PTm m) (c : PTm n) :
    Syn.subst σ (realAdjugate c) = realAdjugate (Syn.subst σ c) := by
  simp only [realAdjugate, subst_square, subst_natCode, subst_scalarOne,
    RationalArithmetic.subst_negative, PTm.subst_add, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem real_companion_column (c : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (realCompanion c) zero two) (stdCol two one) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact RationalTwoByTwo.columns
    ((at00 _ _ _ _).eqTrans (identityMat_off _ _ _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (identityMat_diag _ _ _ high high (.eqRefl _)).eqSymm)

private theorem real_algebra (c : PTm n) :
    Γ ⊢[PRAAx] isCommRatAlg (realBasis c) (stdCol two zero) two :=
  RationalTwoByTwo.companion_algebra (real_companion_column c)

private theorem real_power_basis (c : PTm n) :
    Γ ⊢[PRAAx] RationalMetricGraph.powerBasis (realBasis c) two :=
  RationalTwoByTwo.powers (real_companion_column c)

private theorem real_basis_zero (c : PTm n) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.MasterCertificate.entry (realBasis c) zero ≐ identityMat two :=
  first _ _

private theorem real_basis_one (c : PTm n) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.MasterCertificate.entry (realBasis c) one ≐ realCompanion c :=
  second _ _

private theorem real_id_square :
    Γ ⊢[PRAAx] matEq (identityMat (two : PTm n))
      (square scalarOne scalarZero scalarZero scalarOne) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact of_entries
    ((identityMat_diag _ _ _ low low (.eqRefl _)).eqTrans (at00 _ _ _ _).eqSymm)
    ((identityMat_off _ _ _ low high ne).eqTrans (at01 _ _ _ _).eqSymm)
    ((identityMat_off _ _ _ high low (Order.ne_symm ne)).eqTrans (at10 _ _ _ _).eqSymm)
    ((identityMat_diag _ _ _ high high (.eqRefl _)).eqTrans (at11 _ _ _ _).eqSymm)

/-- With trivial involution `I₂`, `realBasis c` forms a rational star algebra. -/
theorem realQuadratic_star (c : PTm n) :
    Γ ⊢[PRAAx] isStarAlg (realBasis c) (stdCol two zero) (identityMat two) two := by
  refine .andI (real_algebra c) (.andI (matMul_id_left (identityMat two) two two) ?_)
  unfold isStarAlgBasis
  ipra_enter [hi] using [subst_matEq, subst_matMul,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_realBasis, subst_identityMat, RationalStarAlgebraTraceForm.subst_regRep,
    RationalStarAlgebraTraceForm.subst_colOfMat]
  ipra_scope i sh _
  have hcol : _ ⊢[PRAAx] matEq (regRep (realBasis (sh c)) two (colOfMat (identityMat two) i two))
      (LeanProofs.IPRA.Foundations.MasterCertificate.entry (realBasis (sh c)) i) two two :=
    regRep_stdCol (realBasis (sh c)) two i hi
  exact matEq_trans (matMul_id_left _ two two)
    (matEq_trans (matMul_id_right _ two two) (matEq_symm hcol))

private theorem real_gram_at {i j A B : PTm n} (c : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (a : Γ ⊢[PRAAx] matEq (regRep (realBasis c) two (colOfMat (identityMat two) i two)) A two two)
    (b : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.MasterCertificate.entry (realBasis c) j ≐ B) :
    Γ ⊢[PRAAx] cell (basisTraceGram (realBasis c) (identityMat two) two) i j ≐
      matTrace (matMul A B two two two) two :=
  (RationalStarAlgebraTraceForm.basisTraceGram_at _ _ _ _ _ hi hj).eqTrans
    (matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ a)
      (matMul_congr_right _ _ _ _ (matEq_of_eq b))))

private theorem real_trace_square (a b c d : PTm n) :
    Γ ⊢[PRAAx] matTrace (square a b c d) two ≐ add a d := by
  refine (sum_two diagSumBody _).eqTrans ?_
  simp only [term, inst2_diagSumBody]
  exact add_congr (at00 _ _ _ _) (at11 _ _ _ _)

/-- Exact trace Gram matrix `basisTraceGram (realBasis c) I₂ 2 = [[2, 1], [1, 2c + 1]]`. -/
theorem realQuadratic_trace_metric (c : PTm n) :
    Γ ⊢[PRAAx] matEq (basisTraceGram (realBasis c) (identityMat two) two) (realMetric c) two two := by
  have r0 : Γ ⊢[PRAAx] matEq (regRep (realBasis c) two (colOfMat (identityMat two) zero two))
      (identityMat two) two two :=
    matEq_trans (regRep_stdCol (realBasis c) two zero low) (matEq_of_eq (real_basis_zero c))
  have r1 : Γ ⊢[PRAAx] matEq (regRep (realBasis c) two (colOfMat (identityMat two) one two))
      (realCompanion c) two two :=
    matEq_trans (regRep_stdCol (realBasis c) two one high) (matEq_of_eq (real_basis_one c))
  have g00 : Γ ⊢[PRAAx] cell (basisTraceGram (realBasis c) (identityMat two) two) zero zero ≐ natCode two :=
    (real_gram_at c low low r0 (real_basis_zero c)).eqTrans
      ((matTrace_congr_matEq (matEq_trans (matMul_id_left _ two two) real_id_square)).eqTrans
        ((real_trace_square _ _ _ _).eqTrans (by ipra_natcode)))
  have g01 : Γ ⊢[PRAAx] cell (basisTraceGram (realBasis c) (identityMat two) two) zero one ≐ scalarOne :=
    (real_gram_at c low high r0 (real_basis_one c)).eqTrans
      ((matTrace_congr_matEq (matMul_id_left (realCompanion c) two two)).eqTrans
        ((real_trace_square _ _ _ _).eqTrans (by ipra_natcode)))
  have g10 : Γ ⊢[PRAAx] cell (basisTraceGram (realBasis c) (identityMat two) two) one zero ≐ scalarOne :=
    (real_gram_at c high low r1 (real_basis_zero c)).eqTrans
      ((matTrace_congr_matEq (matMul_id_right (realCompanion c) two two)).eqTrans
        ((real_trace_square _ _ _ _).eqTrans (by ipra_natcode)))
  have g11 : Γ ⊢[PRAAx] cell (basisTraceGram (realBasis c) (identityMat two) two) one one ≐
      natCode (two * c + one) := by
    have hsq : Γ ⊢[PRAAx] matEq (matMul (realCompanion c) (realCompanion c) two two two)
        (square (natCode c) (natCode c) scalarOne (natCode (c + one))) two two := by
      unfold realCompanion; apply product <;> unfold dot <;> ipra_natcode
    exact (real_gram_at c high high r1 (real_basis_one c)).eqTrans
      ((matTrace_congr_matEq hsq).eqTrans
        ((real_trace_square _ _ _ _).eqTrans (by ipra_natcode)))
  exact of_entries (g00.eqTrans (at00 _ _ _ _).eqSymm) (g01.eqTrans (at01 _ _ _ _).eqSymm)
    (g10.eqTrans (at10 _ _ _ _).eqSymm) (g11.eqTrans (at11 _ _ _ _).eqSymm)

private theorem real_integral_entry (t : PTm n) : Γ ⊢[PRAAx] denominatorOf (natCode t) ≐ one :=
  RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat t)

private theorem real_integer_basis (c : PTm n) :
    Γ ⊢[PRAAx] integerBasis (realBasis c) two :=
  integer_generators (integer_square (real_integral_entry zero) (real_integral_entry c)
    (real_integral_entry one) (real_integral_entry one))

private theorem real_times_adjugate {c d : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * c * two + one) :
    Γ ⊢[PRAAx] matEq (matMul (realMetric c) (realAdjugate c) two two two)
      (RationalBorderScale.border d two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have hdiag : Γ ⊢[PRAAx] add (multiply (natCode two) (natCode (two * c + one)))
      (multiply scalarOne (negative scalarOne)) ≐ natCode d := by
    have h1 : Γ ⊢[PRAAx] add (multiply (natCode two) (natCode (two * c + one)))
        (multiply scalarOne (negative scalarOne)) ≐ natCode (two * c * two + one) := by
      ipra_natcode
    exact h1.eqTrans (LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds.natCode_congr disc.eqSymm)
  have hdiag' : Γ ⊢[PRAAx] add (multiply scalarOne (negative scalarOne))
      (multiply (natCode (two * c + one)) (natCode two)) ≐ natCode d := by
    have h1 : Γ ⊢[PRAAx] add (multiply scalarOne (negative scalarOne))
        (multiply (natCode (two * c + one)) (natCode two)) ≐ natCode (two * c * two + one) := by
      ipra_natcode
    exact h1.eqTrans (LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds.natCode_congr disc.eqSymm)
  refine matEq_trans ?_ (of_entries
    ((at00 _ _ _ _).eqTrans (border_diag_at d low).eqSymm)
    ((at01 _ _ _ _).eqTrans (RationalNegacyclic.border_off d low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (RationalNegacyclic.border_off d high low (Order.ne_symm ne)).eqSymm)
    ((at11 _ _ _ _).eqTrans (border_diag_at d high).eqSymm))
  unfold realMetric realAdjugate
  apply product <;> unfold dot
  · exact hdiag
  · ipra_natcode
  · ipra_natcode
  · exact hdiag'

private theorem real_frame_gram {c x y z t : PTm n}
    (repr : Γ ⊢[PRAAx] x * x + y * y + (z * z + t * t) ≐ two * c) :
    let r := two + two + two
    Γ ⊢[PRAAx] matEq (metricGram (identityMat r) (RationalQuadratic.frame x y z t) r two)
      (realAdjugate c) two two := by
  intro r
  have lengths : Γ ⊢[PRAAx] matEq
      (RationalTwoByTwo.gram (RationalBlockMatrices.vcatMat (RationalQuadratic.leg x y)
        (RationalQuadratic.leg z t) two two two) (two + two) two)
      (RationalQuadratic.firstOnly (x * x + y * y + (z * z + t * t))) two two := by
    refine matEq_trans (stack (RationalQuadratic.leg_gram x y) (RationalQuadratic.leg_gram z t)) ?_
    unfold RationalQuadratic.firstOnly
    apply sum_square <;> ipra_natcode
  refine matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))
    (matEq_trans (stack lengths RationalQuadratic.corner_gram) ?_)
  unfold RationalQuadratic.firstOnly realAdjugate
  apply sum_square
  · exact Prf.eqTrans (by ipra_natcode)
      (LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds.natCode_congr
        (congrAdd repr (.eqRefl one)))
  · ipra_natcode
  · ipra_natcode
  · ipra_natcode

private theorem real_capped {c d : PTm n} (hc : Γ ⊢[PRAAx] le one c)
    (disc : Γ ⊢[PRAAx] d ≐ two * c * two + one) :
    Γ ⊢[PRAAx] diagLe (realAdjugate c) (RationalBorderScale.border d two) two := by
  have h1 : Γ ⊢[PRAAx] le (two * c + one) d := by
    ipra_le 2 * sl hc + 2 with natEq disc
  have h2 : Γ ⊢[PRAAx] le two d := by
    ipra_le 4 * sl hc + 3 with natEq disc
  unfold diagLe
  ipra_enter [hi] with [h1, h2] using [subst_rationalLE, subst_cell, subst_realAdjugate,
    RationalBorderScale.subst_border]
  ipra_rcases bit_of_lt_two hi as l | r with [h1, h2]
  · ipra_rw [l] using [subst_rationalLE, subst_cell]
    exact rationalLE_congr (at00 _ _ _ _).eqSymm (border_diag_at _ low).eqSymm
      (LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds.natCode_order _ _ h1)
  · ipra_rw [r] using [subst_rationalLE, subst_cell]
    exact rationalLE_congr (at11 _ _ _ _).eqSymm (border_diag_at _ high).eqSymm
      (LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds.natCode_order _ _ h2)

/-- Validity of `realQuadraticTraceOrder c d` for `d = 4c + 1` with `c ≥ 1` (scale = `d`, odd!). -/
theorem realQuadratic_valid {c d : PTm n} (hc : Γ ⊢[PRAAx] le one c)
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] (realQuadraticTraceOrder c d).valid := by
  have disc' : Γ ⊢[PRAAx] d ≐ two * c * two + one :=
    disc.eqTrans (by ipra_ring)
  have hd_pos : Γ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) disc.eqSymm (le_add_left one (two * two * c))
  have hrepr : Γ ⊢[PRAAx] Wf (two * c) 0 * Wf (two * c) 0 + Wf (two * c) 1 * Wf (two * c) 1 +
      (Wf (two * c) 2 * Wf (two * c) 2 + Wf (two * c) 3 * Wf (two * c) 3) ≐ two * c :=
    Prf.eqTrans (by ipra_ring) (four_squares (two * c))
  have pairing := real_frame_gram hrepr
  have cert : Γ ⊢[PRAAx] dualWitness (realMetric c)
      (RationalQuadratic.frame (Wf (two * c) 0) (Wf (two * c) 1) (Wf (two * c) 2) (Wf (two * c) 3))
      two (two + two + two) d :=
    .andI hd_pos
      (.andI (matEq_trans (matMul_congr_right _ _ _ _ pairing) (real_times_adjugate disc'))
        (diagLe_congr (matEq_symm pairing) (matEq_refl _ _ _) (real_capped hc disc')))
  have cert' := dual_congr (matEq_symm (realQuadratic_trace_metric c)) cert
  exact .andI Common.one_le_two (.andI (realQuadratic_star c) (.andI (real_integer_basis c)
    (.andI (integer_identity two)
      (.andI (RationalMetricGraph.power_top (real_power_basis c) Common.one_le_two) cert'))))

private theorem natural_bound_rq {a H : PTm n} (h : Γ ⊢[PRAAx] le a H) :
    Γ ⊢[PRAAx] bounded (embed (natCode a)) H one :=
  (bounded_fraction_iff H (le_refl one) (le_refl one) (natCode_represents a)).iffMpr
    (mul_le_mul_right one (le_congr (zabs_ofNat a).eqSymm (.eqRefl _) h))

/-- Entry bound `boundedEntries (realBasis c) two two c` for `c ≥ 1`. -/
theorem realQuadratic_entries {c : PTm n} (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] boundedEntries (realBasis c) two two c :=
  RationalTwoByTwo.pair_entries (identity_entries two hc)
    (RationalTwoByTwo.square_entries (natural_bound_rq (zero_le c))
      (natural_bound_rq (le_refl c)) (natural_bound_rq hc) (natural_bound_rq hc))

private theorem val_self_rq {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p p ≐ one := by
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  refine val_unique_all hp2 (e := one) (c := one) ?_ ?_
  · have h1 : Γ ⊢[PRAAx] pw p one ≐ p :=
      (pw_succ p zero).eqTrans ((congrMul (pw_zero p) (.eqRefl p)).eqTrans (one_mul p))
    exact (congrMul h1 (.eqRefl one)).eqTrans (Common.mul_one_right p) |>.eqSymm
  · have h1r : Γ ⊢[PRAAx] rem one p ≐ one :=
      (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hp2)) hp2).andE₂
    exact .impI (succ_ne_zero (a := zero) (h1r.wk.eqSymm.eqTrans Prf.hyp0))

private theorem no_nat_d_mul_sq_eq_sq {d u v : PTm n}
    (hp : Γ ⊢[PRAAx] prime d) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (heq : Γ ⊢[PRAAx] d * (u * u) ≐ v * v) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hd_s : Γ ⊢[PRAAx] d ≐ succ (pred d) :=
    Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have hu_s : Γ ⊢[PRAAx] u ≐ succ (pred u) := Common.pos_of_one_le hu
  have hv_s : Γ ⊢[PRAAx] v ≐ succ (pred v) := Common.pos_of_one_le hv
  have hvl : Γ ⊢[PRAAx] val d (d * (u * u)) ≐ one + (val d u + val d u) :=
    (val_mul hp hd_s (Common.pos_mul hu_s hu_s)).eqTrans
      (congrAdd (val_self_rq hp) (val_mul hp hu_s hu_s))
  have hvr : Γ ⊢[PRAAx] val d (v * v) ≐ val d v + val d v :=
    val_mul hp hv_s hv_s
  have hpar : Γ ⊢[PRAAx] rem (one + (val d u + val d u)) two ≐ rem (val d v + val d v) two :=
    congrAp2 remF (hvl.eqSymm.eqTrans ((val_congr d heq).eqTrans hvr)) (.eqRefl two)
  have hl_eq : Γ ⊢[PRAAx] one + (val d u + val d u) ≐ one + two * val d u := by ipra_ring
  have hl : Γ ⊢[PRAAx] rem (one + (val d u + val d u)) two ≐ one :=
    (rem_of_eq hl_eq).eqTrans
      ((Division.rem_add_mul one two _).eqTrans ((Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂))
  have hr_eq : Γ ⊢[PRAAx] val d v + val d v ≐ zero + two * val d v := by ipra_ring
  have hr : Γ ⊢[PRAAx] rem (val d v + val d v) two ≐ zero :=
    (rem_of_eq hr_eq).eqTrans
      ((Division.rem_add_mul zero two _).eqTrans (rem_zero two))
  exact succ_ne_zero (a := zero) (hl.eqSymm.eqTrans (hpar.eqTrans hr))

private theorem matEq_two_two_rq {A B : PTm n}
    (h00 : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero))
    (h01 : Γ ⊢[PRAAx] rationalEq (cell A zero one) (cell B zero one))
    (h10 : Γ ⊢[PRAAx] rationalEq (cell A one zero) (cell B one zero))
    (h11 : Γ ⊢[PRAAx] rationalEq (cell A one one) (cell B one one)) :
    Γ ⊢[PRAAx] matEq A B two two := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] with [h00, h01, h10, h11] using [subst_rationalEq, subst_cell]
  ipra_rcases bit_of_lt_two hi as i0 | i1 with [h00, h01, h10, h11]
  · ipra_rcases bit_of_lt_two hj as j0 | j1 with [i0, h00, h01]
    · ipra_rw [i0, j0] using [subst_rationalEq, subst_cell]; exact h00
    · ipra_rw [i0, j1] using [subst_rationalEq, subst_cell]; exact h01
  · ipra_rcases bit_of_lt_two hj as j0 | j1 with [i1, h10, h11]
    · ipra_rw [i1, j0] using [subst_rationalEq, subst_cell]; exact h10
    · ipra_rw [i1, j1] using [subst_rationalEq, subst_cell]; exact h11

private theorem regRep_real_entry_eq {c v : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul (regRep (realBasis c) two v) v two two one) v two one) :
    let a := cell v zero zero
    let b := cell v one zero
    (Γ ⊢[PRAAx] rationalEq (add (multiply a a) (multiply (natCode c) (multiply b b))) a) ∧
    (Γ ⊢[PRAAx] rationalEq (add (multiply a b) (multiply b (add a b))) b) := by
  intro a b
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hA : Γ ⊢[PRAAx] matEq (regRep (realBasis c) two v)
      (square a (multiply (natCode c) b) b (add a b)) two two := by
    have hreg0 : Γ ⊢[PRAAx] matEq (colOfMat (regRep (realBasis c) two v) zero two) v two one :=
      matEq_trans (matEq_symm (matMul_stdCol (regRep (realBasis c) two v) two two zero low))
        (algCoords_regRep (realBasis c) (stdCol two zero) two v (real_algebra c).andE₁)
    have hreg1 : Γ ⊢[PRAAx] matEq (colOfMat (regRep (realBasis c) two v) one two)
        (matMul (realCompanion c) v two two one) two one :=
      matEq_trans (matEq_symm (matMul_stdCol (regRep (realBasis c) two v) two two one high))
        (matEq_trans (algMul_comm (real_algebra c) v (stdCol two one))
          (matMul_congr_left v two two one
            (matEq_trans (regRep_stdCol (realBasis c) two one high) (matEq_of_eq (real_basis_one c)))))
    have hc00 : Γ ⊢[PRAAx] rationalEq (cell (regRep (realBasis c) two v) zero zero) a :=
      rationalEq_trans (rationalEq_of_eq (RationalStarAlgebraTraceForm.colOfMat_at _ zero two zero low).eqSymm)
        (matEq_at hreg0 low hz)
    have hc10 : Γ ⊢[PRAAx] rationalEq (cell (regRep (realBasis c) two v) one zero) b :=
      rationalEq_trans (rationalEq_of_eq (RationalStarAlgebraTraceForm.colOfMat_at _ zero two one high).eqSymm)
        (matEq_at hreg0 high hz)
    have hm0 : Γ ⊢[PRAAx] cell (matMul (realCompanion c) v two two one) zero zero ≐
        add (multiply scalarZero a) (multiply (natCode c) b) :=
      (RationalTwoByTwo.product_at (realCompanion c) v low hz).eqTrans
        (RationalTwoByTwo.dot_congr (at00 _ _ _ _) (at01 _ _ _ _) (.eqRefl _) (.eqRefl _))
    have hm1 : Γ ⊢[PRAAx] cell (matMul (realCompanion c) v two two one) one zero ≐
        add (multiply scalarOne a) (multiply scalarOne b) :=
      (RationalTwoByTwo.product_at (realCompanion c) v high hz).eqTrans
        (RationalTwoByTwo.dot_congr (at10 _ _ _ _) (at11 _ _ _ _) (.eqRefl _) (.eqRefl _))
    have hc01 : Γ ⊢[PRAAx] rationalEq (cell (regRep (realBasis c) two v) zero one) (multiply (natCode c) b) :=
      rationalEq_trans (rationalEq_of_eq (RationalStarAlgebraTraceForm.colOfMat_at _ one two zero low).eqSymm)
        (rationalEq_trans (matEq_at hreg1 low hz)
          (rationalEq_trans (rationalEq_of_eq hm0)
            (rationalEq_trans (rationalEq_add_congr (rationalEq_of_eq (RationalDivision.multiply_zero_left a))
              (rationalEq_refl _))
              (rationalEq_add_zero_left _))))
    have hc11 : Γ ⊢[PRAAx] rationalEq (cell (regRep (realBasis c) two v) one one) (add a b) :=
      rationalEq_trans (rationalEq_of_eq (RationalStarAlgebraTraceForm.colOfMat_at _ one two one high).eqSymm)
        (rationalEq_trans (matEq_at hreg1 high hz)
          (rationalEq_trans (rationalEq_of_eq hm1)
            (rationalEq_add_congr
              (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_left a)) (rationalEq_recode a))
              (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_left b)) (rationalEq_recode b)))))
    exact matEq_two_two_rq
      (rationalEq_trans hc00 (rationalEq_of_eq (at00 _ _ _ _).eqSymm))
      (rationalEq_trans hc01 (rationalEq_of_eq (at01 _ _ _ _).eqSymm))
      (rationalEq_trans hc10 (rationalEq_of_eq (at10 _ _ _ _).eqSymm))
      (rationalEq_trans hc11 (rationalEq_of_eq (at11 _ _ _ _).eqSymm))
  have hPv := matEq_trans (matMul_congr_left v two two one (matEq_symm hA)) fix
  constructor
  · have hrow0 := matEq_at hPv low hz
    have hp0 : Γ ⊢[PRAAx] cell (matMul (square a (multiply (natCode c) b) b (add a b)) v two two one) zero zero ≐
        add (multiply a a) (multiply (multiply (natCode c) b) b) :=
      (RationalTwoByTwo.product_at _ v low hz).eqTrans
        (RationalTwoByTwo.dot_congr (at00 _ _ _ _) (at01 _ _ _ _) (.eqRefl _) (.eqRefl _))
    exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl _)
      (rationalEq_of_eq (RationalAlgebra.multiply_associative (natCode c) b b).eqSymm))
      (rationalEq_trans (rationalEq_of_eq hp0.eqSymm) hrow0)
  · have hrow1 := matEq_at hPv high hz
    have hp1 : Γ ⊢[PRAAx] cell (matMul (square a (multiply (natCode c) b) b (add a b)) v two two one) one zero ≐
        add (multiply b a) (multiply (add a b) b) :=
      (RationalTwoByTwo.product_at _ v high hz).eqTrans
        (RationalTwoByTwo.dot_congr (at10 _ _ _ _) (at11 _ _ _ _) (.eqRefl _) (.eqRefl _))
    exact rationalEq_trans (rationalEq_add_congr
      (rationalEq_of_eq (RationalAlgebra.multiply_commutative a b))
      (rationalEq_of_eq (RationalAlgebra.multiply_commutative b (add a b))))
      (rationalEq_trans (rationalEq_of_eq hp1.eqSymm) hrow1)

/-- For `prime d` and `d = 4c + 1`, `realQuadraticTraceOrder c d` is a rational field. -/
theorem realQuadratic_field {c d : PTm n}
    (hd : Γ ⊢[PRAAx] prime d) (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] isRatField (realBasis c) (stdCol two zero) two := by
  have hc : Γ ⊢[PRAAx] le one c := by
    ipra_rcases zero_or_succ c as h0 | hs with [hd, disc]
    · have h1 : _ ⊢[PRAAx] d ≐ one :=
        disc.eqTrans ((congrAdd (congrMul (.eqRefl (two * two)) h0) (.eqRefl one)).eqTrans (by ipra_ring))
      exact .botE _ (lt_irrefl one Fm.bot (lt_congr (.eqRefl one) h1 hd.andE₁))
    · exact le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _)
  have ok := realQuadratic_valid hc disc
  unfold TraceOrder.valid boundedOrder at ok
  ipra_rcases ok as ⟨_, s, _, _, _, w⟩
  have piv : Γ ⊢[PRAAx] RationalSymmetricFactorization.positivePivots
      (basisTraceGram (realBasis c) (identityMat two) two) two :=
    (dual_bounds (basisTraceGram_symmetric _ _ _ _ s) w).andE₁
  have conn : Γ ⊢[PRAAx] connected (realBasis c) (stdCol two zero) two := by
    unfold connected
    ipra_enter [reg, idem] with [hd, disc, piv] using
      [subst_inRegAlg, subst_stdCol, subst_realBasis, subst_idempotent, subst_trivialIdempotent,
       RationalSymmetricFactorization.subst_positivePivots, subst_basisTraceGram, subst_identityMat]
    ipra_scope P sh Δ
    let v := algCoords P (stdCol two zero) two
    have hfix : Δ ⊢[PRAAx] matEq (matMul (regRep (realBasis (sh c)) two v) v two two one) v two one :=
      matEq_trans (matMul_congr_left v two two one (matEq_symm reg))
        (matEq_trans (matEq_symm (matMul_assoc P P (stdCol two zero) two two two one))
          (matMul_congr_left (stdCol two zero) two two one idem))
    let a := cell v zero zero
    let b := cell v one zero
    refine .orE (nonzero_or_rationalEq_zero b) ?_ ?_
    · -- `b ≠ 0`: derive `d * (r * |q|)² = (r * s)²` and contradict `prime d`.
      let Δ₁ : List (Fm PTm (n + 1)) := RationalPrimeValuation.nonzero b :: Δ
      have hbne : Δ₁ ⊢[PRAAx] RationalPrimeValuation.nonzero b := Prf.hyp0
      obtain ⟨hrow0, hrow1⟩ := regRep_real_entry_eq hfix.wk
      let p := numeratorOf a; let r := denominatorOf a
      let q := numeratorOf b; let s := denominatorOf b
      have hr : Δ₁ ⊢[PRAAx] le one r := denominatorOf_positive a
      have hs : Δ₁ ⊢[PRAAx] le one s := denominatorOf_positive b
      have hrepA := represents_self (Γ := Δ₁) a
      have hrepB := represents_self (Γ := Δ₁) b
      have hrepAA := represents_multiply a a p p r r hrepA hrepA
      have hrepBB := represents_multiply b b q q s s hrepB hrepB
      have hrepCBB := represents_multiply (natCode (sh c)) (multiply b b) (ZT.ofNat (sh c)) (q * q)
        one (s * s) (natCode_represents (Γ := Δ₁) (sh c)) hrepBB
      have hrep0L := represents_add _ _ _ _ _ _ hrepAA hrepCBB
      have hz0 := zt_eq_of_rationalEq_repr hrep0L hrepA hrow0
      have hrepAB := represents_multiply a b p q r s hrepA hrepB
      have hrepApB := represents_add a b p q r s hrepA hrepB
      have hrepBApB := represents_multiply b (add a b) q (p * ZT.ofNat s + q * ZT.ofNat r) s (r * s)
        hrepB hrepApB
      have hrep1L := represents_add _ _ _ _ _ _ hrepAB hrepBApB
      have hz1 := zt_eq_of_rationalEq_repr hrep1L hrepB hrow1
      have hq_ne : Δ₁ ⊢[PRAAx] neg (ZT.eq q (ZT.natLit 0)) := .impI <|
        have hqz : (ZT.eq q (ZT.natLit 0) :: Δ₁) ⊢[PRAAx] zabs q ≐ zero :=
          (zabs_congr (ZT.toZ_eq Prf.hyp0)).eqTrans (zabs_ofNat zero)
        lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) hqz hbne.wk)
      have hfac1 : Δ₁ ⊢[PRAAx] ZT.eq
          (q * (ZT.ofNat (r * s * s) * (ZT.ofNat two * ZT.ofNat s * p + ZT.ofNat r * q - ZT.ofNat r * ZT.ofNat s)))
          (ZT.natLit 0) := by
        apply ZT.derive
        have h1' := ZT.toZ_eq hz1
        ipra_simps
        simp only [Nat.cast_zero] at *
        linear_combination h1'
      have hlin : Δ₁ ⊢[PRAAx] ZT.eq
          (ZT.ofNat two * ZT.ofNat s * p + ZT.ofNat r * q) (ZT.ofNat r * ZT.ofNat s) := by
        have hcancel1 := zt_mul_cancel_left hq_ne hfac1
        have hpos : Δ₁ ⊢[PRAAx] le one (r * s * s) :=
          Common.one_le_mul _ _ (Common.one_le_mul _ _ hr hs) hs
        have hsub0 := zt_mul_cancel_left (zt_ofNat_nonzero hpos) hcancel1
        apply ZT.derive
        have hs0 := ZT.toZ_eq hsub0
        ipra_simps
        simp only [Nat.cast_zero] at *
        linear_combination hs0
      have hsq_zt : Δ₁ ⊢[PRAAx] ZT.eq
          (ZT.ofNat (sh d) * ((ZT.ofNat (r * r) * q) * (ZT.ofNat (r * r) * q)))
          ((ZT.ofNat (r * r) * ZT.ofNat s) * (ZT.ofNat (r * r) * ZT.ofNat s)) := by
        apply ZT.derive
        have h0' := ZT.toZ_eq hz0
        have hl' := ZT.toZ_eq hlin
        have hdZ := natEq (disc.wk : Δ₁ ⊢[PRAAx] sh d ≐ two * two * sh c + one)
        ipra_simps
        have hdZ' : Groth.ι (Q.mk Δ₁ (sh d)) =
            (0 + 1 + 1) * (0 + 1 + 1) * Groth.ι (Q.mk Δ₁ (sh c)) + (0 + 1) := hdZ
        linear_combination 4 * Groth.ι (Q.mk Δ₁ r) * h0' -
          Groth.ι (Q.mk Δ₁ r) ^ 2 *
            (2 * Groth.ι (Q.mk Δ₁ s) * ZT.toZ Δ₁ p - Groth.ι (Q.mk Δ₁ r) * Groth.ι (Q.mk Δ₁ s) -
              Groth.ι (Q.mk Δ₁ r) * ZT.toZ Δ₁ q) * hl' +
          (Groth.ι (Q.mk Δ₁ r) ^ 2 * ZT.toZ Δ₁ q) ^ 2 * hdZ'
      have hsq_nat : Δ₁ ⊢[PRAAx] sh d * (((r * r) * zabs q) * ((r * r) * zabs q)) ≐
          ((r * r) * s) * ((r * r) * s) := by
        have hza := zabs_congr (ZT.toZ_eq hsq_zt)
        have hL : Δ₁ ⊢[PRAAx] zabs (ZT.ofNat (sh d) * ((ZT.ofNat (r * r) * q) * (ZT.ofNat (r * r) * q))) ≐
            sh d * (((r * r) * zabs q) * ((r * r) * zabs q)) :=
          (IntOrder.zabs_mul _ _).eqTrans (congrMul (zabs_ofNat (sh d))
            ((IntOrder.zabs_mul _ _).eqTrans (congrMul ((IntOrder.zabs_mul _ _).eqTrans (congrMul (zabs_ofNat (r * r)) (.eqRefl _)))
              ((IntOrder.zabs_mul _ _).eqTrans (congrMul (zabs_ofNat (r * r)) (.eqRefl _))))))
        have hR : Δ₁ ⊢[PRAAx] zabs ((ZT.ofNat (r * r) * ZT.ofNat s) * (ZT.ofNat (r * r) * ZT.ofNat s)) ≐
            ((r * r) * s) * ((r * r) * s) :=
          (IntOrder.zabs_mul _ _).eqTrans (congrMul ((IntOrder.zabs_mul _ _).eqTrans (congrMul (zabs_ofNat (r * r)) (zabs_ofNat s)))
            ((IntOrder.zabs_mul _ _).eqTrans (congrMul (zabs_ofNat (r * r)) (zabs_ofNat s))))
        exact hL.eqSymm.eqTrans (hza.eqTrans hR)
      have hq_pos : Δ₁ ⊢[PRAAx] le one (zabs q) := hbne
      have hrr : Δ₁ ⊢[PRAAx] le one (r * r) := Common.one_le_mul _ _ hr hr
      exact .botE _ (no_nat_d_mul_sq_eq_sq hd.wk
        (Common.one_le_mul _ _ hrr hq_pos) (Common.one_le_mul _ _ hrr hs) hsq_nat)
    · -- `b = 0`: scalar coordinate gives `trivialIdempotent`.
      exact scalar_coordinates (real_algebra (sh c)).andE₁ reg.wk idem.wk
        (RationalTwoByTwo.first_line Prf.hyp0)
  exact RationalImageProjector.field (realQuadratic_star c) piv conn

/-- Good reduction of `realQuadraticTraceOrder c d` at every prime `p ≠ d` (including `p = 2`). -/
theorem realQuadratic_goodAt {c d p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] prime d) (hne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    Γ ⊢[PRAAx] (realQuadraticTraceOrder c d).goodAt p :=
  .andI (TraceOrder.quadratic_frame c d _ _ _ _) (not_dvd_prime hp hd hne)

/-- `TraceOrder.Tower` for `realQuadraticTraceOrder c d` up to `d` (good at ALL primes `p < d`). -/
theorem realQuadratic_tower {c d : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] prime d)
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Tower Γ (realQuadraticTraceOrder c d) d := by
  have v := realQuadratic_valid hc disc
  refine ⟨v, realQuadratic_field hd disc, ?_, ?_⟩
  · intro p hp
    exact TraceOrder.unit_standard hp v.andE₁ rfl
  · intro p hp small
    exact realQuadratic_goodAt hp hd (Common.ne_of_lt small)

end RealQuadraticTraceOrder

-- ============================================================================
-- Section 2: `PosSquareWitness`, tensor lifting, and `i · √d` product
-- ============================================================================

section PosSquareWitnessAndProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Existence of an integral element `W` of `(E, e, d)` satisfying `W² = d₀ · e`. -/
def PosSquareWitness (Γ : List (Fm PTm n)) (E e d d₀ : PTm n) : Prop :=
  ∃ W : PTm n,
    (Γ ⊢[PRAAx] integerRect W d one) ∧
    (Γ ⊢[PRAAx] matEq (algMul E d W W) (scaleMat (natCode d₀) e d one) d one)

/-- In `realQuadraticTraceOrder c d` (`d = 4c + 1`), `W = 2ω - 1 = (-1, 2)ᵀ` satisfies `W² = d · 1`. -/
theorem PosSquareWitness.realQuadratic {c d : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    PosSquareWitness Γ (realQuadraticTraceOrder c d).E (realQuadraticTraceOrder c d).a
      (realQuadraticTraceOrder c d).dim d := by
  let W : PTm n := matAdd (matNeg (stdCol two zero) two one)
    (scaleMat (natCode two) (stdCol two one) two one) two one
  have hint0 : Γ ⊢[PRAAx] integerRect (stdCol two zero) two one :=
    RationalNegacyclic.integer_standard low
  have hint1 : Γ ⊢[PRAAx] integerRect (stdCol two one) two one :=
    RationalNegacyclic.integer_standard high
  have hintW : Γ ⊢[PRAAx] integerRect W two one :=
    integer_add (integer_neg hint0) (RationalImageTransport.integer_scale two hint1)
  have hsq : Γ ⊢[PRAAx] matEq (algMul (realBasis c) two W W)
      (scaleMat (natCode d) (stdCol two zero) two one) two one := by
    have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
    have hne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt hz
    have hW0 : Γ ⊢[PRAAx] cell W zero zero ≐ negative scalarOne := by
      have ha := RationalBlockTriangular.matAdd_at
        (matNeg (stdCol two zero) two one) (scaleMat (natCode two) (stdCol two one) two one)
        two one zero zero low hz
      have h1 := RationalBlockTriangular.matNeg_at (stdCol two zero) two one zero zero low hz
      have h2 := RationalMatrixScaling.scaleMat_at (natCode two) (stdCol two one) two one zero zero low hz
      exact ha.eqTrans ((add_congr
        (h1.eqTrans (negative_congr (RationalStarAlgebraTraceForm.stdCol_diag two zero zero low low (.eqRefl _))))
        (h2.eqTrans (multiply_congr (.eqRefl _) (RationalStarAlgebraTraceForm.stdCol_off two one zero low high hne)))).eqTrans
        (by ipra_natcode))
    have hW1 : Γ ⊢[PRAAx] cell W one zero ≐ natCode two := by
      have ha := RationalBlockTriangular.matAdd_at
        (matNeg (stdCol two zero) two one) (scaleMat (natCode two) (stdCol two one) two one)
        two one one zero high hz
      have h1 := RationalBlockTriangular.matNeg_at (stdCol two zero) two one one zero high hz
      have h2 := RationalMatrixScaling.scaleMat_at (natCode two) (stdCol two one) two one one zero high hz
      exact ha.eqTrans ((add_congr
        (h1.eqTrans (negative_congr (RationalStarAlgebraTraceForm.stdCol_off two zero one high low (Order.ne_symm hne))))
        (h2.eqTrans (multiply_congr (.eqRefl _) (RationalStarAlgebraTraceForm.stdCol_diag two one one high high (.eqRefl _))))).eqTrans
        (by ipra_natcode))
    have hW_eq : Γ ⊢[PRAAx] matEq W (square (negative scalarOne) scalarZero (natCode two) scalarZero) two one :=
      RationalTwoByTwo.column_eq (rationalEq_of_eq (hW0.eqTrans (at00 _ _ _ _).eqSymm))
        (rationalEq_of_eq (hW1.eqTrans (at10 _ _ _ _).eqSymm))
    have hrW : Γ ⊢[PRAAx] matEq (regRep (realBasis c) two W)
        (square (negative scalarOne) (multiply (natCode c) (natCode two)) (natCode two) scalarOne) two two := by
      have hr0 := RationalStarAlgebraTraceForm.regRep_stdCol (Γ := Γ) (realBasis c) two zero low
      have hr1 := RationalStarAlgebraTraceForm.regRep_stdCol (Γ := Γ) (realBasis c) two one high
      have heq_reg := matEq_trans (RationalStarAlgebraTraceForm.regRep_add (realBasis c) two _ _)
        (matAdd_congr_matEq
          (matEq_trans (RationalStarAlgebraTraceForm.regRep_neg (realBasis c) two _)
            (matNeg_congr_matEq (matEq_trans hr0 (matEq_of_eq (real_basis_zero c)))))
          (matEq_trans (RationalStarAlgebraTraceForm.regRep_scale (natCode two) (realBasis c) two (stdCol two one))
            (scaleMat_congr_matEq (rationalEq_refl _) (matEq_trans hr1 (matEq_of_eq (real_basis_one c))))))
      let s00 : PTm n := negative scalarOne
      let s01 : PTm n := multiply (natCode c) (natCode two)
      let s10 : PTm n := natCode two
      let s11 : PTm n := scalarOne
      have hn00 : Γ ⊢[PRAAx] add (negative scalarOne) (multiply (natCode two) scalarZero) ≐ s00 := by ipra_natcode
      have hn01 : Γ ⊢[PRAAx] add (negative scalarZero) (multiply (natCode two) (natCode c)) ≐ s01 := by ipra_natcode
      have hn10 : Γ ⊢[PRAAx] add (negative scalarZero) (multiply (natCode two) scalarOne) ≐ s10 := by ipra_natcode
      have hn11 : Γ ⊢[PRAAx] add (negative scalarOne) (multiply (natCode two) scalarOne) ≐ s11 := by ipra_natcode
      refine matEq_trans heq_reg (of_entries ?_ ?_ ?_ ?_)
      · exact ((RationalBlockTriangular.matAdd_at _ _ two two zero zero low low).eqTrans
          (add_congr
            ((RationalBlockTriangular.matNeg_at _ two two zero zero low low).eqTrans
              (negative_congr (identityMat_diag two zero zero low low (.eqRefl _))))
            ((RationalMatrixScaling.scaleMat_at _ _ two two zero zero low low).eqTrans
              (multiply_congr (.eqRefl _) (at00 _ _ _ _))))).eqTrans
          (hn00.eqTrans (at00 s00 s01 s10 s11).eqSymm)
      · exact ((RationalBlockTriangular.matAdd_at _ _ two two zero one low high).eqTrans
          (add_congr
            ((RationalBlockTriangular.matNeg_at _ two two zero one low high).eqTrans
              (negative_congr (identityMat_off two zero one low high hne)))
            ((RationalMatrixScaling.scaleMat_at _ _ two two zero one low high).eqTrans
              (multiply_congr (.eqRefl _) (at01 _ _ _ _))))).eqTrans
          (hn01.eqTrans (at01 s00 s01 s10 s11).eqSymm)
      · exact ((RationalBlockTriangular.matAdd_at _ _ two two one zero high low).eqTrans
          (add_congr
            ((RationalBlockTriangular.matNeg_at _ two two one zero high low).eqTrans
              (negative_congr (identityMat_off two one zero high low (Order.ne_symm hne))))
            ((RationalMatrixScaling.scaleMat_at _ _ two two one zero high low).eqTrans
              (multiply_congr (.eqRefl _) (at10 _ _ _ _))))).eqTrans
          (hn10.eqTrans (at10 s00 s01 s10 s11).eqSymm)
      · exact ((RationalBlockTriangular.matAdd_at _ _ two two one one high high).eqTrans
          (add_congr
            ((RationalBlockTriangular.matNeg_at _ two two one one high high).eqTrans
              (negative_congr (identityMat_diag two one one high high (.eqRefl _))))
            ((RationalMatrixScaling.scaleMat_at _ _ two two one one high high).eqTrans
              (multiply_congr (.eqRefl _) (at11 _ _ _ _))))).eqTrans
          (hn11.eqTrans (at11 s00 s01 s10 s11).eqSymm)
    let A_W : PTm n := square (negative scalarOne) (multiply (natCode c) (natCode two)) (natCode two) scalarOne
    let B_W : PTm n := square (negative scalarOne) scalarZero (natCode two) scalarZero
    have hprod := matEq_trans (matMul_congr_left W two two one hrW) (matMul_congr_right A_W two two one hW_eq)
    refine matEq_trans hprod ?_
    apply RationalTwoByTwo.column_eq
    · have hp0 : Γ ⊢[PRAAx] cell (matMul A_W B_W two two one) zero zero ≐
          add (multiply (negative scalarOne) (negative scalarOne))
            (multiply (multiply (natCode c) (natCode two)) (natCode two)) :=
        (RationalTwoByTwo.product_at A_W B_W low hz).eqTrans
          (RationalTwoByTwo.dot_congr (at00 _ _ _ _) (at01 _ _ _ _) (at00 _ _ _ _) (at10 _ _ _ _))
      have hd0 : Γ ⊢[PRAAx] cell (scaleMat (natCode d) (stdCol two zero) two one) zero zero ≐ natCode d :=
        (RationalMatrixScaling.scaleMat_at _ _ two one zero zero low hz).eqTrans
          ((multiply_congr (.eqRefl _) (RationalStarAlgebraTraceForm.stdCol_diag two zero zero low low (.eqRefl _))).eqTrans
            (by ipra_natcode))
      have hnat0 : Γ ⊢[PRAAx] add (multiply (negative scalarOne) (negative scalarOne))
          (multiply (multiply (natCode c) (natCode two)) (natCode two)) ≐ natCode (two * two * c + one) := by
        ipra_natcode
      exact rationalEq_of_eq (hp0.eqTrans (hnat0.eqTrans
        ((LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds.natCode_congr disc.eqSymm).eqTrans hd0.eqSymm)))
    · have hp1 : Γ ⊢[PRAAx] cell (matMul A_W B_W two two one) one zero ≐
          add (multiply (natCode two) (negative scalarOne)) (multiply scalarOne (natCode two)) :=
        (RationalTwoByTwo.product_at A_W B_W high hz).eqTrans
          (RationalTwoByTwo.dot_congr (at10 _ _ _ _) (at11 _ _ _ _) (at00 _ _ _ _) (at10 _ _ _ _))
      have hd1 : Γ ⊢[PRAAx] cell (scaleMat (natCode d) (stdCol two zero) two one) one zero ≐ scalarZero :=
        (RationalMatrixScaling.scaleMat_at _ _ two one one zero high hz).eqTrans
          ((multiply_congr (.eqRefl _) (RationalStarAlgebraTraceForm.stdCol_off two zero one high low (Order.ne_symm hne))).eqTrans
            (by ipra_natcode))
      have hnat1 : Γ ⊢[PRAAx] add (multiply (natCode two) (negative scalarOne))
          (multiply scalarOne (natCode two)) ≐ scalarZero := by
        ipra_natcode
      exact rationalEq_of_eq (hp1.eqTrans (hnat1.eqTrans hd1.eqSymm))
  exact ⟨W, hintW, hsq⟩

/-- Right tensor stability for `PosSquareWitness`. -/
theorem PosSquareWitness.tensorRight {A B : TraceOrder n} {d₀ : PTm n}
    (w : PosSquareWitness Γ B.E B.a B.dim d₀)
    (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (ua : Γ ⊢[PRAAx] integerRect A.a A.dim one) :
    PosSquareWitness Γ (A.tensor B).E (A.tensor B).a (A.tensor B).dim d₀ := by
  obtain ⟨W, hint, hsq⟩ := w
  have pos := Common.one_le_mul A.dim B.dim ha.andE₁ hb.andE₁
  have algA := ha.andE₂.andE₁.andE₁.andE₁
  have h1 := matEq_trans (tensor_action A.E B.E A.a W pos)
    (matKron_congr_matEq (isRatAlg_leftUnit algA) (matEq_refl _ _ _))
  have h3 : Γ ⊢[PRAAx] matEq
      (matMul (matKron (identityMat A.dim) (regRep B.E B.dim W) A.dim A.dim B.dim B.dim)
        (matKron A.a W A.dim one B.dim one) (A.dim * B.dim) (A.dim * B.dim) one)
      (matKron (matMul (identityMat A.dim) A.a A.dim A.dim one)
        (algMul B.E B.dim W W) A.dim one B.dim one) (A.dim * B.dim) one := by
    have raw := matMul_matKron (Γ := Γ) (identityMat A.dim) (regRep B.E B.dim W) A.a W
      A.dim A.dim one B.dim B.dim one
    with_reducible ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq, subst_matMul]
    exact raw
  have h4 : Γ ⊢[PRAAx] matEq
      (matKron (matMul (identityMat A.dim) A.a A.dim A.dim one)
        (algMul B.E B.dim W W) A.dim one B.dim one)
      (matKron A.a (scaleMat (natCode d₀) B.a B.dim one) A.dim one B.dim one) (A.dim * B.dim) one := by
    have raw := matKron_congr_matEq (Γ := Γ) (matMul_id_left A.a A.dim one) hsq
    with_reducible ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact raw
  have h5 : Γ ⊢[PRAAx] matEq
      (matKron A.a (scaleMat (natCode d₀) B.a B.dim one) A.dim one B.dim one)
      (scaleMat (natCode d₀) (matKron A.a B.a A.dim one B.dim one) (A.dim * B.dim) one) (A.dim * B.dim) one := by
    have raw := matKron_scale_right (Γ := Γ) (natCode d₀) A.a B.a A.dim one B.dim one
    with_reducible ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq, RationalMatrixScaling.subst_scaleMat]
    exact raw
  exact ⟨simpleTensor A.a W A.dim B.dim, RationalMetricGraph.integer_tensor pos ua hint,
    ipra_chain matEq_trans [
      matMul_congr_left _ _ _ _ h1,
      matMul_congr_right _ _ _ _ (simple_vector A.a W pos),
      h3, h4, h5,
      scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (simple_vector A.a B.a pos))]⟩

/-- Combine `I² = -1` and `W² = +d₀` in any commutative integral rational algebra
to obtain `(I · W)² = -d₀`. -/
theorem NegSquareWitness.of_negOne_and_posSquare {E e dim d₀ : PTm n}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e dim)
    (intE : Γ ⊢[PRAAx] integerBasis E dim)
    (hI : NegSquareWitness Γ E e dim one)
    (hW : PosSquareWitness Γ E e dim d₀) :
    NegSquareWitness Γ E e dim d₀ := by
  obtain ⟨I, hiI, hsqI⟩ := hI
  obtain ⟨W, hiW, hsqW⟩ := hW
  have alg := comm.andE₁
  have hsqI' : Γ ⊢[PRAAx] matEq (algMul E dim I I) (matNeg e dim one) dim one := by
    have h1 : Γ ⊢[PRAAx] matEq (matAdd (algMul E dim I I) e dim one) (zeroMat dim one) dim one :=
      matEq_trans (matAdd_congr_matEq (matEq_refl _ dim one) (matEq_symm (scaleMat_one e dim one))) hsqI
    exact ipra_chain matEq_trans [
      matEq_symm (RationalBlockTriangular.matAdd_zero_right (algMul E dim I I) dim one),
      matAdd_congr_matEq (matEq_refl _ dim one) (matEq_symm (matAdd_neg_cancel e dim one)),
      matEq_symm (RationalBlockTriangular.matAdd_assoc (algMul E dim I I) e (matNeg e dim one) dim one),
      matAdd_congr_matEq h1 (matEq_refl _ dim one),
      matAdd_zero_left (matNeg e dim one) dim one]
  let J := algMul E dim I W
  have hintJ : Γ ⊢[PRAAx] integerRect J dim one :=
    integer_mul (integer_regular intE hiI) hiW
  have hJsq : Γ ⊢[PRAAx] matEq (algMul E dim J J) (matNeg (scaleMat (natCode d₀) e dim one) dim one) dim one := by
    have hrearr : Γ ⊢[PRAAx] matEq (algMul E dim (algMul E dim I W) (algMul E dim I W))
        (algMul E dim (algMul E dim I I) (algMul E dim W W)) dim one :=
      ipra_chain matEq_trans [
        algMul_assoc alg I W (algMul E dim I W),
        matMul_congr_right _ dim dim one (algMul_left_comm comm W I W),
        matEq_symm (algMul_assoc alg I I (algMul E dim W W))]
    have hsub : Γ ⊢[PRAAx] matEq (algMul E dim (algMul E dim I I) (algMul E dim W W))
        (algMul E dim (matNeg e dim one) (scaleMat (natCode d₀) e dim one)) dim one :=
      matEq_trans (matMul_congr_left _ dim dim one (regRep_congr_matEq (E := E) hsqI'))
        (matMul_congr_right _ dim dim one hsqW)
    have hunit : Γ ⊢[PRAAx] matEq (algMul E dim (matNeg e dim one) (scaleMat (natCode d₀) e dim one))
        (matNeg (scaleMat (natCode d₀) e dim one) dim one) dim one :=
      matEq_trans (matMul_congr_left _ dim dim one (RationalStarAlgebraTraceForm.regRep_neg E dim e))
        (matEq_trans (RationalMatrixDistributivity.matMul_neg_left _ _ dim dim one)
          (matNeg_congr_matEq (matEq_trans (matMul_congr_left _ dim dim one (isRatAlg_leftUnit alg))
            (matMul_id_left _ dim one))))
    exact matEq_trans hrearr (matEq_trans hsub hunit)
  exact ⟨J, hintJ,
    matEq_trans (matAdd_congr_matEq hJsq (matEq_refl _ dim one))
      (matEq_trans (RationalBlockTriangular.matAdd_comm _ _ dim one)
        (matAdd_neg_cancel _ dim one))⟩

end PosSquareWitnessAndProduct

-- ============================================================================
-- Section 3: Real-quadratic cyclotomic tower for `d = 4 c_d + 1`
-- ============================================================================

section RealQuadraticConductorTower

/-- Same structure as `QuadTowerBelow` in `ConductorFrobeniusEulerBridge`, parameterized
over a real quadratic base `ℤ[(1 + √d)/2]` (`d = 4 c_d + 1`). -/
private structure RealQuadTowerBelow (Γ : List (Fm PTm 1)) (A : TraceOrder 1)
    (M t c_d d : PTm 1) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  field : Γ ⊢[PRAAx] A.field
  unit_rect : Γ ⊢[PRAAx] integerRect A.a A.dim one
  entries : Γ ⊢[PRAAx] boundedEntries A.E A.dim A.dim c_d
  dim_two : Γ ⊢[PRAAx] le two A.dim
  dim_eq : Γ ⊢[PRAAx] A.dim ≐ two * phi M
  pos_M : Γ ⊢[PRAAx] le one M
  pos_c : Γ ⊢[PRAAx] le one c_d
  away : Away Γ M t
  unitBound : ∀ {p : PTm 1}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] A.unitBound p)
  good : ∀ {p : PTm 1}, (Γ ⊢[PRAAx] prime p) → (Γ ⊢[PRAAx] lt p t) →
    (Γ ⊢[PRAAx] lt p d) → (Γ ⊢[PRAAx] A.goodAt p)

private theorem RealQuadTowerBelow.toTower {Γ : List (Fm PTm 1)} {A : TraceOrder 1}
    {M t s c_d d : PTm 1} (h : RealQuadTowerBelow Γ A M t c_d d)
    (hst : Γ ⊢[PRAAx] le s t) (hsd : Γ ⊢[PRAAx] le s d) :
    Tower Γ A s :=
  ⟨h.valid, h.field, h.unitBound, fun hp hps => h.good hp (lt_of_lt_of_le hps hst) (lt_of_lt_of_le hps hsd)⟩

private theorem chain_exists_realQuadFrobTower {D : PRAModel} {x : D.V} {M limit c_d d : PTm 1}
    (c : Chain D x M limit)
    (hd : prime d ∈ theory D x)
    (disc : (d ≐ two * two * c_d + one) ∈ theory D x)
    (hMd : lt M d ∈ theory D x) :
    ∃ (A : TraceOrder 1),
      Supported (theory D x) (fun Γ => RealQuadTowerBelow Γ A M limit c_d d) ∧
      Supported (theory D x) (fun Γ => PosSquareWitness Γ A.E A.a A.dim d) ∧
      (∀ (C : TraceOrder 1) (c_C : PTm 1) {m T : PTm 1},
        LiftPrimePow D x A C →
        orderData C.E C.a C.dim c_C ∈ theory D x →
        prime m ∈ theory D x → lt M m ∈ theory D x →
        PrimeKernel D x (OrderProgram.mk C.E C.a C.dim c_C).enlarged.E C.dim m T →
        (kernelDegree (OrderProgram.mk C.E C.a C.dim c_C).enlarged.E
          (identityMat C.dim) C.dim T m ≐ m) ∈ theory D x →
        (rem m M ≐ rem one M) ∈ theory D x) := by
  induction c with
  | start t =>
    let Q := realQuadraticTraceOrder c_d d
    have hqt : Supported (theory D x) (fun Γ => RealQuadTowerBelow Γ Q one t c_d d) :=
      ((Supported.fact hd).and (Supported.fact disc)).map fun ⟨hd', disc'⟩ =>
        have hc : _ ⊢[PRAAx] le one c_d := by
          ipra_rcases zero_or_succ c_d as h0 | hs with [hd', disc']
          · have h1 : _ ⊢[PRAAx] d ≐ one :=
              disc'.eqTrans ((congrAdd (congrMul (.eqRefl (two * two)) h0) (.eqRefl one)).eqTrans (by ipra_ring))
            exact .botE _ (lt_irrefl one Fm.bot (lt_congr (.eqRefl one) h1 hd'.andE₁))
          · exact le_congr (.eqRefl one) hs.eqSymm (Common.one_le_succ _)
        have tw : Tower _ Q d := realQuadratic_tower hc hd' disc'
        have hphi1 : _ ⊢[PRAAx] Q.dim ≐ two * phi one :=
          (Common.mul_one_right two).eqSymm.eqTrans
            (congrMul (.eqRefl two) AnalyticNumberTheory.EulerProduct.phi_one.eqSymm)
        ⟨tw.valid, tw.field, standard_unit (A := Q) tw.valid.andE₁ rfl,
          realQuadratic_entries hc, le_refl two, hphi1, le_refl one, hc,
          Away.start t, tw.unit, fun hp _ hpd => tw.good hp hpd⟩
    have hpos : Supported (theory D x) (fun Γ => PosSquareWitness Γ Q.E Q.a Q.dim d) :=
      (Supported.fact disc).map fun disc' => PosSquareWitness.realQuadratic disc'
    refine ⟨Q, hqt, hpos, ?_⟩
    intro _ _ m _ _ _ _ _ _ _
    exact of_derivation .nil ((AnalyticNumberTheory.Euler.rem_one m).eqTrans
      (AnalyticNumberTheory.Euler.rem_one one).eqSymm)
  | @adjoin N t p base e hp small odd ih =>
    have hN_pos : le one N ∈ theory D x := base.positive
    have hpe1_pos : le one (pw p (succ e)) ∈ theory D x := by
      ipra_derive [hp]
      exact pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)
    have hNd : lt N d ∈ theory D x := by
      ipra_derive [hpe1_pos, hMd]
      exact lt_of_le_of_lt (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hpe1_pos)) hMd
    have hpd : lt p d ∈ theory D x := by
      ipra_derive [hp, hN_pos, hMd]
      have h1 : [prime p, le one N, lt (pw p (succ e) * N) d] ⊢[PRAAx] le p (pw p (succ e)) :=
        le_congr (one_mul p) (pw_succ p e).eqSymm
          (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e))
      have h2 : [prime p, le one N, lt (pw p (succ e) * N) d] ⊢[PRAAx]
          le (pw p (succ e)) (pw p (succ e) * N) :=
        le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hN_pos)
      exact lt_of_le_of_lt (le_trans h1 h2) hMd
    obtain ⟨A, hqtA, hposA, frob⟩ := ih hNd
    let B := TraceOrder.cyclotomic p (pred p) (pw p e)
    have hqt' : Supported (theory D x) (fun Γ => RealQuadTowerBelow Γ (B.tensor A) (pw p (succ e) * N) p c_d d) :=
      (hqtA.and ((Supported.fact hp).and ((Supported.fact small).and ((Supported.fact odd).and (Supported.fact hpd))))).map
        fun ⟨qA, hp', small', odd', hpd'⟩ =>
          have hst : _ ⊢[PRAAx] le (succ p) t := small'
          have hsd : _ ⊢[PRAAx] le (succ p) d := hpd'
          have twA : Tower _ A (succ p) := qA.toTower hst hsd
          have twBA : Tower _ (B.tensor A) p := twA.adjoin_odd e hp' (le_refl (succ p)) odd'
          have size := prime_eq_succ_pred hp'
          have pos_pe := pw_one_le (le_trans Common.one_le_two hp'.andE₁) e
          have vB := TraceOrder.cyclotomic_valid pos_pe hp'.andE₁ (size.eqTrans (succ_eq_add_one _))
          have uB := standard_unit (A := B) vB.andE₁ rfl
          have eB := RationalCyclotomic.basis_entries (pred p) pos_pe
          have eq_pe : _ ⊢[PRAAx] pw p (succ e) ≐ pw p e * succ (pred p) :=
            (pw_succ p e).eqTrans (congrMul (.eqRefl _) size)
          have pos_pe1 : _ ⊢[PRAAx] le one (pw p (succ e)) :=
            pw_one_le (le_trans Common.one_le_two hp'.andE₁) (succ e)
          have hdimB : _ ⊢[PRAAx] B.dim ≐ phi (pw p (succ e)) :=
            (odd_degree (e := e) hp' size (.eqRefl (pw p e))).eqTrans
              (congrAp2 (sumF totBody) eq_pe.eqSymm eq_pe.eqSymm)
          have cop_peN : _ ⊢[PRAAx] gcd (pw p (succ e)) N ≐ one :=
            qA.away.coprime (succ e) hp' small'
          have hdimBA : _ ⊢[PRAAx] (B.tensor A).dim ≐ two * phi (pw p (succ e) * N) :=
            ((congrMul hdimB qA.dim_eq).eqTrans
              ((mul_comm _ _).eqTrans ((mul_assoc _ _ _).eqTrans
                (congrMul (.eqRefl two) (mul_comm (phi N) (phi (pw p (succ e)))))))).eqTrans
              (congrMul (.eqRefl two) (product_degree pos_pe1 qA.pos_M cop_peN (.eqRefl _) (.eqRefl _)))
          have hdim2 : _ ⊢[PRAAx] le two (B.tensor A).dim :=
            le_trans qA.dim_two (le_congr (one_mul A.dim) (.eqRefl _) (mul_le_mul_right A.dim vB.andE₁))
          have hunitBA : _ ⊢[PRAAx] integerRect (B.tensor A).a (B.tensor A).dim one :=
            tensor_unit vB qA.valid uB qA.unit_rect
          have hentBA : _ ⊢[PRAAx] boundedEntries (B.tensor A).E (B.tensor A).dim (B.tensor A).dim c_d :=
            tensor_height_one eB qA.entries
          ⟨twBA.valid, twBA.field, hunitBA, hentBA, hdim2, hdimBA,
            Common.one_le_mul _ _ pos_pe1 qA.pos_M, qA.pos_c,
            qA.away.extend (succ e) hp' small', twBA.unit,
            fun hq hqp _ => twBA.good hq hqp⟩
    have hvalidA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid) := hqtA.map fun q => q.valid
    have hunitA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one) :=
      hqtA.map fun q => q.unit_rect
    have hvalidB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid) :=
      (Supported.fact hp).map fun pr =>
        have size := prime_eq_succ_pred pr
        have pos := pw_one_le (le_trans Common.one_le_two pr.andE₁) e
        TraceOrder.cyclotomic_valid pos pr.andE₁ (size.eqTrans (succ_eq_add_one _))
    have hunitB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one) :=
      hvalidB.map fun vb => standard_unit (A := B) vb.andE₁ rfl
    have hwB : Supported (theory D x) (fun Γ => PrimePowWitness Γ B.E B.dim p e) :=
      ((Supported.fact hp).and (Supported.fact odd)).map fun ⟨pr, gt⟩ =>
        PrimePowWitness.cyclotomic e pr gt
    have hposBA : Supported (theory D x) (fun Γ => PosSquareWitness Γ (B.tensor A).E (B.tensor A).a (B.tensor A).dim d) :=
      (hposA.and (hvalidB.and (hvalidA.and hunitB))).map fun ⟨w, vb, va, ub⟩ =>
        w.tensorRight vb va ub
    refine ⟨B.tensor A, hqt', hposBA, ?_⟩
    intro C c_C m T hlift ordC hm hlt pk hdeg
    have hpm : lt p m ∈ theory D x := by
      ipra_derive [hp, hN_pos, hlt]
      have h1 : [prime p, le one N, lt (pw p (succ e) * N) m] ⊢[PRAAx] le p (pw p (succ e)) :=
        le_congr (one_mul p) (pw_succ p e).eqSymm
          (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e))
      have h2 : [prime p, le one N, lt (pw p (succ e) * N) m] ⊢[PRAAx]
          le (pw p (succ e)) (pw p (succ e) * N) :=
        le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hN_pos)
      exact lt_of_le_of_lt (le_trans h1 h2) hlt
    have hNm : lt N m ∈ theory D x := by
      ipra_derive [hpe1_pos, hlt]
      exact lt_of_le_of_lt (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hpe1_pos)) hlt
    have hpe1_2 : le two (pw p (succ e)) ∈ theory D x := by
      ipra_derive [hp]
      exact le_trans hp.andE₁ (le_congr (one_mul p) (pw_succ p e).eqSymm
        (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)))
    have hrm_p := rem_eq_one_of_primePowWitness (OrderProgram.mk C.E C.a C.dim c_C) ordC hm pk hdeg hp hpm
      (hlift p e (LiftPrimePow.tensorLeft B A hvalidB hvalidA hunitA p e hwB))
    have hrm_p' : (rem m (pw p (succ e)) ≐ rem one (pw p (succ e))) ∈ theory D x := by
      ipra_derive [hpe1_2, hrm_p]
      exact hrm_p.eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hpe1_2)) hpe1_2).andE₂.eqSymm
    have hrm_N := frob C c_C (LiftPrimePow.trans (LiftPrimePow.tensorRight B A hvalidB hvalidA hunitB) hlift)
      ordC hm hNm pk hdeg
    have hcop : (gcd (pw p (succ e)) N ≐ one) ∈ theory D x := by
      obtain ⟨Δ, u, qA, pr, sm⟩ := (hqtA.and ((Supported.fact hp).and (Supported.fact small))).obtain_context
      exact of_derivation u (qA.away.coprime (succ e) pr sm)
    ipra_derive [hcop, hrm_p', hrm_N]
    exact rem_mul_coprime_congr_one hcop hrm_p' hrm_N

/-- Every factored `Conductor D x q` together with a prime discriminant
`d = 4 c_d + 1`, `par d = 1`, `q < d` produces a real-quadratic-extended cyclotomic
`TraceOrder` `A_S` of degree `2 * phi q` and entry bound `c_d` whose degree-1
prime kernels unconditionally split both `m ≡ 1 (mod q)` and `(d/m) = 1` for
every prime `m ≥ 2 + d`. -/
theorem conductor_realQuadratic_exists_frobSplitOrder {D : PRAModel} {x : D.V} {q c_d d : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (disc : (d ≐ two * two * c_d + one) ∈ theory D x)
    (hqd : lt q d ∈ theory D x) :
    ∃ (A_S : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      le A_S.dim (two * phi q) ∈ theory D x ∧
      (∀ m T, prime m ∈ theory D x → le (two + d) m ∈ theory D x →
        PrimeKernel D x (traceToOrderProgram A_S c_d).enlarged.E A_S.dim m T →
        (kernelDegree (traceToOrderProgram A_S c_d).enlarged.E
          (identityMat A_S.dim) A_S.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x ∧ (rb d m ≐ one) ∈ theory D x) := by
  have h2q : le two q ∈ theory D x := c.two_le
  have h2d : lt two d ∈ theory D x := by
    ipra_derive [h2q, hqd]; exact lt_of_le_of_lt h2q hqd
  obtain ⟨a, N, t, chain, lo, eq⟩ := c
  have hNd : lt N d ∈ theory D x := by
    ipra_derive [eq, hqd]
    have h2pos : [pw two (succ (succ a)) * N ≐ q, lt q d] ⊢[PRAAx] le one (pw two (succ (succ a))) :=
      pw_one_le Common.one_le_two (succ (succ a))
    exact lt_of_le_of_lt (le_congr (one_mul N) eq (mul_le_mul_right N h2pos)) hqd
  obtain ⟨A, hqtA, hposA, frob⟩ := chain_exists_realQuadFrobTower chain hd disc hNd
  let B := TraceOrder.binary a
  let AS := B.tensor A
  have hidx : Supported (theory D x) (fun Γ => IndexData Γ AS c_d) :=
    (hqtA.and ((Supported.fact lo).and ((Supported.fact h2d).and (Supported.fact eq)))).map
      fun ⟨qA, lo', h2d', _⟩ =>
        have twA : Tower _ A (succ two) := qA.toTower lo' h2d'
        have hf : _ ⊢[PRAAx] AS.field := twA.binary_field a PhiLower.prime_two (le_refl (succ two))
        have vB : _ ⊢[PRAAx] B.valid := (TraceOrder.binary_marked a).andE₁
        have hv : _ ⊢[PRAAx] AS.valid := TraceOrder.tensor_valid vB qA.valid
        have uB : _ ⊢[PRAAx] integerRect B.a B.dim one := standard_unit (A := B) vB.andE₁ rfl
        have hu : _ ⊢[PRAAx] integerRect AS.a AS.dim one := tensor_unit vB qA.valid uB qA.unit_rect
        have he : _ ⊢[PRAAx] boundedEntries AS.E AS.dim AS.dim c_d :=
          tensor_height_one (RationalNegacyclic.basis_entries (pw two (succ a))) qA.entries
        have hd2 : _ ⊢[PRAAx] le two AS.dim :=
          le_trans qA.dim_two (le_congr (one_mul A.dim) (.eqRefl _) (mul_le_mul_right A.dim vB.andE₁))
        ⟨hv, hf, hu, he, hd2, qA.pos_c⟩
  have hdeg : (AS.dim ≐ two * phi q) ∈ theory D x := by
    obtain ⟨Δ, u, qA, lo', eq'⟩ := (hqtA.and ((Supported.fact lo).and (Supported.fact eq))).obtain_context
    have eq_2a : Δ ⊢[PRAAx] pw two (succ (succ a)) ≐ pw two (succ a) * two := pw_succ two (succ a)
    have hdimB : Δ ⊢[PRAAx] B.dim ≐ phi (pw two (succ (succ a))) :=
      (binary_degree a PhiLower.prime_two).eqTrans (congrAp2 (sumF totBody) eq_2a.eqSymm eq_2a.eqSymm)
    have hpos_2a : Δ ⊢[PRAAx] le one (pw two (succ (succ a))) := pw_one_le Common.one_le_two (succ (succ a))
    have hcop : Δ ⊢[PRAAx] gcd (pw two (succ (succ a))) N ≐ one :=
      qA.away.coprime (succ (succ a)) PhiLower.prime_two lo'
    have hstep : Δ ⊢[PRAAx] AS.dim ≐ two * phi (pw two (succ (succ a)) * N) :=
      ((congrMul hdimB qA.dim_eq).eqTrans
        ((mul_comm _ _).eqTrans ((mul_assoc _ _ _).eqTrans
          (congrMul (.eqRefl two) (mul_comm (phi N) (phi (pw two (succ (succ a)))))))))
        |>.eqTrans (congrMul (.eqRefl two) (product_degree hpos_2a qA.pos_M hcop (.eqRefl _) (.eqRefl _)))
    exact of_derivation u (hstep.eqTrans (congrMul (.eqRefl two) (congrAp2 (sumF totBody) eq' eq')))
  have hle : le AS.dim (two * phi q) ∈ theory D x := by
    ipra_derive [hdeg]; exact le_congr (.eqRefl _) hdeg (le_refl _)
  have hvalidA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid) := hqtA.map fun q => q.valid
  have hunitA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one) :=
    hqtA.map fun q => q.unit_rect
  have hvalidB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid) :=
    Supported.pure fun _ => (TraceOrder.binary_marked a).andE₁
  have hunitB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one) :=
    hvalidB.map fun vb => standard_unit (A := B) vb.andE₁ rfl
  have hw2 : Supported (theory D x) (fun Γ => PrimePowWitness Γ AS.E AS.dim two (succ a)) :=
    LiftPrimePow.tensorLeft B A hvalidB hvalidA hunitA two (succ a)
      (Supported.pure fun _ => PrimePowWitness.binary a)
  have hwI : Supported (theory D x) (fun Γ => NegSquareWitness Γ AS.E AS.a AS.dim one) :=
    (hvalidB.and (hvalidA.and hunitA)).map fun ⟨vb, va, ua⟩ =>
      (NegSquareWitness.binary a).tensorLeft vb va ua
  have hwW : Supported (theory D x) (fun Γ => PosSquareWitness Γ AS.E AS.a AS.dim d) :=
    (hposA.and (hvalidB.and (hvalidA.and hunitB))).map fun ⟨w, vb, va, ub⟩ =>
      w.tensorRight vb va ub
  have hwJ : Supported (theory D x) (fun Γ => NegSquareWitness Γ AS.E AS.a AS.dim d) :=
    (hidx.and (hwI.and hwW)).map fun ⟨idx, wI, wW⟩ =>
      NegSquareWitness.of_negOne_and_posSquare idx.valid.andE₂.andE₁.andE₁ idx.valid.andE₂.andE₂.andE₁ wI wW
  refine ⟨AS, hidx, hdeg, hle, ?_⟩
  intro m T hm hge pk hker
  have ⟨hrm4, hrb⟩ := frob_quadratic_of_binary_and_disc AS c_d hidx hw2 hwI hwJ hd hodd hm hge pk hker
  have hqm : lt q m ∈ theory D x := by
    ipra_derive [hqd, hge]
    exact lt_of_lt_of_le hqd (le_trans (le_add_left d two) hge)
  have h2m : lt two m ∈ theory D x := by
    ipra_derive [h2q, hqm]; exact lt_of_le_of_lt h2q hqm
  have ordS := traceToOrderProgram_mem_orderData hidx
  have hrm_2a : (rem m (pw two (succ (succ a))) ≐ one) ∈ theory D x :=
    rem_eq_one_of_primePowWitness (traceToOrderProgram AS c_d) ordS hm pk hker
      (of_derivation .nil PhiLower.prime_two) h2m hw2
  have hNm : lt N m ∈ theory D x := by
    ipra_derive [eq, hqm]
    have h2pos : [pw two (succ (succ a)) * N ≐ q, lt q m] ⊢[PRAAx] le one (pw two (succ (succ a))) :=
      pw_one_le Common.one_le_two (succ (succ a))
    exact lt_of_le_of_lt (le_congr (one_mul N) eq (mul_le_mul_right N h2pos)) hqm
  have hrm_N := frob AS c_d (LiftPrimePow.tensorRight B A hvalidB hvalidA hunitB) ordS hm hNm pk hker
  have hcop : (gcd (pw two (succ (succ a))) N ≐ one) ∈ theory D x := by
    obtain ⟨Δ, u, qA, lo'⟩ := (hqtA.and (Supported.fact lo)).obtain_context
    exact of_derivation u (qA.away.coprime (succ (succ a)) PhiLower.prime_two lo')
  have hrm_2a' : (rem m (pw two (succ (succ a))) ≐ rem one (pw two (succ (succ a)))) ∈ theory D x := by
    ipra_derive [hrm_2a]
    have h4 : [rem m (pw two (succ (succ a))) ≐ one] ⊢[PRAAx] le two (pw two (succ (succ a))) :=
      le_trans (le_refl two) (le_congr (one_mul two) (pw_succ two (succ a)).eqSymm
        (mul_le_mul_right two (pw_one_le Common.one_le_two (succ a))))
    exact hrm_2a.eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two h4)) h4).andE₂.eqSymm
  have hrm_q : (rem m q ≐ rem one q) ∈ theory D x := by
    ipra_derive [eq, hcop, hrm_2a', hrm_N]
    exact (congrAp2 remF (.eqRefl m) eq.eqSymm).eqTrans
      ((rem_mul_coprime_congr_one hcop hrm_2a' hrm_N).eqTrans (congrAp2 remF (.eqRefl one) eq))
  exact ⟨hrm_q, hrb⟩

/-- Unconditional `natEulerTable` Euler lower bound for split primes
(`m ≡ 1 (mod q)` and `(d/m) = 1`) for `d = 4 c_d + 1`, `prime d`, `q < d`. -/
theorem conductor_realQuadratic_natEuler_split_lower {D : PRAModel} {x : D.V} {q c_d d L N mult : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (disc : (d ≐ two * two * c_d + one) ∈ theory D x)
    (hqd : lt q d ∈ theory D x)
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le (two * phi q) mult ∈ theory D x) :
    ∃ (A_S : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      let p_S := traceToOrderProgram A_S c_d
      le (L * pw (denominator natEulerTable N (pairT d q)) mult)
         (lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D d *
            pw (weight natEulerTable quadSplitPrimeSelector N (pairT d q)) mult) ∈ theory D x := by
  obtain ⟨A_S, hidx, hdeg, hle, frob⟩ := conductor_realQuadratic_exists_frobSplitOrder c hd hodd disc hqd
  have hmult' : le A_S.dim mult ∈ theory D x := by
    ipra_derive [hle, hmult]; exact le_trans hle hmult
  have hdB : le d (succ d) ∈ theory D x := by ipra_derive []; exact le_succ_self d
  refine ⟨A_S, hidx, hdeg, ?_⟩
  exact traceIndexData_kernel_natEuler_lower A_S c_d quadSplitPrimeSelector hidx hL hN hmult'
    fun j m T hmod hp hge pk hker => by
      have hm_prime : prime m ∈ theory D x := by
        ipra_derive [hmod, hp]; ipra_rw [hmod]; exact hp
      have hm_ge : le (two + d) m ∈ theory D x := by
        ipra_derive [hmod, hge]
        exact le_congr (.eqRefl _) hmod.eqSymm hge
      have ⟨hrem_m, hrb_m⟩ := frob m T hm_prime hm_ge pk hker
      have hrem_j : (rem (succ (succ j)) q ≐ rem one q) ∈ theory D x := by
        ipra_derive [hmod, hrem_m]
        exact (congrAp2 remF hmod.eqSymm (.eqRefl q)).eqTrans hrem_m
      have hrb_j : (rb d (succ (succ j)) ≐ one) ∈ theory D x := by
        ipra_derive [hmod, hrb_m]; ipra_rw [← hmod]; exact hrb_m
      exact selected_quadSplitPrimeSelector_of_frob hp hd hdB hge hrem_j hrb_j

/-- Geometric-shell quadratic-twist prime-layer lower bound for `d = 4 c_d + 1`,
`prime d`, `q < d` driven solely by `Conductor D x q`. -/
theorem quadTwist_geomShell_of_conductor_and_modOneDisc {D : PRAModel} {x : D.V}
    {X Y E₀ S q c_d d : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (disc : (d ≐ two * two * c_d + one) ∈ theory D x)
    (hqd : lt q d ∈ theory D x)
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) :
    ∃ (A_H A_S : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_H one) ∧
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_H.dim ≐ phi q) ∈ theory D x ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      (let p_H := traceToOrderProgram A_H one
       let p_S := traceToOrderProgram A_S c_d
       let A₀ := lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D d
       let A₁ := lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D q * pw two (phi q)
       let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
       le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x →
       le (pw two (geomShellGainSum X Y E₀ R S))
          (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x) := by
  have hq : le one q ∈ theory D x := by
    have h2q := c.two_le; ipra_derive [h2q]; exact le_trans Common.one_le_two h2q
  have hdB : le d (succ d) ∈ theory D x := by ipra_derive []; exact le_succ_self d
  obtain ⟨A_H, hidx_H, hdeg_H, hle_H, _, frob_H⟩ := conductor_exists_frobSplitOrder c
  obtain ⟨A_S, hidx_S, hdeg_S, hle_S, frob_S⟩ :=
    conductor_realQuadratic_exists_frobSplitOrder c hd hodd disc hqd
  refine ⟨A_H, A_S, hidx_H, hidx_S, hdeg_H, hdeg_S, fun hSY => ?_⟩
  exact quadTwist_geomShell_of_traceFrob A_H A_S one c_d
    hx hxy hq hd hodd hcop hdB hE₀ hidx_H hidx_S hle_H hle_S hSY
    (fun m T hm hge pk hker =>
      (frob_H m T hm (by
        ipra_derive [hge]
        exact le_trans (le_congr (by ipra_ring : _ ⊢[PRAAx] one + q ≐ succ q) (.eqRefl _)
          (add_le_add_right q Common.one_le_two)) hge) pk hker).1)
    (fun m T hm hge pk hker => frob_S m T hm hge pk hker)

end RealQuadraticConductorTower

-- ============================================================================
-- Section 4: All-odd-prime conductor Frobenius-Euler bridge (no mod-4 hypothesis)
-- ============================================================================

section AllOddPrimeConductorBridge

/-- Every odd number `d` satisfies either `d = 4 * k + 1` or `d + 1 = 4 * (k + 1)`
with `k = quo d 4`. -/
theorem odd_mod_four_cases {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}
    (hodd : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] (d ≐ two * two * quo d (two * two) + one) ⋎
               (d + one ≐ two * two * succ (quo d (two * two))) := by
  have h4pos : Γ ⊢[PRAAx] two * two ≐ succ (pred (two * two)) :=
    Common.pos_of_one_le (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have hdm : Γ ⊢[PRAAx] d ≐ (two * two) * quo d (two * two) + rem d (two * two) :=
    (div_mod_at (x := d) h4pos).andE₁
  have hhd : Γ ⊢[PRAAx] d ≐ two * half d + one :=
    (half_par d).eqTrans (congrAdd (.eqRefl _) hodd)
  have hlt4 : Γ ⊢[PRAAx] lt (rem d (two * two)) (two * two) :=
    (div_mod_at (x := d) h4pos).andE₂
  have hlt_cases : Γ ⊢[PRAAx] (rem d (two * two) ≐ zero) ⋎
      ((rem d (two * two) ≐ one) ⋎ ((rem d (two * two) ≐ two) ⋎ (rem d (two * two) ≐ succ two))) := by
    have h4eq : Γ ⊢[PRAAx] two * two ≐ succ (succ (succ (succ zero))) := by ipra_ring
    have hlt' := lt_congr (.eqRefl _) h4eq hlt4
    ipra_rcases zero_or_succ (rem d (two * two)) as z0 | s0 with [hlt']
    · exact .orI₁ z0
    · have h1' := Common.le_of_lt_succ (lt_congr s0 (.eqRefl _) hlt')
      ipra_rcases zero_or_succ (pred (rem d (two * two))) as z1 | s1 with [s0, h1']
      · exact .orI₂ (.orI₁ (s0.eqTrans (congrSucc z1)))
      · have h2' := Common.le_of_lt_succ (lt_congr s1 (.eqRefl _) h1')
        ipra_rcases zero_or_succ (pred (pred (rem d (two * two)))) as z2 | s2 with [s0, s1, h2']
        · exact .orI₂ (.orI₂ (.orI₁ (s0.eqTrans (congrSucc (s1.eqTrans (congrSucc z2))))))
        · have h3 := Common.le_of_lt_succ (lt_congr s2 (.eqRefl _) h2')
          have z3 := Order.eq_zero_of_lt_one h3
          exact .orI₂ (.orI₂ (.orI₂ (s0.eqTrans (congrSucc (s1.eqTrans (congrSucc (s2.eqTrans (congrSucc z3))))))))
  have no_even {Δ : List (Fm PTm n)}
      (hdm' : Δ ⊢[PRAAx] d ≐ (two * two) * quo d (two * two) + rem d (two * two))
      (hhd' : Δ ⊢[PRAAx] d ≐ two * half d + one)
      (r : PTm n) (hr : Δ ⊢[PRAAx] rem d (two * two) ≐ two * r) : Δ ⊢[PRAAx] Fm.bot := by
    have hmul_eq : Δ ⊢[PRAAx] two * (two * quo d (two * two) + r) ≐ two * two * quo d (two * two) + two * r := by
      ipra_ring
    have heq : Δ ⊢[PRAAx] two * (two * quo d (two * two) + r) ≐ two * half d + one :=
      (hmul_eq.eqTrans (congrAdd (.eqRefl _) hr.eqSymm)).eqTrans (hdm'.eqSymm.eqTrans hhd')
    have hrem := congrAp2 remF heq (.eqRefl two)
    have hL_eq : Δ ⊢[PRAAx] two * (two * quo d (two * two) + r) ≐ zero + two * (two * quo d (two * two) + r) := by
      ipra_ring
    have hL : Δ ⊢[PRAAx] rem (two * (two * quo d (two * two) + r)) two ≐ zero :=
      (rem_of_eq hL_eq).eqTrans
        ((Division.rem_add_mul zero two _).eqTrans (rem_zero two))
    have hR_eq : Δ ⊢[PRAAx] two * half d + one ≐ one + two * half d := by ipra_ring
    have hR : Δ ⊢[PRAAx] rem (two * half d + one) two ≐ one :=
      (rem_of_eq hR_eq).eqTrans
        ((Division.rem_add_mul one two _).eqTrans ((Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂))
    exact succ_ne_zero (a := zero) (hR.eqSymm.eqTrans (hrem.eqSymm.eqTrans hL))
  have hstep : Γ ⊢[PRAAx] two * two * quo d (two * two) + succ two + one ≐
      two * two * succ (quo d (two * two)) := by ipra_ring
  ipra_rcases hlt_cases as h0 | h1 | h2 | h3 with [hdm, hhd, hstep]
  · exact .botE _ (no_even hdm hhd zero (h0.eqTrans (mul_zero two).eqSymm))
  · exact .orI₁ (hdm.eqTrans (congrAdd (.eqRefl _) h1))
  · exact .botE _ (no_even hdm hhd one (h2.eqTrans (Common.mul_one_right two).eqSymm))
  · exact .orI₂ ((congrAdd (hdm.eqTrans (congrAdd (.eqRefl _) h3)) (.eqRefl one)).eqTrans hstep)

/-- Every factored `Conductor D x q` and **every** odd prime `d > q` (no mod-4 hypothesis)
produces an order `A_S` of degree `2 * phi q` and entry bound `c_d` whose degree-1
prime kernels unconditionally split both `m ≡ 1 (mod q)` and `(d/m) = 1` for every
prime `m ≥ 2 + d`. -/
theorem conductor_allOddPrime_exists_frobSplitOrder {D : PRAModel} {x : D.V} {q d : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (hqd : lt q d ∈ theory D x) :
    ∃ (A_S : TraceOrder 1) (c_d : PTm 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      le A_S.dim (two * phi q) ∈ theory D x ∧
      (∀ m T, prime m ∈ theory D x → le (two + d) m ∈ theory D x →
        PrimeKernel D x (traceToOrderProgram A_S c_d).enlarged.E A_S.dim m T →
        (kernelDegree (traceToOrderProgram A_S c_d).enlarged.E
          (identityMat A_S.dim) A_S.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x ∧ (rb d m ≐ one) ∈ theory D x) := by
  have hor := LeanProofs.IPRA.Foundations.GeneratedModels.mem_or_iff.mp
    (ipra_fact [hodd] => odd_mod_four_cases hodd)
  rcases hor with h1 | h3
  · obtain ⟨A_S, hidx, hdeg, hle, frob⟩ := conductor_realQuadratic_exists_frobSplitOrder c hd hodd h1 hqd
    exact ⟨A_S, quo d (two * two), hidx, hdeg, hle, frob⟩
  · obtain ⟨A_S, hidx, hdeg, hle, frob⟩ := conductor_quadratic_exists_frobSplitOrder c hd hodd h3 hqd
    exact ⟨A_S, succ (quo d (two * two)), hidx, hdeg, hle, frob⟩

/-- Unconditional `natEulerTable` Euler lower bound for split primes
(`m ≡ 1 (mod q)` and `(d/m) = 1`) for **every** odd prime `d > q` (no mod-4 hypothesis). -/
theorem conductor_allOddPrime_natEuler_split_lower {D : PRAModel} {x : D.V} {q d L N mult : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (hqd : lt q d ∈ theory D x)
    (hL : le two L ∈ theory D x)
    (hN : (two + N ≐ pw two L) ∈ theory D x)
    (hmult : le (two * phi q) mult ∈ theory D x) :
    ∃ (A_S : TraceOrder 1) (c_d : PTm 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      let p_S := traceToOrderProgram A_S c_d
      le (L * pw (denominator natEulerTable N (pairT d q)) mult)
         (lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D d *
            pw (weight natEulerTable quadSplitPrimeSelector N (pairT d q)) mult) ∈ theory D x := by
  have hor := LeanProofs.IPRA.Foundations.GeneratedModels.mem_or_iff.mp
    (ipra_fact [hodd] => odd_mod_four_cases hodd)
  rcases hor with h1 | h3
  · obtain ⟨A_S, hidx, hdeg, hb⟩ := conductor_realQuadratic_natEuler_split_lower c hd hodd h1 hqd hL hN hmult
    exact ⟨A_S, quo d (two * two), hidx, hdeg, hb⟩
  · obtain ⟨A_S, hidx, hdeg, hb⟩ := conductor_quadratic_natEuler_split_lower c hd hodd h3 hqd hL hN hmult
    exact ⟨A_S, succ (quo d (two * two)), hidx, hdeg, hb⟩

/-- Geometric-shell quadratic-twist prime-layer lower bound for **every** odd prime `d > q`,
driven solely by `Conductor D x q` (no mod-4 discriminant hypothesis). -/
theorem quadTwist_geomShell_of_conductor {D : PRAModel} {x : D.V}
    {X Y E₀ S q d : PTm 1}
    (c : Conductor D x q)
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (hqd : lt q d ∈ theory D x)
    (hx : le one X ∈ theory D x) (hxy : le X Y ∈ theory D x)
    (hcop : (gcd q d ≐ one) ∈ theory D x)
    (hE₀ : le two E₀ ∈ theory D x) :
    ∃ (A_H A_S : TraceOrder 1) (c_d : PTm 1),
      Supported (theory D x) (fun Γ => IndexData Γ A_H one) ∧
      Supported (theory D x) (fun Γ => IndexData Γ A_S c_d) ∧
      (A_H.dim ≐ phi q) ∈ theory D x ∧
      (A_S.dim ≐ two * phi q) ∈ theory D x ∧
      (let p_H := traceToOrderProgram A_H one
       let p_S := traceToOrderProgram A_S c_d
       let A₀ := lowerCoefficient p_S.enlarged.e A_S.dim p_S.enlarged.D d
       let A₁ := lowerCoefficient p_H.enlarged.e A_H.dim p_H.enlarged.D q * pw two (phi q)
       let R := autoGeomRatio A₀ A₁ (modOneMertensConst q) (quadTwistMertensConst q d)
       le (pw two (E₀ * pw R S)) (succ Y) ∈ theory D x →
       le (pw two (geomShellGainSum X Y E₀ R S))
          (ap2 (prodF (layer twistedPrimeBase)) (monus Y X) (layerInput X Y (pairT d q))) ∈ theory D x) := by
  have hor := LeanProofs.IPRA.Foundations.GeneratedModels.mem_or_iff.mp
    (ipra_fact [hodd] => odd_mod_four_cases hodd)
  rcases hor with h1 | h3
  · obtain ⟨A_H, A_S, hidx_H, hidx_S, hdeg_H, hdeg_S, hb⟩ :=
      quadTwist_geomShell_of_conductor_and_modOneDisc c hd hodd h1 hqd hx hxy hcop hE₀
    exact ⟨A_H, A_S, quo d (two * two), hidx_H, hidx_S, hdeg_H, hdeg_S, hb⟩
  · obtain ⟨A_H, A_S, hidx_H, hidx_S, hdeg_H, hdeg_S, hb⟩ :=
      quadTwist_geomShell_of_conductor_and_disc c hd hodd h3 hqd hx hxy hcop hE₀
    exact ⟨A_H, A_S, succ (quo d (two * two)), hidx_H, hidx_S, hdeg_H, hdeg_S, hb⟩

end AllOddPrimeConductorBridge

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
