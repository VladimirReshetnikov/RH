import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ImaginaryGenusOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DegreeOneFrobeniusSplitting
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RankOnePrincipalClassAndPrimeKernels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderSampleTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRowSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero

/-! # Unconditional cyclic index and residue-orbit bounds for `ℤ[i] ⊗ ℤ[√(-d)]` (`d = 4c + 1`)

Completes the degree-4 unramified genus-field package complementing `biquadraticGenusOrderProgram`
(`d + 1 = 4c`):
1. **Unrounded complex place rows & `SampleBounds`**:
   `genusSqrtApprox Q d := isqrt (Q² d) / Q`, `genusRealRow Q d = (1, 0, 0, -r)`,
   `genusImagRow Q d = (0, r, 1, 0)` satisfy `imaginaryGenus_sampleBounds` with row bound
   `succ d` and error bound `two * d` at every `Q ≥ 1, d ≥ 1`.
2. **Exact cyclic quotient cardinality**:
   `genusBaseRow d := (1 / p.denom) • stdRow two zero` satisfies `genusBaseRow_live` and
   `genusRealRow_mul_inclusion`, giving
   `((maximalCyclicQuotient p q (quadraticBlockInvolution two) (projection two two) two).card ≐ two)`
   unconditionally for `prime d`, `d = 4c + 1` via `quadraticBlock_maximalCyclicQuotient_card_eq_of_base_rows`.
3. **Unconditional `SelectedProjection` & `card ≤ two`**:
   Lifts `pureQuadraticOne_primePowWitness` (prime `2`, exponent `succ zero`) via
   `PrimePowWitness.tensorLeft` to `imaginaryGenus_primePowWitness`, proving `m ≡ 1 (mod 4)` for
   all degree-1 prime kernels of `p.enlarged` with `m ≥ 3` (`B₀ := one`). Pairs with
   `pureQuadratic_enlarged_modFour_normTag` and `OrderProgram.enlarged_presentations` (aligned
   with `maximalCyclicQuotient`) to prove `imaginaryGenus_residueOrbit_selectedProjection` and
   `imaginaryGenus_residueOrbit_card_le`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr bounded_negative)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose_lookup)
open LeanProofs.IPRA.Analysis.RationalAlgebra
  (add_congr multiply_commutative multiply_congr multiply_negative negative_congr
   negative_involution)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative represents)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_at matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matNeg matNeg_at
   matNeg_congr_matEq zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (orbitSum orbit_succ orbit_zero power power_of_matEq power_succ power_zero)
open LeanProofs.IPRA.Analysis.RationalDivision
  (divide multiply_reciprocal_right multiply_zero_left multiply_zero_right
   rationalEq_add_zero_left rationalEq_add_zero_right
   rationalEq_multiply_congr rationalEq_multiply_one_left rationalEq_multiply_one_right
   rationalEq_negative_congr rationalEq_of_eq rationalEq_recode
   rationalEq_refl rationalEq_symm rationalEq_trans reciprocal subtract
   subtract_congr subtract_rationalEq_congr subtract_self subtract_zero_right)
open LeanProofs.IPRA.Analysis.RationalEmbeddedLength (entries entries_congr entries_mul)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection subst_inclusion)
open LeanProofs.IPRA.Analysis.RationalFunctionalPairing
  (SampleBounds atPoint imagError imag_cell productValue realError real_cell)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_abs_iff bounded_fraction_iff embed embed_congr embed_equal embed_negative scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
  (OrderProgram PeakPlan PlaceRows cyclicReader maximalCyclicQuotient normReader orbitReader
   orderData)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_congr_matEq matKron_neg_left matKron_neg_right matKron_scale_right matMul_matKron)
open LeanProofs.IPRA.Analysis.RationalLatticeBox (stdRow)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (cell_congr identityMat identityMat_diag identityMat_off matEq matEq_at matEq_of_eq
   matEq_refl matEq_symm matEq_trans matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_neg_right matNeg_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixMagnitude (entries_of_cells)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_left matSub matSub_at matSub_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (simpleTensor simple_vector tensor_action)
open LeanProofs.IPRA.Analysis.RationalNaturalScaling (nat_nonzero)
open LeanProofs.IPRA.Analysis.RationalNonzero (not_nonzero_of_rationalEq_zero nonzero_of_rationalEq)
open LeanProofs.IPRA.Analysis.RationalRepresentations
  (represents_add represents_multiply represents_negative)
open LeanProofs.IPRA.Analysis.RationalRepresentationOrder
  (nat_ratio_represents represents_of_rationalEq scalar_one_nonzero)
open LeanProofs.IPRA.Analysis.RationalRowEvaluation (dot standard_dot)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_represents)
open LeanProofs.IPRA.Analysis.RationalSignedTranspose (evenPrefix prefix_zero)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul colOfMat colOfMat_at matMul_stdCol regRep regRep_congr_matEq regRep_stdCol
   stdCol stdCol_diag stdCol_off subst_stdCol)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (high low)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_or_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.IntOrder (zabs_congr)

-- ============================================================================
-- Section 1: Unrounded complex place rows and `imaginaryGenus_sampleBounds`
-- ============================================================================

section SampleBoundsSection

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rational approximation `isqrt(Q² d) / Q` to `√d`. -/
def genusSqrtApprox (Q d : PTm n) : PTm n :=
  divide (natCode (isqrt (Q * Q * d))) (natCode Q)

/-- Real coordinate row `(1, 0, 0, -r)` for `1 ⊗ 1 ↦ 1, 1 ⊗ √(-d) ↦ i√d, i ⊗ 1 ↦ i, i ⊗ √(-d) ↦ -√d`. -/
def genusRealRow (Q d : PTm n) : PTm n :=
  matSub (stdRow (two * two) zero)
    (scaleMat (genusSqrtApprox Q d) (stdRow (two * two) (succ two)) one (two * two))
    one (two * two)

/-- Imaginary coordinate row `(0, r, 1, 0)`. -/
def genusImagRow (Q d : PTm n) : PTm n :=
  matAdd (scaleMat (genusSqrtApprox Q d) (stdRow (two * two) one) one (two * two))
    (stdRow (two * two) two)
    one (two * two)

private theorem idx0_lt4 : Γ ⊢[PRAAx] lt (zero : PTm n) (two * two) := by ipra_le!
private theorem idx1_lt4 : Γ ⊢[PRAAx] lt (one : PTm n) (two * two) := by ipra_le!
private theorem idx2_lt4 : Γ ⊢[PRAAx] lt (two : PTm n) (two * two) := by ipra_le!
private theorem idx3_lt4 : Γ ⊢[PRAAx] lt (succ two : PTm n) (two * two) := by ipra_le!
private theorem idx0_lt1 : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one

private theorem ne_01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (by ipra_le!)
private theorem ne_02 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ two) := Common.ne_of_lt (by ipra_le!)
private theorem ne_03 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ succ two) := Common.ne_of_lt (by ipra_le!)
private theorem ne_12 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ two) := Common.ne_of_lt (by ipra_le!)
private theorem ne_13 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ succ two) := Common.ne_of_lt (by ipra_le!)
private theorem ne_23 : Γ ⊢[PRAAx] neg ((two : PTm n) ≐ succ two) := Common.ne_of_lt (by ipra_le!)

-- Closed & rationalEq algebra helpers (zero `ipra_natcode` on non-constants)

private theorem neg_zero_eq : Γ ⊢[PRAAx] negative (scalarZero : PTm n) ≐ scalarZero := by
  ipra_natcode

private theorem sub_zero_zero_eq : Γ ⊢[PRAAx] subtract (scalarZero : PTm n) scalarZero ≐ scalarZero :=
  subtract_self scalarZero

private theorem add_zero_zero_eq : Γ ⊢[PRAAx] add (scalarZero : PTm n) scalarZero ≐ scalarZero := by
  ipra_natcode

private theorem ratEq_sub_zero_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract a scalarZero) a :=
  rationalEq_trans (rationalEq_of_eq (subtract_zero_right a)) (rationalEq_recode a)

private theorem ratEq_sub_zero_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract scalarZero a) (negative a) :=
  rationalEq_add_zero_left (negative a)

private theorem neg_mul_left_ratEq (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (negative a) b) (negative (multiply a b)) :=
  rationalEq_of_eq ((multiply_commutative (negative a) b).eqTrans
    ((multiply_negative b a).eqTrans (negative_congr (multiply_commutative b a))))

private theorem neg_mul_neg_ratEq (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (negative a) (negative b)) (multiply a b) :=
  rationalEq_trans (rationalEq_of_eq (multiply_negative (negative a) b))
    (rationalEq_trans (rationalEq_negative_congr (neg_mul_left_ratEq a b))
      (rationalEq_trans (rationalEq_of_eq (negative_involution (multiply a b)))
        (rationalEq_recode (multiply a b))))

private theorem mul_zero_r_ratEq (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a scalarZero) scalarZero :=
  rationalEq_of_eq (multiply_zero_right a)

private theorem mul_zero_l_ratEq (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarZero a) scalarZero :=
  rationalEq_of_eq (multiply_zero_left a)

private theorem stdRow_diag (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (stdRow m i) zero i ≐ scalarOne :=
  (transpose_lookup (stdCol m i) m one zero i idx0_lt1 hi).eqTrans
    (stdCol_diag m i i hi hi (.eqRefl i))

private theorem stdRow_off (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] cell (stdRow m i) zero j ≐ scalarZero :=
  (transpose_lookup (stdCol m i) m one zero j idx0_lt1 hj).eqTrans
    (stdCol_off m i j hj hi hne)

private theorem genusRealRow_cell {Q d i : PTm n} (hi : Γ ⊢[PRAAx] lt i (two * two)) :
    Γ ⊢[PRAAx] cell (genusRealRow Q d) zero i ≐
      subtract (cell (stdRow (two * two) zero) zero i)
        (multiply (genusSqrtApprox Q d) (cell (stdRow (two * two) (succ two)) zero i)) :=
  (matSub_at _ _ one (two * two) zero i idx0_lt1 hi).eqTrans
    (subtract_congr (.eqRefl _) (scaleMat_at _ _ one (two * two) zero i idx0_lt1 hi))

private theorem genusImagRow_cell {Q d i : PTm n} (hi : Γ ⊢[PRAAx] lt i (two * two)) :
    Γ ⊢[PRAAx] cell (genusImagRow Q d) zero i ≐
      add (multiply (genusSqrtApprox Q d) (cell (stdRow (two * two) one) zero i))
        (cell (stdRow (two * two) two) zero i) :=
  (matAdd_at _ _ one (two * two) zero i idx0_lt1 hi).eqTrans
    (add_congr (scaleMat_at _ _ one (two * two) zero i idx0_lt1 hi) (.eqRefl _))

private theorem genusRealRow_0 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusRealRow Q d) zero zero) scalarOne :=
  rationalEq_trans (rationalEq_of_eq ((genusRealRow_cell idx0_lt4).eqTrans
    (subtract_congr (stdRow_diag _ zero idx0_lt4)
      ((multiply_congr (.eqRefl _) (stdRow_off _ (succ two) zero idx3_lt4 idx0_lt4 ne_03)).eqTrans
        (multiply_zero_right _)))))
    (ratEq_sub_zero_right scalarOne)

private theorem genusRealRow_1 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusRealRow Q d) zero one) scalarZero :=
  rationalEq_of_eq ((genusRealRow_cell idx1_lt4).eqTrans
    ((subtract_congr (stdRow_off _ zero one idx0_lt4 idx1_lt4 (Order.ne_symm ne_01))
      ((multiply_congr (.eqRefl _) (stdRow_off _ (succ two) one idx3_lt4 idx1_lt4 ne_13)).eqTrans
        (multiply_zero_right _))).eqTrans
      sub_zero_zero_eq))

private theorem genusRealRow_2 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusRealRow Q d) zero two) scalarZero :=
  rationalEq_of_eq ((genusRealRow_cell idx2_lt4).eqTrans
    ((subtract_congr (stdRow_off _ zero two idx0_lt4 idx2_lt4 (Order.ne_symm ne_02))
      ((multiply_congr (.eqRefl _) (stdRow_off _ (succ two) two idx3_lt4 idx2_lt4 ne_23)).eqTrans
        (multiply_zero_right _))).eqTrans
      sub_zero_zero_eq))

private theorem genusRealRow_3 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusRealRow Q d) zero (succ two)) (negative (genusSqrtApprox Q d)) :=
  rationalEq_trans (rationalEq_of_eq (genusRealRow_cell idx3_lt4))
    (rationalEq_trans
      (RationalDivision.rationalEq_subtract_congr
        (rationalEq_of_eq (stdRow_off _ zero (succ two) idx0_lt4 idx3_lt4 (Order.ne_symm ne_03)))
        (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq (stdRow_diag _ (succ two) idx3_lt4)))
          (rationalEq_multiply_one_right _)))
      (ratEq_sub_zero_left _))

private theorem genusImagRow_0 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusImagRow Q d) zero zero) scalarZero :=
  rationalEq_of_eq ((genusImagRow_cell idx0_lt4).eqTrans
    ((add_congr
      ((multiply_congr (.eqRefl _) (stdRow_off _ one zero idx1_lt4 idx0_lt4 ne_01)).eqTrans
        (multiply_zero_right _))
      (stdRow_off _ two zero idx2_lt4 idx0_lt4 ne_02)).eqTrans
      add_zero_zero_eq))

private theorem genusImagRow_1 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusImagRow Q d) zero one) (genusSqrtApprox Q d) :=
  rationalEq_trans (rationalEq_of_eq (genusImagRow_cell idx1_lt4))
    (rationalEq_trans
      (RationalDivision.rationalEq_add_congr
        (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq (stdRow_diag _ one idx1_lt4)))
          (rationalEq_multiply_one_right _))
        (rationalEq_of_eq (stdRow_off _ two one idx2_lt4 idx1_lt4 ne_12)))
      (rationalEq_add_zero_right _))

private theorem genusImagRow_2 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusImagRow Q d) zero two) scalarOne :=
  rationalEq_trans (rationalEq_of_eq (genusImagRow_cell idx2_lt4))
    (rationalEq_trans
      (RationalDivision.rationalEq_add_congr
        (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_of_eq (stdRow_off _ one two idx1_lt4 idx2_lt4 (Order.ne_symm ne_12))))
          (mul_zero_r_ratEq _))
        (rationalEq_of_eq (stdRow_diag _ two idx2_lt4)))
      (rationalEq_add_zero_left scalarOne))

private theorem genusImagRow_3 (Q d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (genusImagRow Q d) zero (succ two)) scalarZero :=
  rationalEq_of_eq ((genusImagRow_cell idx3_lt4).eqTrans
    ((add_congr
      ((multiply_congr (.eqRefl _) (stdRow_off _ one (succ two) idx1_lt4 idx3_lt4 (Order.ne_symm ne_13))).eqTrans
        (multiply_zero_right _))
      (stdRow_off _ two (succ two) idx2_lt4 idx3_lt4 (Order.ne_symm ne_23))).eqTrans
      add_zero_zero_eq))

private theorem atPoint_0 (Q d : PTm n) :
    Γ ⊢[PRAAx] atPoint (genusRealRow Q d) (genusImagRow Q d) zero (pairT scalarOne scalarZero) :=
  .andI (rationalEq_trans (genusRealRow_0 Q d) (rationalEq_of_eq (fst_pair _ _).eqSymm))
        (rationalEq_trans (genusImagRow_0 Q d) (rationalEq_of_eq (snd_pair _ _).eqSymm))

private theorem atPoint_1 (Q d : PTm n) :
    Γ ⊢[PRAAx] atPoint (genusRealRow Q d) (genusImagRow Q d) one (pairT scalarZero (genusSqrtApprox Q d)) :=
  .andI (rationalEq_trans (genusRealRow_1 Q d) (rationalEq_of_eq (fst_pair _ _).eqSymm))
        (rationalEq_trans (genusImagRow_1 Q d) (rationalEq_of_eq (snd_pair _ _).eqSymm))

private theorem atPoint_2 (Q d : PTm n) :
    Γ ⊢[PRAAx] atPoint (genusRealRow Q d) (genusImagRow Q d) two (pairT scalarZero scalarOne) :=
  .andI (rationalEq_trans (genusRealRow_2 Q d) (rationalEq_of_eq (fst_pair _ _).eqSymm))
        (rationalEq_trans (genusImagRow_2 Q d) (rationalEq_of_eq (snd_pair _ _).eqSymm))

private theorem atPoint_3 (Q d : PTm n) :
    Γ ⊢[PRAAx] atPoint (genusRealRow Q d) (genusImagRow Q d) (succ two)
      (pairT (negative (genusSqrtApprox Q d)) scalarZero) :=
  .andI (rationalEq_trans (genusRealRow_3 Q d) (rationalEq_of_eq (fst_pair _ _).eqSymm))
        (rationalEq_trans (genusImagRow_3 Q d) (rationalEq_of_eq (snd_pair _ _).eqSymm))

-- Algebra multiplication helpers for `imaginaryGenusTraceOrder d`

private theorem stdCol_idx_eq_ig {k : ℕ} {Δ : List (Fm PTm k)} (m : PTm k) {i j : PTm k}
    (h : Δ ⊢[PRAAx] i ≐ j) :
    Δ ⊢[PRAAx] matEq (stdCol m i) (stdCol m j) m one :=
  matEq_of_eq (by with_reducible ipra_rw [h] using [subst_stdCol])

private theorem matMul_matKron_col_ig {k : ℕ} {Δ : List (Fm PTm k)} (A₁ B₁ x y : PTm k) :
    Δ ⊢[PRAAx] matEq
      (matMul (matKron A₁ B₁ two two two two) (matKron x y two one two one) (two * two) (two * two) one)
      (matKron (matMul A₁ x two two one) (matMul B₁ y two two one) two one two one)
      (two * two) one := by
  have hm := matMul_matKron (Γ := Δ) A₁ B₁ x y two two one two two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at hm using [subst_matEq, subst_matMul]
  exact hm

private theorem matKron_congr_col_ig {k : ℕ} {Δ : List (Fm PTm k)} {x x' y y' : PTm k}
    (hx : Δ ⊢[PRAAx] matEq x x' two one) (hy : Δ ⊢[PRAAx] matEq y y' two one) :
    Δ ⊢[PRAAx] matEq (matKron x y two one two one) (matKron x' y' two one two one) (two * two) one := by
  have hc := matKron_congr_matEq (Γ := Δ) hx hy
  with_reducible ipra_rw [one_mul (one : PTm k)] at hc using [subst_matEq]
  exact hc

private theorem matKron_neg_left_col_ig {k : ℕ} {Δ : List (Fm PTm k)} (x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron (matNeg x two one) y two one two one)
      (matNeg (matKron x y two one two one) (two * two) one) (two * two) one := by
  have h := matKron_neg_left (Γ := Δ) x y two one two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at h using [subst_matEq, RationalBlockTriangular.subst_matNeg]
  exact h

private theorem matKron_neg_right_col_ig {k : ℕ} {Δ : List (Fm PTm k)} (x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron x (matNeg y two one) two one two one)
      (matNeg (matKron x y two one two one) (two * two) one) (two * two) one := by
  have h := matKron_neg_right (Γ := Δ) x y two one two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at h using [subst_matEq, RationalBlockTriangular.subst_matNeg]
  exact h

private theorem matKron_scale_right_col_ig {k : ℕ} {Δ : List (Fm PTm k)} (s x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron x (scaleMat s y two one) two one two one)
      (scaleMat s (matKron x y two one two one) (two * two) one) (two * two) one := by
  have h := matKron_scale_right (Γ := Δ) s x y two one two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at h using [subst_matEq, RationalMatrixScaling.subst_scaleMat]
  exact h

private theorem tensor_basis_mul_ig {E F a₁ b₁ a₂ b₂ A B : PTm n}
    (ha₁ : Γ ⊢[PRAAx] lt a₁ two) (hb₁ : Γ ⊢[PRAAx] lt b₁ two)
    (ha₂ : Γ ⊢[PRAAx] lt a₂ two) (hb₂ : Γ ⊢[PRAAx] lt b₂ two)
    (hA : Γ ⊢[PRAAx] matEq (algMul E two (stdCol two a₁) (stdCol two a₂)) A two one)
    (hB : Γ ⊢[PRAAx] matEq (algMul F two (stdCol two b₁) (stdCol two b₂)) B two one) :
    Γ ⊢[PRAAx] matEq
      (algMul (RationalMetricGraph.tensorBasis E F two two) (two * two)
        (stdCol (two * two) (a₁ * two + b₁)) (stdCol (two * two) (a₂ * two + b₂)))
      (matKron A B two one two one) (two * two) one := by
  have he₁ : Γ ⊢[PRAAx] matEq (stdCol (two * two) (a₁ * two + b₁))
      (simpleTensor (stdCol two a₁) (stdCol two b₁) two two) (two * two) one :=
    matEq_symm (matEq_trans (simple_vector _ _ pos_four_ig) (kron_stdCol_eq_stdCol ha₁ hb₁))
  have he₂ : Γ ⊢[PRAAx] matEq (stdCol (two * two) (a₂ * two + b₂))
      (simpleTensor (stdCol two a₂) (stdCol two b₂) two two) (two * two) one :=
    matEq_symm (matEq_trans (simple_vector _ _ pos_four_ig) (kron_stdCol_eq_stdCol ha₂ hb₂))
  have hact := tensor_action (Γ := Γ) E F (stdCol two a₁) (stdCol two b₁) pos_four_ig
  exact matEq_trans
    (matMul_congr_left _ (two * two) (two * two) one (regRep_congr_matEq he₁))
    (matEq_trans
      (matMul_congr_right _ (two * two) (two * two) one he₂)
      (matEq_trans
        (matMul_congr_left _ (two * two) (two * two) one hact)
        (matEq_trans
          (matMul_congr_right _ (two * two) (two * two) one (simple_vector _ _ pos_four_ig))
          (matEq_trans (matMul_matKron_col_ig _ _ _ _) (matKron_congr_col_ig hA hB)))))

private theorem pure_e1_e0_ig (d : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (stdCol two one) (stdCol two zero))
      (stdCol two one) two one := by
  have hr : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (stdCol two one)) (pureCompanion d) two two :=
    matEq_trans (regRep_stdCol (pureBasis d) two one high) (matEq_of_eq (RationalTwoByTwo.second _ _))
  refine matEq_trans (matMul_congr_left _ two two one hr) ?_
  refine matEq_trans (matMul_stdCol (pureCompanion d) two two zero low) ?_
  exact RationalTwoByTwo.column_eq
    (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans
      ((RationalTwoByTwo.at00 _ _ _ _).eqTrans (stdCol_off two one zero low high ne_01).eqSymm)))
    (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans
      ((RationalTwoByTwo.at10 _ _ _ _).eqTrans (stdCol_diag two one one high high (.eqRefl _)).eqSymm)))

private theorem pure_e0_mul_ig (d x : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (stdCol two zero) x) x two one :=
  matEq_trans (matMul_congr_left x two two one (pureQuadratic_star (Γ := Γ) d).andE₁.andE₁.andE₂.andE₁)
    (matMul_id_left x two one)

private theorem pure_e1_e1_ig (d : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (stdCol two one) (stdCol two one))
      (matNeg (scaleMat (natCode d) (stdCol two zero) two one) two one) two one := by
  have hr : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (stdCol two one)) (pureCompanion d) two two :=
    matEq_trans (regRep_stdCol (pureBasis d) two one high) (matEq_of_eq (RationalTwoByTwo.second _ _))
  refine matEq_trans (matMul_congr_left _ two two one hr) ?_
  refine matEq_trans (matMul_stdCol (pureCompanion d) two two one high) ?_
  exact RationalTwoByTwo.column_eq
    (rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans (RationalTwoByTwo.at01 _ _ _ _)))
      (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (matNeg_at _ two one zero zero low idx0_lt1))
        (rationalEq_negative_congr (rationalEq_trans
          (rationalEq_of_eq ((scaleMat_at (natCode d) (stdCol two zero) two one zero zero low idx0_lt1).eqTrans
            (multiply_congr (.eqRefl _) (stdCol_diag two zero zero low low (.eqRefl _)))))
          (rationalEq_multiply_one_right (natCode d)))))))
    (rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans (RationalTwoByTwo.at11 _ _ _ _)))
      (rationalEq_of_eq (neg_zero_eq.eqSymm.eqTrans
        ((negative_congr
          ((scaleMat_at (natCode d) (stdCol two zero) two one one zero high idx0_lt1).eqTrans
            ((multiply_congr (.eqRefl _) (stdCol_off two zero one high low (Order.ne_symm ne_01))).eqTrans
              (multiply_zero_right _)))).eqSymm.eqTrans
          (matNeg_at _ two one one zero high idx0_lt1).eqSymm))))

private theorem genus_e0_mul {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (x : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) zero) x) x (two * two) one := by
  intro L
  have halg := (imaginaryGenus_valid hd).andE₂.andE₁.andE₁
  exact matEq_trans (matMul_congr_left x _ _ one (regRep_congr_matEq (matEq_symm (imaginaryGenus_unit_eq d))))
    (matEq_trans (matMul_congr_left x _ _ one halg.andE₁.andE₂.andE₁) (matMul_id_left x _ one))

private theorem genus_mul_e0 {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (x : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) x (stdCol (two * two) zero)) x (two * two) one := by
  intro L
  have hcomm := (imaginaryGenus_valid hd).andE₂.andE₁.andE₁
  exact matEq_trans (algMul_comm hcomm x (stdCol (two * two) zero)) (genus_e0_mul hd x)

private theorem genus_comm_mul {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (a b : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) a b) (algMul L.E (two * two) b a) (two * two) one :=
  algMul_comm (imaginaryGenus_valid hd).andE₂.andE₁.andE₁ a b

private theorem genus_e1_e1 (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) one) (stdCol (two * two) one))
      (matNeg (scaleMat (natCode d) (stdCol (two * two) zero) (two * two) one) (two * two) one) (two * two) one := by
  intro L
  have hbase := tensor_basis_mul_ig (Γ := Γ) (E := pureBasis one) (F := pureBasis d)
    low high low high (pure_e0_mul_ig (Γ := Γ) one (stdCol two zero)) (pure_e1_e1_ig (Γ := Γ) d)
  have he1 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (one : PTm n) ≐ zero * two + one)
  have h0 := matEq_trans (kron_stdCol_eq_stdCol (Γ := Γ) low low)
    (stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (zero : PTm n) * two + zero ≐ zero))
  exact matEq_trans (matMul_congr_left _ _ _ one (regRep_congr_matEq he1))
    (matEq_trans (matMul_congr_right _ _ _ one he1)
      (matEq_trans hbase
        (matEq_trans (matKron_neg_right_col_ig _ _)
          (matNeg_congr_matEq (matEq_trans (matKron_scale_right_col_ig _ _ _)
            (scaleMat_congr_matEq (rationalEq_refl _) h0))))))

private theorem genus_e1_e2 (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) one) (stdCol (two * two) two))
      (stdCol (two * two) (succ two)) (two * two) one := by
  intro L
  have hbase := tensor_basis_mul_ig (Γ := Γ) (E := pureBasis one) (F := pureBasis d)
    low high high low (pure_e0_mul_ig (Γ := Γ) one (stdCol two one)) (pure_e1_e0_ig (Γ := Γ) d)
  have he1 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (one : PTm n) ≐ zero * two + one)
  have he2 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ one * two + zero)
  have h3 := matEq_trans (kron_stdCol_eq_stdCol (Γ := Γ) high high)
    (stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (one : PTm n) * two + one ≐ succ two))
  exact matEq_trans (matMul_congr_left _ _ _ one (regRep_congr_matEq he1))
    (matEq_trans (matMul_congr_right _ _ _ one he2) (matEq_trans hbase h3))

private theorem genus_e1_e3 (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) one) (stdCol (two * two) (succ two)))
      (matNeg (scaleMat (natCode d) (stdCol (two * two) two) (two * two) one) (two * two) one) (two * two) one := by
  intro L
  have hbase := tensor_basis_mul_ig (Γ := Γ) (E := pureBasis one) (F := pureBasis d)
    low high high high (pure_e0_mul_ig (Γ := Γ) one (stdCol two one)) (pure_e1_e1_ig (Γ := Γ) d)
  have he1 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (one : PTm n) ≐ zero * two + one)
  have he3 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (succ two : PTm n) ≐ one * two + one)
  have h2 := matEq_trans (kron_stdCol_eq_stdCol (Γ := Γ) high low)
    (stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (one : PTm n) * two + zero ≐ two))
  exact matEq_trans (matMul_congr_left _ _ _ one (regRep_congr_matEq he1))
    (matEq_trans (matMul_congr_right _ _ _ one he3)
      (matEq_trans hbase
        (matEq_trans (matKron_neg_right_col_ig _ _)
          (matNeg_congr_matEq (matEq_trans (matKron_scale_right_col_ig _ _ _)
            (scaleMat_congr_matEq (rationalEq_refl _) h2))))))

private theorem genus_e2_e3 (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) two) (stdCol (two * two) (succ two)))
      (matNeg (stdCol (two * two) one) (two * two) one) (two * two) one := by
  intro L
  have hleft : Γ ⊢[PRAAx] matEq (algMul (pureBasis one) two (stdCol two one) (stdCol two one))
      (matNeg (stdCol two zero) two one) two one :=
    matEq_trans (pure_e1_e1_ig one) (matNeg_congr_matEq (scaleMat_one (stdCol two zero) two one))
  have hbase := tensor_basis_mul_ig (Γ := Γ) (E := pureBasis one) (F := pureBasis d)
    high low high high hleft (pure_e0_mul_ig (Γ := Γ) d (stdCol two one))
  have he2 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ one * two + zero)
  have he3 := stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (succ two : PTm n) ≐ one * two + one)
  have h1 := matEq_trans (kron_stdCol_eq_stdCol (Γ := Γ) low high)
    (stdCol_idx_eq_ig (two * two) (by ipra_ring : Γ ⊢[PRAAx] (zero : PTm n) * two + one ≐ one))
  exact matEq_trans (matMul_congr_left _ _ _ one (regRep_congr_matEq he2))
    (matEq_trans (matMul_congr_right _ _ _ one he3)
      (matEq_trans hbase (matEq_trans (matKron_neg_left_col_ig _ _) (matNeg_congr_matEq h1))))

-- Row dot evaluations on `stdCol`, `matNeg`, and `scaleMat`

private theorem dot_congr_ig {R X Y : PTm n}
    (h : Γ ⊢[PRAAx] matEq X Y (two * two) one) :
    Γ ⊢[PRAAx] rationalEq (dot R (two * two) X) (dot R (two * two) Y) :=
  matEq_at (matMul_congr_right R one (two * two) one h) idx0_lt1 idx0_lt1

private theorem dot_neg_ig {R X : PTm n} :
    Γ ⊢[PRAAx] rationalEq (dot R (two * two) (matNeg X (two * two) one))
      (negative (dot R (two * two) X)) :=
  rationalEq_trans
    (matEq_at (matMul_neg_right R X one (two * two) one) idx0_lt1 idx0_lt1)
    (rationalEq_of_eq (matNeg_at _ one one zero zero idx0_lt1 idx0_lt1))

private theorem dot_scale_ig {s R X : PTm n} :
    Γ ⊢[PRAAx] rationalEq (dot R (two * two) (scaleMat s X (two * two) one))
      (multiply s (dot R (two * two) X)) :=
  rationalEq_trans
    (matEq_at (scaleMat_mul_left s R X one (two * two) one) idx0_lt1 idx0_lt1)
    (rationalEq_of_eq (scaleMat_at s _ one one zero zero idx0_lt1 idx0_lt1))

private theorem dot_std_eq {R i v : PTm n} (hi : Γ ⊢[PRAAx] lt i (two * two))
    (hv : Γ ⊢[PRAAx] rationalEq (cell R zero i) v) :
    Γ ⊢[PRAAx] rationalEq (dot R (two * two) (stdCol (two * two) i)) v :=
  rationalEq_trans (rationalEq_symm (standard_dot R hi)) hv

private theorem prodVal_fst {E R S i j X v : PTm n}
    (hprod : Γ ⊢[PRAAx] matEq (algMul E (two * two) (stdCol (two * two) i) (stdCol (two * two) j)) X (two * two) one)
    (hdot : Γ ⊢[PRAAx] rationalEq (dot R (two * two) X) v) :
    Γ ⊢[PRAAx] rationalEq (fstT (productValue E (two * two) R S i j)) v :=
  rationalEq_trans (rationalEq_of_eq (fst_pair _ _)) (rationalEq_trans (dot_congr_ig hprod) hdot)

private theorem prodVal_snd {E R S i j X v : PTm n}
    (hprod : Γ ⊢[PRAAx] matEq (algMul E (two * two) (stdCol (two * two) i) (stdCol (two * two) j)) X (two * two) one)
    (hdot : Γ ⊢[PRAAx] rationalEq (dot S (two * two) X) v) :
    Γ ⊢[PRAAx] rationalEq (sndT (productValue E (two * two) R S i j)) v :=
  rationalEq_trans (rationalEq_of_eq (snd_pair _ _)) (rationalEq_trans (dot_congr_ig hprod) hdot)

-- `qmul` reduction helpers (completely free of `ipra_natcode`)

private theorem qmul_fst_eq (a b c d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (fstT (qmul (pairT a b) (pairT c d))) (subtract (multiply a c) (multiply b d)) :=
  rationalEq_of_eq ((fst_pair _ _).eqTrans
    (add_congr (multiply_congr (fst_pair a b) (fst_pair c d))
      (negative_congr (multiply_congr (snd_pair a b) (snd_pair c d)))))

private theorem qmul_snd_eq (a b c d : PTm n) :
    Γ ⊢[PRAAx] rationalEq (sndT (qmul (pairT a b) (pairT c d))) (add (multiply a d) (multiply b c)) :=
  rationalEq_of_eq ((snd_pair _ _).eqTrans
    (add_congr (multiply_congr (fst_pair a b) (snd_pair c d))
      (multiply_congr (snd_pair a b) (fst_pair c d))))

private theorem realErr_zero {E R S i j pa pb u : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (two * two)) (hj : Γ ⊢[PRAAx] lt j (two * two))
    (hpi : Γ ⊢[PRAAx] atPoint R S i pa) (hpj : Γ ⊢[PRAAx] atPoint R S j pb)
    (hu : Γ ⊢[PRAAx] rationalEq (fstT (productValue E (two * two) R S i j)) u)
    (hv : Γ ⊢[PRAAx] rationalEq (fstT (qmul pa pb)) u) :
    Γ ⊢[PRAAx] rationalEq (cell (realError E (two * two) R S) i j) scalarZero :=
  rationalEq_trans (rationalEq_of_eq (real_cell E hi hj hpi hpj))
    (rationalEq_trans (RationalDivision.rationalEq_subtract_congr hu hv) (rationalEq_of_eq (subtract_self u)))

private theorem imagErr_zero {E R S i j pa pb u : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (two * two)) (hj : Γ ⊢[PRAAx] lt j (two * two))
    (hpi : Γ ⊢[PRAAx] atPoint R S i pa) (hpj : Γ ⊢[PRAAx] atPoint R S j pb)
    (hu : Γ ⊢[PRAAx] rationalEq (sndT (productValue E (two * two) R S i j)) u)
    (hv : Γ ⊢[PRAAx] rationalEq (sndT (qmul pa pb)) u) :
    Γ ⊢[PRAAx] rationalEq (cell (imagError E (two * two) R S) i j) scalarZero :=
  rationalEq_trans (rationalEq_of_eq (imag_cell E hi hj hpi hpj))
    (rationalEq_trans (RationalDivision.rationalEq_subtract_congr hu hv) (rationalEq_of_eq (subtract_self u)))

private theorem neg_zero_ratEq : Γ ⊢[PRAAx] rationalEq (negative (scalarZero : PTm n)) scalarZero :=
  rationalEq_of_eq neg_zero_eq

private theorem qmul_fst_00 (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (multiply a b) (multiply scalarZero scalarZero)) (multiply a b) :=
  rationalEq_trans (RationalDivision.rationalEq_subtract_congr (rationalEq_refl _) (mul_zero_l_ratEq scalarZero))
    (ratEq_sub_zero_right _)

private theorem qmul_fst_z0 (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (multiply a scalarZero) (multiply scalarZero b)) scalarZero :=
  rationalEq_trans (RationalDivision.rationalEq_subtract_congr (mul_zero_r_ratEq a) (mul_zero_l_ratEq b))
    (rationalEq_of_eq sub_zero_zero_eq)

private theorem qmul_fst_0z (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (multiply scalarZero a) (multiply b scalarZero)) scalarZero :=
  rationalEq_trans (RationalDivision.rationalEq_subtract_congr (mul_zero_l_ratEq a) (mul_zero_r_ratEq b))
    (rationalEq_of_eq sub_zero_zero_eq)

private theorem qmul_fst_im (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (multiply scalarZero scalarZero) (multiply a b)) (negative (multiply a b)) :=
  rationalEq_trans (RationalDivision.rationalEq_subtract_congr (mul_zero_l_ratEq scalarZero) (rationalEq_refl _))
    (ratEq_sub_zero_left _)

private theorem qmul_snd_00 (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (multiply a scalarZero) (multiply scalarZero b)) scalarZero :=
  rationalEq_trans (RationalDivision.rationalEq_add_congr (mul_zero_r_ratEq a) (mul_zero_l_ratEq b))
    (rationalEq_of_eq add_zero_zero_eq)

private theorem qmul_snd_00' (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (multiply scalarZero a) (multiply b scalarZero)) scalarZero :=
  rationalEq_trans (RationalDivision.rationalEq_add_congr (mul_zero_l_ratEq a) (mul_zero_r_ratEq b))
    (rationalEq_of_eq add_zero_zero_eq)

private theorem qmul_snd_l (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (multiply a b) (multiply scalarZero scalarZero)) (multiply a b) :=
  rationalEq_trans (RationalDivision.rationalEq_add_congr (rationalEq_refl _) (mul_zero_l_ratEq scalarZero))
    (rationalEq_add_zero_right _)

private theorem qmul_snd_r (a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (multiply scalarZero scalarZero) (multiply a b)) (multiply a b) :=
  rationalEq_trans (RationalDivision.rationalEq_add_congr (mul_zero_l_ratEq scalarZero) (rationalEq_refl _))
    (rationalEq_add_zero_left _)

-- Bounded cell helpers

private theorem cell_bounded_of_zero {c Q B : PTm n}
    (hz : Γ ⊢[PRAAx] rationalEq c scalarZero) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) c)) B one := by
  have h0 : Γ ⊢[PRAAx] rationalEq (multiply (natCode Q) c) scalarZero :=
    rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hz)
      (rationalEq_of_eq (multiply_zero_right _))
  have hrep := represents_of_rationalEq h0 (natCode_represents zero)
  exact (bounded_fraction_iff B (le_refl one) (le_refl one) hrep).iffMpr
    (le_congr ((congrMul (zabs_ofNat zero) (.eqRefl one)).eqTrans (zero_mul one)).eqSymm
      (.eqRefl _) (zero_le _))

private theorem isqrt_bounds_ig {Q d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    let k := isqrt (Q * Q * d)
    Γ ⊢[PRAAx] (le k (Q * d) ⋏ (le (k * k) (Q * Q * d) ⋏ le (monus (Q * Q * d) (k * k)) (two * k))) := by
  intro k
  have hk_sq : Γ ⊢[PRAAx] le (k * k) (Q * Q * d) := isqrt_le (Q * Q * d)
  have hd_sq : Γ ⊢[PRAAx] le d (d * d) :=
    le_congr (Common.mul_one_right d) (.eqRefl _) (mul_le_mul_left d hd)
  have hk_le : Γ ⊢[PRAAx] le k (Q * d) :=
    Common.le_of_sq_le (le_trans hk_sq
      (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] (Q * Q) * (d * d) ≐ (Q * d) * (Q * d))
        (mul_le_mul_left (Q * Q) hd_sq)))
  have hlt : Γ ⊢[PRAAx] lt (Q * Q * d) ((k + one) * (k + one)) := lt_isqrt_succ_sq (Q * Q * d)
  have hstep : Γ ⊢[PRAAx] le (Q * Q * d) (k * k + two * k) :=
    Common.le_of_lt_succ (lt_congr (.eqRefl _)
      (by ipra_ring : Γ ⊢[PRAAx] (k + one) * (k + one) ≐ succ (k * k + two * k)) hlt)
  have hdiff : Γ ⊢[PRAAx] le (monus (Q * Q * d) (k * k)) (two * k) :=
    RationalPrimeValuationOrder.le_of_add_le_add_left (le_congr (eq_add_of_le hk_sq) (.eqRefl _) hstep)
  exact .andI hk_le (.andI hk_sq hdiff)

private theorem err_pos_bound {c Q d : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] rationalEq c (subtract (natCode d) (multiply (genusSqrtApprox Q d) (genusSqrtApprox Q d)))) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) c)) (two * d) one := by
  let k := isqrt (Q * Q * d)
  let r := genusSqrtApprox Q d
  have hb := isqrt_bounds_ig (Q := Q) hd
  have hrepr : Γ ⊢[PRAAx] represents r (ZT.ofNat k) Q := nat_ratio_represents k Q hQ
  have hrepm := represents_multiply r r (ZT.ofNat k) (ZT.ofNat k) Q Q hrepr hrepr
  have hrepn := represents_negative (multiply r r) (ZT.ofNat k * ZT.ofNat k) (Q * Q) hrepm
  have hreps := represents_add (natCode d) (negative (multiply r r))
    (ZT.ofNat d) (-(ZT.ofNat k * ZT.ofNat k)) one (Q * Q) (natCode_represents d) hrepn
  have hrep_c := represents_of_rationalEq hc hreps
  have hrep_Qc := represents_multiply (natCode Q) c (ZT.ofNat Q) _ one (one * (Q * Q)) (natCode_represents Q) hrep_c
  let num : ZT n := ZT.ofNat Q * (ZT.ofNat d * ZT.ofNat (Q * Q) + -(ZT.ofNat k * ZT.ofNat k) * ZT.ofNat one)
  let D : PTm n := one * (one * (Q * Q))
  have hD : Γ ⊢[PRAAx] le one D :=
    Common.one_le_mul one (one * (Q * Q)) (le_refl one)
      (Common.one_le_mul one (Q * Q) (le_refl one) (Common.one_le_mul Q Q hQ hQ))
  have hdiff_eq : Γ ⊢[PRAAx] ZT.eq num (ZT.ofNat (Q * monus (Q * Q * d) (k * k))) := by
    have heq := eq_add_of_le hb.andE₂.andE₁
    dsimp only [num]
    ipra_lc 𝔞 Q * natEq heq
  have hza : Γ ⊢[PRAAx] zabs num ≐ Q * monus (Q * Q * d) (k * k) :=
    (zabs_congr (ZT.toZ_eq hdiff_eq)).eqTrans (zabs_ofNat _)
  have h1 : Γ ⊢[PRAAx] le (monus (Q * Q * d) (k * k)) (two * d * Q) :=
    le_trans hb.andE₂.andE₂ (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two * (Q * d) ≐ two * d * Q)
      (mul_le_mul_left two hb.andE₁))
  have hle : Γ ⊢[PRAAx] le (zabs num * one) ((two * d) * D) :=
    le_congr ((Common.mul_one_right _).eqTrans hza).eqSymm
      (by dsimp only [D]; ipra_ring : Γ ⊢[PRAAx] Q * (two * d * Q) ≐ (two * d) * D)
      (mul_le_mul_left Q h1)
  exact (bounded_fraction_iff (two * d) hD (le_refl one) hrep_Qc).iffMpr hle

private theorem err_neg_bound {c Q d : PTm n}
    (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] rationalEq c (subtract (negative (natCode d)) (negative (multiply (genusSqrtApprox Q d) (genusSqrtApprox Q d))))) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) c)) (two * d) one := by
  let t : PTm n := multiply (natCode Q) (subtract (natCode d) (multiply (genusSqrtApprox Q d) (genusSqrtApprox Q d)))
  have hneg : Γ ⊢[PRAAx] rationalEq c
      (negative (subtract (natCode d) (multiply (genusSqrtApprox Q d) (genusSqrtApprox Q d)))) :=
    rationalEq_trans hc (rationalEq_of_eq (by
      unfold subtract
      exact (RationalAlgebra.negative_add _ _).eqSymm))
  have hb := err_pos_bound hQ hd (rationalEq_refl (subtract (natCode d) (multiply (genusSqrtApprox Q d) (genusSqrtApprox Q d))))
  have heq : Γ ⊢[PRAAx] rationalEq (multiply (natCode Q) c) (negative t) :=
    rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hneg)
      (rationalEq_of_eq (multiply_negative _ _))
  exact bound_congr ((embed_equal _ _ heq).eqTrans (embed_negative t)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative (embed t) (two * d) one (le_refl one) hb)

private theorem row_entry_r_bound {Q d : PTm n} (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (embed (genusSqrtApprox Q d)) (succ d) one := by
  let k := isqrt (Q * Q * d)
  have hrepr : Γ ⊢[PRAAx] represents (genusSqrtApprox Q d) (ZT.ofNat k) Q := nat_ratio_represents k Q hQ
  have hk_le : Γ ⊢[PRAAx] le k (Q * d) := (isqrt_bounds_ig (Q := Q) hd).andE₁
  have hle : Γ ⊢[PRAAx] le (zabs (ZT.ofNat k) * one) (succ d * Q) :=
    le_congr ((Common.mul_one_right _).eqTrans (zabs_ofNat k)).eqSymm (.eqRefl _)
      (le_trans hk_le (le_congr (mul_comm d Q) (.eqRefl _) (mul_le_mul_right Q (le_succ_self d))))
  exact (bounded_fraction_iff (succ d) hQ (le_refl one) hrepr).iffMpr hle

private theorem row_entry_one_bound {d : PTm n} :
    Γ ⊢[PRAAx] bounded (embed scalarOne) (succ d) one :=
  (bounded_fraction_iff (succ d) (le_refl one) (le_refl one) (natCode_represents one)).iffMpr
    (le_congr ((Common.mul_one_right _).eqTrans (zabs_ofNat one)).eqSymm (Common.mul_one_right _).eqSymm
      (Common.one_le_succ d))

private theorem row_entry_zero_bound {d : PTm n} :
    Γ ⊢[PRAAx] bounded (embed scalarZero) (succ d) one :=
  (bounded_fraction_iff (succ d) (le_refl one) (le_refl one) (natCode_represents zero)).iffMpr
    (le_congr ((Common.mul_one_right _).eqTrans (zabs_ofNat zero)).eqSymm (.eqRefl _) (zero_le _))

private theorem lt_four_mem {M : PRAModel} {x : M.V} {u : PTm 1}
    (hu : lt u (two * two) ∈ theory M x) :
    (u ≐ zero) ∈ theory M x ∨ (u ≐ one) ∈ theory M x ∨
    (u ≐ two) ∈ theory M x ∨ (u ≐ succ two) ∈ theory M x := by
  have hd : ((u ≐ zero) ⋎ (u ≐ one) ⋎ (u ≐ two) ⋎ (u ≐ succ two)) ∈ theory M x :=
    ipra_fact [hu] => lt_four_cases_ig hu
  rcases mem_or_iff.mp hd with h0 | h123
  · exact Or.inl h0
  · rcases mem_or_iff.mp h123 with h1 | h23
    · exact Or.inr (Or.inl h1)
    · rcases mem_or_iff.mp h23 with h2 | h3
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))

private theorem scaled_err_bound {M : PRAModel} {x : M.V} {A i j Q d : PTm 1}
    (hi : lt i (two * two) ∈ theory M x) (hj : lt j (two * two) ∈ theory M x)
    (h : bounded (embed (multiply (natCode Q) (cell A i j))) (two * d) one ∈ theory M x) :
    RationalArgmin.rationalLE (GaussianRationalL1.scalarAbs (cell (scaleMat (natCode Q) A (two * two) (two * two)) i j))
      (GaussianEuclideanDistanceName.fraction (two * d) one) ∈ theory M x := by
  ipra_derive [hi, hj, h]
  have heq : _ ⊢[PRAAx] cell (scaleMat (natCode Q) A (two * two) (two * two)) i j ≐ multiply (natCode Q) (cell A i j) :=
    scaleMat_at (natCode Q) A (two * two) (two * two) i j hi hj
  exact (bounded_abs_iff _ _ (le_refl one)).iffMp
    (bound_congr (embed_congr heq).eqSymm (.eqRefl _) (.eqRefl _) h)

private theorem to_cell_abs {M : PRAModel} {x : M.V} {c v K : PTm 1}
    (hc : rationalEq c v ∈ theory M x) (hb : bounded (embed v) K one ∈ theory M x) :
    RationalArgmin.rationalLE (GaussianRationalL1.scalarAbs c)
      (GaussianEuclideanDistanceName.fraction K one) ∈ theory M x := by
  ipra_derive [hc, hb]
  exact (bounded_abs_iff _ _ (le_refl one)).iffMp
    (bound_congr (embed_equal _ _ hc).eqSymm (.eqRefl _) (.eqRefl _) hb)

/-- Unrounded `SampleBounds` for `imaginaryGenusTraceOrder d` with row bound `succ d` and
error bound `two * d` at every `Q ≥ 1, d ≥ 1`. -/
theorem imaginaryGenus_sampleBounds {M : PRAModel} {x : M.V} {Q d : PTm 1}
    (hQ : le one Q ∈ theory M x) (hd : le one d ∈ theory M x) :
    SampleBounds M x (imaginaryGenusTraceOrder d).E (two * two)
      (genusRealRow Q d) (genusImagRow Q d) Q (succ d) (two * d) := by
  let L := imaginaryGenusTraceOrder d
  let R := genusRealRow Q d
  let S := genusImagRow Q d
  let r := genusSqrtApprox Q d
  have br : bounded (embed r) (succ d) one ∈ theory M x :=
    ipra_fact [hQ, hd] => row_entry_r_bound hQ hd
  have bnr : bounded (embed (negative r)) (succ d) one ∈ theory M x :=
    ipra_fact [br] => bound_congr (embed_negative r).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative (embed r) (succ d) one (le_refl one) br)
  have b1 : bounded (embed scalarOne) (succ d) one ∈ theory M x :=
    of_derivation .nil row_entry_one_bound
  have b0 : bounded (embed scalarZero) (succ d) one ∈ theory M x :=
    of_derivation .nil row_entry_zero_bound
  have ez : ∀ {c : PTm 1}, rationalEq c scalarZero ∈ theory M x →
      bounded (embed (multiply (natCode Q) c)) (two * d) one ∈ theory M x :=
    fun hc => ipra_fact [hc] => cell_bounded_of_zero hc
  have ep : ∀ {c : PTm 1}, rationalEq c (subtract (natCode d) (multiply r r)) ∈ theory M x →
      bounded (embed (multiply (natCode Q) c)) (two * d) one ∈ theory M x :=
    fun hc => ipra_fact [hQ, hd, hc] => err_pos_bound hQ hd hc
  have en : ∀ {c : PTm 1}, rationalEq c (subtract (negative (natCode d)) (negative (multiply r r))) ∈ theory M x →
      bounded (embed (multiply (natCode Q) c)) (two * d) one ∈ theory M x :=
    fun hc => ipra_fact [hQ, hd, hc] => err_neg_bound hQ hd hc
  have hreal_bound : entries R one (two * two) (succ d) ∈ theory M x := by
    refine entries_of_cells fun i j hi hj => ?_
    have hi0 : (i ≐ zero) ∈ theory M x := ipra_fact [hi] => Order.eq_zero_of_lt_one hi
    have hshift : ∀ {u v : PTm 1}, (j ≐ u) ∈ theory M x →
        rationalEq (cell R zero u) v ∈ theory M x → rationalEq (cell R i j) v ∈ theory M x :=
      fun hju hv => ipra_fact [hi0, hju, hv] =>
        rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl R) hi0 hju)) hv
    rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
    · exact to_cell_abs (hshift hj0 (of_derivation .nil (genusRealRow_0 Q d))) b1
    · exact to_cell_abs (hshift hj1 (of_derivation .nil (genusRealRow_1 Q d))) b0
    · exact to_cell_abs (hshift hj2 (of_derivation .nil (genusRealRow_2 Q d))) b0
    · exact to_cell_abs (hshift hj3 (of_derivation .nil (genusRealRow_3 Q d))) bnr
  have himag_bound : entries S one (two * two) (succ d) ∈ theory M x := by
    refine entries_of_cells fun i j hi hj => ?_
    have hi0 : (i ≐ zero) ∈ theory M x := ipra_fact [hi] => Order.eq_zero_of_lt_one hi
    have hshift : ∀ {u v : PTm 1}, (j ≐ u) ∈ theory M x →
        rationalEq (cell S zero u) v ∈ theory M x → rationalEq (cell S i j) v ∈ theory M x :=
      fun hju hv => ipra_fact [hi0, hju, hv] =>
        rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl S) hi0 hju)) hv
    rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
    · exact to_cell_abs (hshift hj0 (of_derivation .nil (genusImagRow_0 Q d))) b0
    · exact to_cell_abs (hshift hj1 (of_derivation .nil (genusImagRow_1 Q d))) br
    · exact to_cell_abs (hshift hj2 (of_derivation .nil (genusImagRow_2 Q d))) b1
    · exact to_cell_abs (hshift hj3 (of_derivation .nil (genusImagRow_3 Q d))) b0
  have hcell_eq : ∀ {A i j i' j' : PTm 1}, (i ≐ i') ∈ theory M x → (j ≐ j') ∈ theory M x →
      ∀ {v : PTm 1}, rationalEq (cell A i' j') v ∈ theory M x → rationalEq (cell A i j) v ∈ theory M x :=
    fun {A _ _ _ _} h1 h2 {_} hv => ipra_fact [h1, h2, hv] =>
      rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl A) h1 h2)) hv
  have hr_err : entries (scaleMat (natCode Q) (realError L.E (two * two) R S) (two * two) (two * two))
      (two * two) (two * two) (two * d) ∈ theory M x := by
    refine entries_of_cells fun i j hi hj => scaled_err_bound hi hj ?_
    rcases lt_four_mem hi with hi0 | hi1 | hi2 | hi3
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi0 hj0 ?_)
        ipra_derive [hd]
        exact realErr_zero idx0_lt4 idx0_lt4 (atPoint_0 Q d) (atPoint_0 Q d)
          (prodVal_fst (genus_e0_mul hd _) (dot_std_eq idx0_lt4 (genusRealRow_0 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _)
            (rationalEq_trans (qmul_fst_00 scalarOne scalarOne) (rationalEq_multiply_one_right scalarOne)))
      · refine ez (hcell_eq hi0 hj1 ?_)
        ipra_derive [hd]
        exact realErr_zero idx0_lt4 idx1_lt4 (atPoint_0 Q d) (atPoint_1 Q d)
          (prodVal_fst (genus_e0_mul hd _) (dot_std_eq idx1_lt4 (genusRealRow_1 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_z0 scalarOne r))
      · refine ez (hcell_eq hi0 hj2 ?_)
        ipra_derive [hd]
        exact realErr_zero idx0_lt4 idx2_lt4 (atPoint_0 Q d) (atPoint_2 Q d)
          (prodVal_fst (genus_e0_mul hd _) (dot_std_eq idx2_lt4 (genusRealRow_2 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_z0 scalarOne scalarOne))
      · refine ez (hcell_eq hi0 hj3 ?_)
        ipra_derive [hd]
        exact realErr_zero idx0_lt4 idx3_lt4 (atPoint_0 Q d) (atPoint_3 Q d)
          (prodVal_fst (genus_e0_mul hd _) (dot_std_eq idx3_lt4 (genusRealRow_3 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _)
            (rationalEq_trans (qmul_fst_00 scalarOne (negative r)) (rationalEq_multiply_one_left (negative r))))
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi1 hj0 ?_)
        ipra_derive [hd]
        exact realErr_zero idx1_lt4 idx0_lt4 (atPoint_1 Q d) (atPoint_0 Q d)
          (prodVal_fst (genus_mul_e0 hd _) (dot_std_eq idx1_lt4 (genusRealRow_1 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_0z scalarOne r))
      · refine en (hcell_eq hi1 hj1 ?_)
        ipra_derive []
        exact rationalEq_trans (rationalEq_of_eq (real_cell L.E idx1_lt4 idx1_lt4 (atPoint_1 Q d) (atPoint_1 Q d)))
          (RationalDivision.rationalEq_subtract_congr
            (prodVal_fst (genus_e1_e1 d) (rationalEq_trans dot_neg_ig (rationalEq_negative_congr
              (rationalEq_trans dot_scale_ig (rationalEq_trans
                (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx0_lt4 (genusRealRow_0 Q d)))
                (rationalEq_multiply_one_right (natCode d)))))))
            (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_im r r)))
      · refine ez (hcell_eq hi1 hj2 ?_)
        ipra_derive []
        exact realErr_zero idx1_lt4 idx2_lt4 (atPoint_1 Q d) (atPoint_2 Q d)
          (prodVal_fst (genus_e1_e2 d) (dot_std_eq idx3_lt4 (genusRealRow_3 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _)
            (rationalEq_trans (qmul_fst_im r scalarOne) (rationalEq_negative_congr (rationalEq_multiply_one_right r))))
      · refine ez (hcell_eq hi1 hj3 ?_)
        ipra_derive []
        exact realErr_zero idx1_lt4 idx3_lt4 (atPoint_1 Q d) (atPoint_3 Q d)
          (prodVal_fst (genus_e1_e3 d) (rationalEq_trans dot_neg_ig (rationalEq_trans
            (rationalEq_negative_congr (rationalEq_trans dot_scale_ig (rationalEq_trans
              (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx2_lt4 (genusRealRow_2 Q d)))
              (mul_zero_r_ratEq (natCode d)))))
            neg_zero_ratEq)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_0z (negative r) r))
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi2 hj0 ?_)
        ipra_derive [hd]
        exact realErr_zero idx2_lt4 idx0_lt4 (atPoint_2 Q d) (atPoint_0 Q d)
          (prodVal_fst (genus_mul_e0 hd _) (dot_std_eq idx2_lt4 (genusRealRow_2 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_0z scalarOne scalarOne))
      · refine ez (hcell_eq hi2 hj1 ?_)
        ipra_derive [hd]
        exact realErr_zero idx2_lt4 idx1_lt4 (atPoint_2 Q d) (atPoint_1 Q d)
          (prodVal_fst (matEq_trans (genus_comm_mul hd _ _) (genus_e1_e2 d))
            (dot_std_eq idx3_lt4 (genusRealRow_3 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _)
            (rationalEq_trans (qmul_fst_im scalarOne r) (rationalEq_negative_congr (rationalEq_multiply_one_left r))))
      · refine ez (hcell_eq hi2 hj2 ?_)
        ipra_derive []
        exact realErr_zero idx2_lt4 idx2_lt4 (atPoint_2 Q d) (atPoint_2 Q d)
          (prodVal_fst (genus_e2_sq d) (rationalEq_trans dot_neg_ig (rationalEq_negative_congr
            (dot_std_eq idx0_lt4 (genusRealRow_0 Q d)))))
          (rationalEq_trans (qmul_fst_eq _ _ _ _)
            (rationalEq_trans (qmul_fst_im scalarOne scalarOne) (rationalEq_negative_congr (rationalEq_multiply_one_right scalarOne))))
      · refine ez (hcell_eq hi2 hj3 ?_)
        ipra_derive []
        exact realErr_zero idx2_lt4 idx3_lt4 (atPoint_2 Q d) (atPoint_3 Q d)
          (prodVal_fst (genus_e2_e3 d) (rationalEq_trans dot_neg_ig (rationalEq_trans
            (rationalEq_negative_congr (dot_std_eq idx1_lt4 (genusRealRow_1 Q d))) neg_zero_ratEq)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_0z (negative r) scalarOne))
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi3 hj0 ?_)
        ipra_derive [hd]
        exact realErr_zero idx3_lt4 idx0_lt4 (atPoint_3 Q d) (atPoint_0 Q d)
          (prodVal_fst (genus_mul_e0 hd _) (dot_std_eq idx3_lt4 (genusRealRow_3 Q d)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _)
            (rationalEq_trans (qmul_fst_00 (negative r) scalarOne) (rationalEq_multiply_one_right (negative r))))
      · refine ez (hcell_eq hi3 hj1 ?_)
        ipra_derive [hd]
        exact realErr_zero idx3_lt4 idx1_lt4 (atPoint_3 Q d) (atPoint_1 Q d)
          (prodVal_fst (matEq_trans (genus_comm_mul hd _ _) (genus_e1_e3 d))
            (rationalEq_trans dot_neg_ig (rationalEq_trans
              (rationalEq_negative_congr (rationalEq_trans dot_scale_ig (rationalEq_trans
                (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx2_lt4 (genusRealRow_2 Q d)))
                (mul_zero_r_ratEq (natCode d)))))
              neg_zero_ratEq)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_z0 (negative r) r))
      · refine ez (hcell_eq hi3 hj2 ?_)
        ipra_derive [hd]
        exact realErr_zero idx3_lt4 idx2_lt4 (atPoint_3 Q d) (atPoint_2 Q d)
          (prodVal_fst (matEq_trans (genus_comm_mul hd _ _) (genus_e2_e3 d))
            (rationalEq_trans dot_neg_ig (rationalEq_trans
              (rationalEq_negative_congr (dot_std_eq idx1_lt4 (genusRealRow_1 Q d))) neg_zero_ratEq)))
          (rationalEq_trans (qmul_fst_eq _ _ _ _) (qmul_fst_z0 (negative r) scalarOne))
      · refine ep (hcell_eq hi3 hj3 ?_)
        ipra_derive []
        exact rationalEq_trans (rationalEq_of_eq (real_cell L.E idx3_lt4 idx3_lt4 (atPoint_3 Q d) (atPoint_3 Q d)))
          (RationalDivision.rationalEq_subtract_congr
            (prodVal_fst (genus_e3_sq d) (rationalEq_trans dot_scale_ig (rationalEq_trans
              (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx0_lt4 (genusRealRow_0 Q d)))
              (rationalEq_multiply_one_right (natCode d)))))
            (rationalEq_trans (qmul_fst_eq _ _ _ _)
              (rationalEq_trans (qmul_fst_00 (negative r) (negative r)) (neg_mul_neg_ratEq r r))))
  have hi_err : entries (scaleMat (natCode Q) (imagError L.E (two * two) R S) (two * two) (two * two))
      (two * two) (two * two) (two * d) ∈ theory M x := by
    refine entries_of_cells fun i j hi hj => scaled_err_bound hi hj ?_
    rcases lt_four_mem hi with hi0 | hi1 | hi2 | hi3
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi0 hj0 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx0_lt4 idx0_lt4 (atPoint_0 Q d) (atPoint_0 Q d)
          (prodVal_snd (genus_e0_mul hd _) (dot_std_eq idx0_lt4 (genusImagRow_0 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00 scalarOne scalarOne))
      · refine ez (hcell_eq hi0 hj1 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx0_lt4 idx1_lt4 (atPoint_0 Q d) (atPoint_1 Q d)
          (prodVal_snd (genus_e0_mul hd _) (dot_std_eq idx1_lt4 (genusImagRow_1 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _)
            (rationalEq_trans (qmul_snd_l scalarOne r) (rationalEq_multiply_one_left r)))
      · refine ez (hcell_eq hi0 hj2 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx0_lt4 idx2_lt4 (atPoint_0 Q d) (atPoint_2 Q d)
          (prodVal_snd (genus_e0_mul hd _) (dot_std_eq idx2_lt4 (genusImagRow_2 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _)
            (rationalEq_trans (qmul_snd_l scalarOne scalarOne) (rationalEq_multiply_one_right scalarOne)))
      · refine ez (hcell_eq hi0 hj3 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx0_lt4 idx3_lt4 (atPoint_0 Q d) (atPoint_3 Q d)
          (prodVal_snd (genus_e0_mul hd _) (dot_std_eq idx3_lt4 (genusImagRow_3 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00 scalarOne (negative r)))
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi1 hj0 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx1_lt4 idx0_lt4 (atPoint_1 Q d) (atPoint_0 Q d)
          (prodVal_snd (genus_mul_e0 hd _) (dot_std_eq idx1_lt4 (genusImagRow_1 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _)
            (rationalEq_trans (qmul_snd_r r scalarOne) (rationalEq_multiply_one_right r)))
      · refine ez (hcell_eq hi1 hj1 ?_)
        ipra_derive []
        exact imagErr_zero idx1_lt4 idx1_lt4 (atPoint_1 Q d) (atPoint_1 Q d)
          (prodVal_snd (genus_e1_e1 d) (rationalEq_trans dot_neg_ig (rationalEq_trans
            (rationalEq_negative_congr (rationalEq_trans dot_scale_ig (rationalEq_trans
              (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx0_lt4 (genusImagRow_0 Q d)))
              (mul_zero_r_ratEq (natCode d)))))
            neg_zero_ratEq)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00' r r))
      · refine ez (hcell_eq hi1 hj2 ?_)
        ipra_derive []
        exact imagErr_zero idx1_lt4 idx2_lt4 (atPoint_1 Q d) (atPoint_2 Q d)
          (prodVal_snd (genus_e1_e2 d) (dot_std_eq idx3_lt4 (genusImagRow_3 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00' scalarOne r))
      · refine en (hcell_eq hi1 hj3 ?_)
        ipra_derive []
        exact rationalEq_trans (rationalEq_of_eq (imag_cell L.E idx1_lt4 idx3_lt4 (atPoint_1 Q d) (atPoint_3 Q d)))
          (RationalDivision.rationalEq_subtract_congr
            (prodVal_snd (genus_e1_e3 d) (rationalEq_trans dot_neg_ig (rationalEq_negative_congr
              (rationalEq_trans dot_scale_ig (rationalEq_trans
                (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx2_lt4 (genusImagRow_2 Q d)))
                (rationalEq_multiply_one_right (natCode d)))))))
            (rationalEq_trans (qmul_snd_eq _ _ _ _)
              (rationalEq_trans (qmul_snd_r r (negative r)) (rationalEq_of_eq (multiply_negative r r)))))
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi2 hj0 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx2_lt4 idx0_lt4 (atPoint_2 Q d) (atPoint_0 Q d)
          (prodVal_snd (genus_mul_e0 hd _) (dot_std_eq idx2_lt4 (genusImagRow_2 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _)
            (rationalEq_trans (qmul_snd_r scalarOne scalarOne) (rationalEq_multiply_one_right scalarOne)))
      · refine ez (hcell_eq hi2 hj1 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx2_lt4 idx1_lt4 (atPoint_2 Q d) (atPoint_1 Q d)
          (prodVal_snd (matEq_trans (genus_comm_mul hd _ _) (genus_e1_e2 d))
            (dot_std_eq idx3_lt4 (genusImagRow_3 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00' r scalarOne))
      · refine ez (hcell_eq hi2 hj2 ?_)
        ipra_derive []
        exact imagErr_zero idx2_lt4 idx2_lt4 (atPoint_2 Q d) (atPoint_2 Q d)
          (prodVal_snd (genus_e2_sq d) (rationalEq_trans dot_neg_ig (rationalEq_trans
            (rationalEq_negative_congr (dot_std_eq idx0_lt4 (genusImagRow_0 Q d))) neg_zero_ratEq)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00' scalarOne scalarOne))
      · refine ez (hcell_eq hi2 hj3 ?_)
        ipra_derive []
        exact imagErr_zero idx2_lt4 idx3_lt4 (atPoint_2 Q d) (atPoint_3 Q d)
          (prodVal_snd (genus_e2_e3 d) (rationalEq_trans dot_neg_ig (rationalEq_negative_congr
            (dot_std_eq idx1_lt4 (genusImagRow_1 Q d)))))
          (rationalEq_trans (qmul_snd_eq _ _ _ _)
            (rationalEq_trans (qmul_snd_r scalarOne (negative r)) (rationalEq_multiply_one_left (negative r))))
    · rcases lt_four_mem hj with hj0 | hj1 | hj2 | hj3
      · refine ez (hcell_eq hi3 hj0 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx3_lt4 idx0_lt4 (atPoint_3 Q d) (atPoint_0 Q d)
          (prodVal_snd (genus_mul_e0 hd _) (dot_std_eq idx3_lt4 (genusImagRow_3 Q d)))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00 (negative r) scalarOne))
      · refine en (hcell_eq hi3 hj1 ?_)
        ipra_derive [hd]
        exact rationalEq_trans (rationalEq_of_eq (imag_cell L.E idx3_lt4 idx1_lt4 (atPoint_3 Q d) (atPoint_1 Q d)))
          (RationalDivision.rationalEq_subtract_congr
            (prodVal_snd (matEq_trans (genus_comm_mul hd _ _) (genus_e1_e3 d))
              (rationalEq_trans dot_neg_ig (rationalEq_negative_congr
                (rationalEq_trans dot_scale_ig (rationalEq_trans
                  (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx2_lt4 (genusImagRow_2 Q d)))
                  (rationalEq_multiply_one_right (natCode d)))))))
            (rationalEq_trans (qmul_snd_eq _ _ _ _)
              (rationalEq_trans (qmul_snd_l (negative r) r) (neg_mul_left_ratEq r r))))
      · refine ez (hcell_eq hi3 hj2 ?_)
        ipra_derive [hd]
        exact imagErr_zero idx3_lt4 idx2_lt4 (atPoint_3 Q d) (atPoint_2 Q d)
          (prodVal_snd (matEq_trans (genus_comm_mul hd _ _) (genus_e2_e3 d))
            (rationalEq_trans dot_neg_ig (rationalEq_negative_congr
              (dot_std_eq idx1_lt4 (genusImagRow_1 Q d)))))
          (rationalEq_trans (qmul_snd_eq _ _ _ _)
            (rationalEq_trans (qmul_snd_l (negative r) scalarOne) (rationalEq_multiply_one_right (negative r))))
      · refine ez (hcell_eq hi3 hj3 ?_)
        ipra_derive []
        exact imagErr_zero idx3_lt4 idx3_lt4 (atPoint_3 Q d) (atPoint_3 Q d)
          (prodVal_snd (genus_e3_sq d) (rationalEq_trans dot_scale_ig (rationalEq_trans
            (rationalEq_multiply_congr (rationalEq_refl _) (dot_std_eq idx0_lt4 (genusImagRow_0 Q d)))
            (mul_zero_r_ratEq (natCode d)))))
          (rationalEq_trans (qmul_snd_eq _ _ _ _) (qmul_snd_00 (negative r) (negative r)))
  exact ⟨hreal_bound, himag_bound, hr_err, hi_err⟩

end SampleBoundsSection

-- ============================================================================
-- Section 2: `genusBaseRow` and `imaginaryGenus_maximalCyclicQuotient_card_eq`
-- ============================================================================

section CyclicIndexSection

/-- Base row `(1 / p.denom) • stdRow two zero` matching `(genusRealRow Q d * p.basisMap) * K`. -/
def genusBaseRow (d : PTm 1) : PTm 1 :=
  scaleMat (reciprocal (natCode (imaginaryGenusOrderProgram d).denom)) (stdRow two zero) one two

private theorem genusBaseRow_live_aux {M : PRAModel} {x : M.V} (s d : PTm 1)
    (hden : le one s ∈ theory M x) :
    let q := pureQuadraticOrderProgram d
    neg (matEq (matMul (scaleMat (reciprocal (natCode s)) (stdRow two zero) one two) q.e one two one)
      (zeroMat one one) one one) ∈ theory M x := by
  intro q
  ipra_derive [hden]
  refine .impI ?_
  let Δ : List (Fm PTm 1) := [matEq (matMul (scaleMat (reciprocal (natCode s)) (stdRow two zero) one two) q.e one two one)
      (zeroMat one one) one one, le one s]
  have hz : Δ ⊢[PRAAx] lt (zero : PTm 1) one := le_refl one
  have hnz_den : Δ ⊢[PRAAx] RationalPrimeValuation.nonzero (natCode s) :=
    nat_nonzero s hden.wk
  have hnz_rec : Δ ⊢[PRAAx] RationalPrimeValuation.nonzero (reciprocal (natCode s)) :=
    RationalPrimeValuation.nonzero_right
      (nonzero_of_rationalEq scalar_one_nonzero (rationalEq_of_eq (multiply_reciprocal_right _ hnz_den)))
  have hdot : Δ ⊢[PRAAx] rationalEq (cell (matMul (stdRow two zero) q.e one two one) zero zero) scalarOne :=
    rationalEq_trans (rationalEq_symm (standard_dot (stdRow two zero) low))
      (rationalEq_of_eq (stdRow_diag two zero low))
  have hcell : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (scaleMat (reciprocal (natCode s)) (stdRow two zero) one two) q.e one two one) zero zero)
      (reciprocal (natCode s)) :=
    rationalEq_trans
      (matEq_at (scaleMat_mul_right (reciprocal (natCode s)) (stdRow two zero) q.e one two one) hz hz)
      (rationalEq_trans
        (rationalEq_of_eq (scaleMat_at (reciprocal (natCode s))
          (matMul (stdRow two zero) q.e one two one) one one zero zero hz hz))
        (rationalEq_trans
          (rationalEq_multiply_congr (rationalEq_refl _) hdot)
          (rationalEq_multiply_one_right _)))
  have hzero : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (scaleMat (reciprocal (natCode s)) (stdRow two zero) one two) q.e one two one) zero zero)
      scalarZero :=
    rationalEq_trans (matEq_at Prf.hyp0 hz hz) (rationalEq_of_eq (zeroMat_at one one zero zero hz hz))
  exact not_nonzero_of_rationalEq_zero (rationalEq_trans (rationalEq_symm hcell) hzero) hnz_rec

theorem genusBaseRow_live {M : PRAModel} {x : M.V} (d : PTm 1) :
    let q := pureQuadraticOrderProgram d
    neg (matEq (matMul (genusBaseRow d) q.e one two one) (zeroMat one one) one one) ∈ theory M x :=
  genusBaseRow_live_aux (imaginaryGenusOrderProgram d).denom d
    (of_derivation .nil (RationalIntegralRepresentation.classDenominator_pos _ _))

private theorem scaleMat_zeroMat_ig {k : ℕ} {Δ : List (Fm PTm k)} (s R C : PTm k) :
    Δ ⊢[PRAAx] matEq (scaleMat s (zeroMat R C) R C) (zeroMat R C) R C := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq,
    RationalMatrixScaling.subst_scaleMat, RationalBlockTriangular.subst_zeroMat]
  ipra_scope [i, j] _ Θ
  exact rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
    ((multiply_congr (.eqRefl _) (zeroMat_at _ _ _ _ hi hj)).eqTrans
      ((multiply_zero_right _).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)))

private theorem matNeg_zeroMat_ig {k : ℕ} {Δ : List (Fm PTm k)} (R C : PTm k) :
    Δ ⊢[PRAAx] matEq (matNeg (zeroMat R C) R C) (zeroMat R C) R C := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq,
    RationalBlockTriangular.subst_matNeg, RationalBlockTriangular.subst_zeroMat]
  ipra_scope [i, j] _ Θ
  exact rationalEq_of_eq ((matNeg_at _ _ _ _ _ hi hj).eqTrans
    ((negative_congr (zeroMat_at _ _ _ _ hi hj)).eqTrans
      (neg_zero_eq.eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)))

private theorem stdRow_mul_inclusion_zero {k : ℕ} {Δ : List (Fm PTm k)} :
    Δ ⊢[PRAAx] matEq (matMul (stdRow (two * two) zero) (inclusion two two) one (two * two) two)
      (stdRow two zero) one two := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matMul,
    RationalLatticeBox.subst_stdRow, subst_inclusion]
  ipra_scope [i, j] _ Θ
  have hi0 : Θ ⊢[PRAAx] i ≐ zero := Order.eq_zero_of_lt_one hi
  have hinc := RationalFirstBlock.block_standard (Γ := Θ) (n := two) (h := two) (d := two * two)
    (s := zero) (k := j) (by ipra_le!) (.eqRefl _) hj
  have hstep : Θ ⊢[PRAAx] rationalEq
      (cell (matMul (stdRow (two * two) zero) (inclusion two two) one (two * two) two) zero j)
      (cell (stdRow (two * two) zero) zero (zero * two + j)) :=
    rationalEq_trans
      (rationalEq_of_eq (colOfMat_at _ j one zero idx0_lt1).eqSymm)
      (rationalEq_trans
        (matEq_at (matMul_stdCol (matMul (stdRow (two * two) zero) (inclusion two two) one (two * two) two) one two j hj) idx0_lt1 idx0_lt1 |> rationalEq_symm)
        (rationalEq_trans
          (matEq_at (matEq_trans (matMul_assoc _ (inclusion two two) (stdCol two j) one (two * two) two one)
            (matMul_congr_right _ one (two * two) one hinc)) idx0_lt1 idx0_lt1)
          (rationalEq_symm (standard_dot _ (Order.mul_add_lt_mul (low : Θ ⊢[PRAAx] lt zero two) hj)))))
  have h0j : Θ ⊢[PRAAx] (zero : PTm (k + 2)) * two + j ≐ j := by ipra_ring
  refine rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) hi0 (.eqRefl j))) ?_
  refine rationalEq_trans hstep ?_
  refine rationalEq_trans ?_ (rationalEq_of_eq (cell_congr (.eqRefl _) hi0.eqSymm (.eqRefl j)))
  refine rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl _) h0j).eqTrans ?_)
  ipra_rcases lt_two_cases_ig hj as hj0 | hj1 with [hj]
  · exact (cell_congr (.eqRefl _) (.eqRefl _) hj0).eqTrans
      ((stdRow_diag (two * two) zero idx0_lt4).eqTrans
        ((stdRow_diag two zero low).eqSymm.eqTrans (cell_congr (.eqRefl _) (.eqRefl _) hj0.eqSymm)))
  · exact (cell_congr (.eqRefl _) (.eqRefl _) hj1).eqTrans
      ((stdRow_off (two * two) zero one idx0_lt4 idx1_lt4 (Order.ne_symm ne_01)).eqTrans
        ((stdRow_off two zero one low high (Order.ne_symm ne_01)).eqSymm.eqTrans (cell_congr (.eqRefl _) (.eqRefl _) hj1.eqSymm)))

private theorem stdRow_mul_inclusion_three {k : ℕ} {Δ : List (Fm PTm k)} :
    Δ ⊢[PRAAx] matEq (matMul (stdRow (two * two) (succ two)) (inclusion two two) one (two * two) two)
      (zeroMat one two) one two := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_matMul,
    RationalLatticeBox.subst_stdRow, RationalBlockTriangular.subst_zeroMat, subst_inclusion]
  ipra_scope [i, j] _ Θ
  have hi0 : Θ ⊢[PRAAx] i ≐ zero := Order.eq_zero_of_lt_one hi
  have hinc := RationalFirstBlock.block_standard (Γ := Θ) (n := two) (h := two) (d := two * two)
    (s := zero) (k := j) (by ipra_le!) (.eqRefl _) hj
  have hstep : Θ ⊢[PRAAx] rationalEq
      (cell (matMul (stdRow (two * two) (succ two)) (inclusion two two) one (two * two) two) zero j)
      (cell (stdRow (two * two) (succ two)) zero (zero * two + j)) :=
    rationalEq_trans
      (rationalEq_of_eq (colOfMat_at _ j one zero idx0_lt1).eqSymm)
      (rationalEq_trans
        (matEq_at (matMul_stdCol (matMul (stdRow (two * two) (succ two)) (inclusion two two) one (two * two) two) one two j hj) idx0_lt1 idx0_lt1 |> rationalEq_symm)
        (rationalEq_trans
          (matEq_at (matEq_trans (matMul_assoc _ (inclusion two two) (stdCol two j) one (two * two) two one)
            (matMul_congr_right _ one (two * two) one hinc)) idx0_lt1 idx0_lt1)
          (rationalEq_symm (standard_dot _ (Order.mul_add_lt_mul (low : Θ ⊢[PRAAx] lt zero two) hj)))))
  have h0j : Θ ⊢[PRAAx] (zero : PTm (k + 2)) * two + j ≐ j := by ipra_ring
  refine rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) hi0 (.eqRefl j))) ?_
  refine rationalEq_trans hstep ?_
  refine rationalEq_trans ?_ (rationalEq_of_eq (cell_congr (.eqRefl _) hi0.eqSymm (.eqRefl j)))
  refine rationalEq_of_eq ((cell_congr (.eqRefl _) (.eqRefl _) h0j).eqTrans ?_)
  ipra_rcases lt_two_cases_ig hj as hj0 | hj1 with [hj]
  · exact (cell_congr (.eqRefl _) (.eqRefl _) hj0).eqTrans
      ((stdRow_off (two * two) (succ two) zero idx3_lt4 idx0_lt4 ne_03).eqTrans
        (zeroMat_at one two zero j idx0_lt1 hj).eqSymm)
  · exact (cell_congr (.eqRefl _) (.eqRefl _) hj1).eqTrans
      ((stdRow_off (two * two) (succ two) one idx3_lt4 idx1_lt4 ne_13).eqTrans
        (zeroMat_at one two zero j idx0_lt1 hj).eqSymm)

theorem genusRealRow_mul_inclusion {k : ℕ} {Δ : List (Fm PTm k)} (Q d : PTm k) :
    Δ ⊢[PRAAx] matEq (matMul (genusRealRow Q d) (inclusion two two) one (two * two) two)
      (stdRow two zero) one two := by
  unfold genusRealRow
  let r : PTm k := genusSqrtApprox Q d
  let e0 : PTm k := stdRow (two * two) zero
  let e3 : PTm k := stdRow (two * two) (succ two)
  let I : PTm k := inclusion two two
  have h1 := matMul_sub_left (Γ := Δ) e0 (scaleMat r e3 one (two * two)) I one (two * two) two
  have h2 := matEq_trans (scaleMat_mul_right (Γ := Δ) r e3 I one (two * two) two)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl r) (stdRow_mul_inclusion_three (Δ := Δ)))
      (scaleMat_zeroMat_ig (Δ := Δ) r one two))
  have h3 := matSub_congr_matEq (Γ := Δ) (stdRow_mul_inclusion_zero (Δ := Δ)) h2
  have h4 := matAdd_congr_matEq (Γ := Δ) (matEq_refl (stdRow two zero) one two) (matNeg_zeroMat_ig (Δ := Δ) one two)
  exact matEq_trans h1 (matEq_trans h3 (matEq_trans h4 (matAdd_zero_right (stdRow two zero) one two)))

private theorem inst2_shift_ig (t a : PTm 1) :
    inst2 (Syn.shift t) a (var 0) = t := by
  change Syn.subst ![a, var 0] (Syn.shift t) = t
  rw [Syn.subst_shift]
  have h : (fun i : Fin 1 => (![a, var 0] : Fin 2 → PTm 1) i.succ) = var := by
    funext i; fin_cases i; rfl
  rw [h, Syn.subst_id]

private theorem genus_base_row_test {M : PRAModel} {x : M.V} (Q d : PTm 1)
    (ord_p : orderData (imaginaryGenusOrderProgram d).E (imaginaryGenusOrderProgram d).e
      (imaginaryGenusOrderProgram d).d (imaginaryGenusOrderProgram d).D ∈ theory M x)
    (hQ : le one Q ∈ theory M x) (hd1 : le one d ∈ theory M x) (k : PTm 1) :
    let p := imaginaryGenusOrderProgram d
    RationalIntegralRepresentation.GaussianRowTest M x p.enlarged
      (inst2 (Syn.shift (p.roundAt Q (genusRealRow Q d))) k (var 0))
      (inst2 (Syn.shift (p.roundAt Q (genusImagRow Q d))) k (var 0))
      Q (p.sampleSize (succ d) * Q) (Q * p.sampleCost (succ d) (two * d)) := by
  intro p
  rw [inst2_shift_ig, inst2_shift_ig]
  exact (OrderProgram.sample_test (p := p) ord_p hQ (imaginaryGenus_sampleBounds hQ hd1)).test

/-- Abstract-`Q` trace-error helper so `PeakPlan.choose` AST is never traversed during elaboration. -/
private theorem genus_base_row_trace_error {M : PRAModel} {x : M.V} (Q d : PTm 1)
    (ord_p : orderData (imaginaryGenusOrderProgram d).E (imaginaryGenusOrderProgram d).e
      (imaginaryGenusOrderProgram d).d (imaginaryGenusOrderProgram d).D ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let S' := RationalIntegralRepresentation.transportMatrix p p (quadraticBlockInvolution two)
    let K := RationalCosetCode.factorMatrix p.basis (inclusion two two) p.d two
    let H := p.d * (one * succ (RationalEntryHeight.height K p.d two))
    let U : PTm 2 := Syn.shift (p.roundAt Q (genusRealRow Q d))
    let V : PTm 2 := Syn.shift (p.roundAt Q (genusImagRow Q d))
    let G := (PlaceRows.orbit U V S' p.d).matrix p.d one
    entries (matSub (scaleMat (natCode Q) (genusBaseRow d) one two)
      (matMul (evenPrefix G p.d one) K one p.d two) one two) one two H ∈ theory M x := by
  intro p S' K H U V G
  have dim2 : (p.d ≐ two * (two * one)) ∈ theory M x :=
    of_derivation .nil (by ipra_ring : ([] : List (Fm PTm 1)) ⊢[PRAAx] two * two ≐ two * (two * one))
  have hinstU : inst2 U zero (var 0) = p.roundAt Q (genusRealRow Q d) :=
    inst2_shift_ig _ _
  have hpref : matEq (evenPrefix G p.d one) (p.roundAt Q (genusRealRow Q d)) one p.d ∈ theory M x := by
    have hst := (PlaceRows.orbit U V S' p.d).matrix_stacked (M := M) (x := x) dim2
    have hfirst := hst.orbit_first dim2 (of_derivation .nil Common.one_le_two) (of_derivation .nil idx0_lt1)
    rw [hinstU] at hfirst
    ipra_derive [hfirst]
    exact matEq_trans hfirst
      (matEq_trans (matAdd_congr_matEq (prefix_zero G p.d) (matEq_refl _ one p.d))
        (matAdd_zero_left _ one p.d))
  ipra_derive [ord_p, hpref]
  have nz := (OrderProgram.basis_data (p := p) ord_p).andE₂.andE₁
  have hBK : _ ⊢[PRAAx] matEq (matMul p.basis K p.d p.d two) (inclusion two two) p.d two :=
    RationalMatrixAlgebra.matMul_inverse_pair_left (inclusion two two) two
      (RationalPositiveDefiniteInverse.ratInv_mul_right p.basis p.d nz)
  have hmapK : _ ⊢[PRAAx] matEq
      (matMul (matMul (genusRealRow Q d) p.basisMap one p.d p.d) K one p.d two) (genusBaseRow d) one two :=
    matEq_trans (matMul_assoc (genusRealRow Q d) p.basisMap K one p.d p.d two)
      (matEq_trans (matMul_congr_right (genusRealRow Q d) one p.d two
        (matEq_trans (scaleMat_mul_right (reciprocal (natCode p.denom)) p.basis K p.d p.d two)
          (scaleMat_congr_matEq (rationalEq_refl _) hBK)))
        (matEq_trans (scaleMat_mul_left (reciprocal (natCode p.denom)) (genusRealRow Q d) (inclusion two two) one p.d two)
          (scaleMat_congr_matEq (rationalEq_refl _) (genusRealRow_mul_inclusion Q d))))
  let M0 : PTm 1 := matMul (genusRealRow Q d) p.basisMap one p.d p.d
  have heq : _ ⊢[PRAAx] matEq
      (matSub (scaleMat (natCode Q) (genusBaseRow d) one two) (matMul (evenPrefix G p.d one) K one p.d two) one two)
      (matMul (matSub (scaleMat (natCode Q) M0 one p.d) (p.roundAt Q (genusRealRow Q d)) one p.d) K one p.d two) one two :=
    matEq_trans
      (matSub_congr_matEq
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode Q)) (matEq_symm hmapK))
          (matEq_symm (scaleMat_mul_right (natCode Q) M0 K one p.d two)))
        (matMul_congr_left K one p.d two hpref))
      (matEq_symm (matMul_sub_left (scaleMat (natCode Q) M0 one p.d) (p.roundAt Q (genusRealRow Q d)) K one p.d two))
  exact entries_congr heq (entries_mul (p.roundAt_error (genusRealRow Q d) Q) (RationalEntryHeight.envelope K p.d two))

/-- Unconditional exact cardinality `((maximalCyclicQuotient p q S P two).card ≐ two)` for the
unramified genus extension `ℤ[i] ⊗ ℤ[√(-d)] / ℤ[√(-d)]` (`prime d`, `d = 4c + 1`). -/
theorem imaginaryGenus_maximalCyclicQuotient_card_eq {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    ((maximalCyclicQuotient p q (quadraticBlockInvolution two) (projection two two) two).card ≐ two)
      ∈ theory M x := by
  intro p q
  have hd1 : le one d ∈ theory M x :=
    ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x :=
    ipra_fact [hd1] => pureQuadratic_orderData hd1
  have dim : (p.d ≐ two * q.d) ∈ theory M x := of_derivation .nil (.eqRefl _)
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation .nil (imaginaryGenus_unit_eq d)
  have unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x :=
    of_derivation .nil (matEq_refl _ _ _)
  have htab := of_derivation (M := M) (x := x) .nil (imaginaryGenus_isQuadraticBlockTable (Γ := []) d)
  have f := imaginaryGenus_enlarged_separates hd disc
  let S : PTm 1 := quadraticBlockInvolution two
  let I : PTm 1 := inclusion two two
  let S' : PTm 1 := RationalIntegralRepresentation.transportMatrix p p S
  let D : PTm 1 := p.d * RationalIntegralRepresentation.orbitHeightBound S' p.d two
  let J : PTm 1 := p.sampleSize (succ d)
  let B_r : PTm 1 := p.sampleCost (succ d) (two * d)
  let J' : PTm 1 := two * J * D
  let B' : PTm 1 := two * B_r * D * D
  let K : PTm 1 := RationalCosetCode.factorMatrix p.basis I p.d two
  let H : PTm 1 := p.d * (one * succ (RationalEntryHeight.height K p.d two))
  let W : PTm 1 := RationalIntegralRepresentation.relativeTrace p q S (projection two two) two
  let β : PTm 1 := genusBaseRow d
  let τ : PTm 1 := matMul β W one q.d p.d
  let F : PTm 1 := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
  let Z : PTm 1 := p.d * (F * p.enlarged.D) + (two * one) * B'
  let t : PTm 1 := RationalIntegralRepresentation.pairingThreshold p.enlarged
    (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z one
  let s := PeakPlan.choose p.enlarged (two * one) J' B' t
  let Q : PTm 1 := s.Q (two * one) B'
  let U : PTm 2 := Syn.shift (p.roundAt Q (genusRealRow Q d))
  let V : PTm 2 := Syn.shift (p.roundAt Q (genusImagRow Q d))
  have dim2 : (p.d ≐ two * (two * one)) ∈ theory M x :=
    of_derivation .nil (by ipra_ring : ([] : List (Fm PTm 1)) ⊢[PRAAx] two * two ≐ two * (two * one))
  have count : le two (two * one) ∈ theory M x :=
    of_derivation .nil (by ipra_le!)
  have jb : le one J ∈ theory M x := of_derivation .nil (Common.one_le_succ _)
  have bb : le one B_r ∈ theory M x := of_derivation .nil (Common.one_le_succ _)
  have hD : le one D ∈ theory M x :=
    of_derivation .nil (Common.one_le_mul _ _ pos_four_ig (Common.one_le_succ _))
  have hB' : le one B' ∈ theory M x := by
    dsimp only [B']
    ipra_derive [bb, hD]
    exact Common.one_le_mul _ _
      (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two bb) hD) hD
  have hQ : le one Q ∈ theory M x :=
    (PeakPlan.choose_precision (M := M) (x := x) p.enlarged J' t count hB').1.denom
  have base : ∀ k, lt k one ∈ theory M x →
      RationalIntegralRepresentation.GaussianRowTest M x p.enlarged
        (inst2 U k (var 0)) (inst2 V k (var 0)) Q (J * Q) (Q * B_r) :=
    fun k _ => genus_base_row_test Q d ord_p hQ hd1 k
  exact quadraticBlock_maximalCyclicQuotient_card_eq_of_base_rows
    (B := matNeg (identityMat two) two two) (A_s := _) (C_s := _) (r_s := succ (succ two))
    (m := one) (β := β) (J := J) (B_r := B_r) (H := H) (T := one) (U := U) (V := V)
    ord_p ord_q dim unit_p unit_q htab f dim2 count bb jb (genusBaseRow_live d) base
    (genus_base_row_trace_error Q d ord_p)

end CyclicIndexSection

-- ============================================================================
-- Section 3: `PrimePowWitness` and unconditional `SelectedProjection` & `card ≤ two`
-- ============================================================================

section UnconditionalSelectionSection

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem orbitSum_two_ig (A m : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum A m two) (matAdd (identityMat m) A m m) m m := by
  have h1 : Γ ⊢[PRAAx] matEq (orbitSum A m one) (identityMat m) m m :=
    matEq_trans (matEq_of_eq (orbit_succ A m zero))
      (matEq_trans (matAdd_congr_matEq (matEq_of_eq (orbit_zero A m)) (matEq_of_eq (power_zero A m)))
        (matAdd_zero_left (identityMat m) m m))
  have hp1 : Γ ⊢[PRAAx] matEq (power A m one) A m m :=
    matEq_trans (matEq_of_eq (power_succ A m zero))
      (matEq_trans (matMul_congr_right A m m m (matEq_of_eq (power_zero A m)))
        (matMul_id_right A m m))
  exact matEq_trans (matEq_of_eq (orbit_succ A m one)) (matAdd_congr_matEq h1 hp1)

private theorem pw_two_two_ig : Γ ⊢[PRAAx] pw two (succ (succ zero : PTm n)) ≐ two * two :=
  (pw_succ two (succ zero)).eqTrans
    (congrMul ((pw_succ two zero).eqTrans ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))) (.eqRefl two))

/-- `pureCompanion one` satisfies `C² = -I₂`, yielding a `PrimePowWitness` at prime `2`,
exponent `succ zero` (`order = 4`). -/
theorem pureQuadraticOne_primePowWitness :
    PrimePowWitness Γ (pureBasis (one : PTm n)) two two (succ zero) := by
  let C : PTm n := pureCompanion one
  let X : PTm n := stdCol two one
  let negI : PTm n := RationalTwoByTwo.square (negative scalarOne) scalarZero scalarZero (negative scalarOne)
  have hreg : Γ ⊢[PRAAx] matEq (regRep (pureBasis one) two X) C two two :=
    matEq_trans (regRep_stdCol (pureBasis one) two one high) (matEq_of_eq (RationalTwoByTwo.second _ _))
  have hC2_sq : Γ ⊢[PRAAx] matEq (matMul C C two two two) negI two two := by
    unfold C pureCompanion negI
    apply RationalTwoByTwo.product <;> unfold RationalTwoByTwo.dot <;> ipra_natcode
  have hnegI_eq : Γ ⊢[PRAAx] matEq negI (matNeg (identityMat two) two two) two two :=
    RationalTwoByTwo.of_entries
      ((RationalTwoByTwo.at00 _ _ _ _).eqTrans ((negative_congr (identityMat_diag two zero zero low low (.eqRefl _))).eqSymm.eqTrans (matNeg_at _ two two zero zero low low).eqSymm))
      ((RationalTwoByTwo.at01 _ _ _ _).eqTrans (neg_zero_eq.eqSymm.eqTrans ((negative_congr (identityMat_off two zero one low high ne_01)).eqSymm.eqTrans (matNeg_at _ two two zero one low high).eqSymm)))
      ((RationalTwoByTwo.at10 _ _ _ _).eqTrans (neg_zero_eq.eqSymm.eqTrans ((negative_congr (identityMat_off two one zero high low (Order.ne_symm ne_01))).eqSymm.eqTrans (matNeg_at _ two two one zero high low).eqSymm)))
      ((RationalTwoByTwo.at11 _ _ _ _).eqTrans ((negative_congr (identityMat_diag two one one high high (.eqRefl _))).eqSymm.eqTrans (matNeg_at _ two two one one high high).eqSymm))
  have hC2 : Γ ⊢[PRAAx] matEq (matMul C C two two two) (matNeg (identityMat two) two two) two two :=
    matEq_trans hC2_sq hnegI_eq
  have hpow_sq (A : PTm n) : Γ ⊢[PRAAx] matEq (power A two two) (matMul A A two two two) two two :=
    matEq_trans (matEq_of_eq (power_succ A two one))
      (matMul_congr_right A two two two
        (matEq_trans (matEq_of_eq (power_succ A two zero))
          (matEq_trans (matMul_congr_right A two two two (matEq_of_eq (power_zero A two)))
            (matMul_id_right A two two))))
  have hpow2 : Γ ⊢[PRAAx] matEq (power C two two) (matNeg (identityMat two) two two) two two :=
    matEq_trans (hpow_sq C) hC2
  have hpw1 : Γ ⊢[PRAAx] pw two (succ zero : PTm n) ≐ two :=
    (pw_succ two zero).eqTrans ((congrMul (pw_zero two) (.eqRefl two)).eqTrans (one_mul two))
  have hpow_pe0 : Γ ⊢[PRAAx] matEq (power (regRep (pureBasis one) two X) two (pw two (succ zero)))
      (matNeg (identityMat two) two two) two two :=
    matEq_trans (matEq_of_eq (congrAp2 _ hpw1 (.eqRefl _)))
      (matEq_trans (power_of_matEq two hreg) hpow2)
  have hpow4 : Γ ⊢[PRAAx] matEq (power (regRep (pureBasis one) two X) two (pw two (succ (succ zero))))
      (identityMat two) two two := by
    have hpe1 : Γ ⊢[PRAAx] matEq (power (regRep (pureBasis one) two X) two (pw two (succ (succ zero))))
        (power (regRep (pureBasis one) two X) two (two * two)) two two :=
      matEq_of_eq (congrAp2 _ (pw_two_two_ig (Γ := Γ)) (.eqRefl _))
    have h22 : Γ ⊢[PRAAx] matEq (power C two (two * two))
        (matMul (power C two two) (power C two two) two two two) two two :=
      matEq_trans (matEq_symm (RationalCyclicAction.power_mul (Γ := Γ) C two two two)) (hpow_sq (power C two two))
    exact matEq_trans hpe1
      (matEq_trans (power_of_matEq (two * two) hreg)
        (matEq_trans h22
          (matEq_trans (matMul_congr_left _ two two two hpow2)
            (matEq_trans (matMul_congr_right _ two two two hpow2)
              (matEq_trans (RationalMatrixDistributivity.matMul_neg_left _ _ two two two)
                (matEq_trans (matNeg_congr_matEq (matMul_neg_right _ _ two two two))
                  (matEq_trans (matNeg_neg _ two two) (matMul_id_left _ two two))))))))
  have horb : Γ ⊢[PRAAx] matEq (orbitSum (power (regRep (pureBasis one) two X) two (pw two (succ zero))) two two)
      (zeroMat two two) two two :=
    matEq_trans (orbitSum_two_ig _ two)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ two two) hpow_pe0)
        (RationalBlockTriangular.matAdd_neg_cancel (identityMat two) two two))
  exact ⟨X, RationalNegacyclic.integer_standard high, hpow4, horb⟩

/-- Lift `pureQuadraticOne_primePowWitness` via `PrimePowWitness.tensorLeft` to
`imaginaryGenusTraceOrder d` for any `d ≥ 1`. -/
theorem imaginaryGenus_primePowWitness {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    PrimePowWitness Γ (imaginaryGenusTraceOrder d).E (two * two) two (succ zero) :=
  (pureQuadraticOne_primePowWitness (Γ := Γ)).tensorLeft
    (pureQuadratic_valid (le_refl one))
    (pureQuadratic_valid hd)
    (RationalNegacyclic.integer_standard low)

private theorem gcd_four_of_rem_one_ig {u : PTm 1} {Δ : List (Fm PTm 1)}
    (h : Δ ⊢[PRAAx] rem u (two * two) ≐ one) :
    Δ ⊢[PRAAx] gcd (two * two) u ≐ one := by
  have h4pos : Δ ⊢[PRAAx] two * two ≐ succ (pred (two * two)) :=
    Common.pos_of_one_le (Common.one_le_mul two two Common.one_le_two Common.one_le_two)
  have hdm := (div_mod_at (x := u) h4pos).andE₁
  have heq : Δ ⊢[PRAAx] u ≐ one + (two * two) * quo u (two * two) :=
    hdm.eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_comm _ _))
  have hgpos : Δ ⊢[PRAAx] gcd (two * two) u ≐ succ (pred (gcd (two * two) u)) := by
    refine .orE (zero_or_succ (gcd (two * two) u)) ?_ Prf.hyp0
    have h4z : ((gcd (two * two) u ≐ zero) :: Δ) ⊢[PRAAx] two * two ≐ zero :=
      gcd_eq_zero (a := two * two) (b := u) Prf.hyp0
    exact .botE _ (succ_ne_zero (h4pos.wk.eqSymm.eqTrans h4z))
  have hdvd := gcd_dvd_at hgpos
  have hd1 : Δ ⊢[PRAAx] dvd (gcd (two * two) u) one :=
    dvd_sub_all (dvd_congr heq hdvd.andE₂) (dvd_mul_all _ hdvd.andE₁)
  exact dvd_antisymm hd1 (dvd_of_multiple (k := gcd (two * two) u) (one_mul _).eqSymm)

private theorem inst2_modFourTag_ig (u : PTm 1) :
    inst2 modFourTag u (var 0) = rem u (two * two) := by
  simp [inst2, modFourTag]

/-- Unconditional `SelectedProjection` pairing the mod-4 `NormTag` on
`(pureQuadraticOrderProgram d).enlarged` with the relative-norm `orbitReader` from
`imaginaryGenusOrderProgram d` (`prime d`, `d = 4c + 1`, cutoff `B₀ := one`, `m ≥ 3`). -/
theorem imaginaryGenus_residueOrbit_selectedProjection {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := RationalIntegralRepresentation.classDenominator p.d p.enlarged.D
    let k_q := (two * two) * RationalIntegralRepresentation.classDenominator two q.enlarged.D
    let ν := cyclicReader p q (RationalIntegralRepresentation.transportMatrix p p (quadraticBlockInvolution two))
      (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    q.SelectedProjection p M x
      (RationalIntegralRepresentation.classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag)
      (orbitReader p.enlarged q.enlarged U k_q) one two := by
  intro p q k_p k_q ν U
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := ipra_fact [hd] => imaginaryGenus_orderData hd
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_p := RationalIntegralRepresentation.OrderProgram.enlarged_presentations (p := p) ord_p
  have pres_q := RationalIntegralRepresentation.OrderProgram.enlarged_multiple (p := q) ord_q (of_derivation .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := RationalIntegralRepresentation.classDenominator two q.enlarged.D) (.eqRefl _))
  refine quadraticBlock_residueOrbit_selectedProjection
    (B := matNeg (identityMat two) two two) (k_p := k_p) (k_q := k_q) (r := two * two) (B₀ := one) (F₀ := modFourTag)
    ord_p ord_q (of_derivation .nil (.eqRefl _)) (of_derivation .nil (imaginaryGenus_unit_eq d))
    (of_derivation .nil (matEq_refl _ _ _)) (of_derivation .nil (imaginaryGenus_isQuadraticBlockTable (Γ := []) d))
    pres_p pres_q (pureQuadratic_enlarged_modFour_normTag M x disc) h4k ?_
  intro T m hpk hpm hdeg hm_ge
  have hgt2m : lt two m ∈ theory M x := by
    ipra_derive [hm_ge]; exact lt_of_lt_of_le (le_of_eq_add (d := zero) (by ipra_ring)) hm_ge
  have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
  have hpow := rem_eq_one_of_primePowWitness p ord_p hpm hpk hdeg hp2 hgt2m
    (Supported.map (Supported.fact hd1) (fun h => imaginaryGenus_primePowWitness h))
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x :=
    ipra_fact [hpow] => (congrAp2 remF (.eqRefl m) pw_two_two_ig).eqSymm.eqTrans hpow
  refine ⟨ipra_fact [hmod4] => gcd_four_of_rem_one_ig hmod4, ?_⟩
  rw [inst2_modFourTag_ig, inst2_modFourTag_ig]
  ipra_derive [hmod4]
  exact hmod4.eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le pos_four_ig) idx1_lt4).andE₂.eqSymm

/-- Unconditional `card ≤ two` bound on the `modFourTag × orbitReader` image of
`(pureQuadraticOrderProgram d).enlarged` (`prime d`, `d = 4c + 1`). -/
theorem imaginaryGenus_residueOrbit_card_le {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let q := pureQuadraticOrderProgram d
    let k_p := RationalIntegralRepresentation.classDenominator p.d p.enlarged.D
    let k_q := (two * two) * RationalIntegralRepresentation.classDenominator two q.enlarged.D
    let ν := cyclicReader p q (RationalIntegralRepresentation.transportMatrix p p (quadraticBlockInvolution two))
      (projection two two) two
    let U := normReader p.enlarged q.enlarged ν two k_p
    le (q.enlarged.tagImage
      (RationalIntegralRepresentation.classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q modFourTag)
      (orbitReader p.enlarged q.enlarged U k_q)).card two ∈ theory M x := by
  intro p q k_p k_q ν U
  have hd1 : le one d ∈ theory M x := ipra_fact [hd] => le_trans Common.one_le_two hd.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := ipra_fact [hd] => imaginaryGenus_orderData hd
  have ord_q : orderData q.E q.e q.d q.D ∈ theory M x := ipra_fact [hd1] => pureQuadratic_orderData hd1
  have pres_p := RationalIntegralRepresentation.OrderProgram.enlarged_presentations (p := p) ord_p
  have pres_q := RationalIntegralRepresentation.OrderProgram.enlarged_multiple (p := q) ord_q (of_derivation .nil pos_four_ig)
  have h4k : dvd (two * two) k_q ∈ theory M x :=
    of_derivation .nil (dvd_of_multiple (k := RationalIntegralRepresentation.classDenominator two q.enlarged.D) (.eqRefl _))
  refine quadraticBlock_residueOrbit_card_le
    (B := matNeg (identityMat two) two two) (k_p := k_p) (k_q := k_q) (r := two * two) (B₀ := one) (F₀ := modFourTag)
    ord_p ord_q (of_derivation .nil (.eqRefl _)) (of_derivation .nil (imaginaryGenus_unit_eq d))
    (of_derivation .nil (matEq_refl _ _ _)) (of_derivation .nil (imaginaryGenus_isQuadraticBlockTable (Γ := []) d))
    pres_p pres_q (pureQuadratic_enlarged_modFour_normTag M x disc) h4k ?_
  intro T m hpk hpm hdeg hm_ge
  have hgt2m : lt two m ∈ theory M x := by
    ipra_derive [hm_ge]; exact lt_of_lt_of_le (le_of_eq_add (d := zero) (by ipra_ring)) hm_ge
  have hp2 : prime two ∈ theory M x := of_derivation .nil AnalyticNumberTheory.PhiLower.prime_two
  have hpow := rem_eq_one_of_primePowWitness p ord_p hpm hpk hdeg hp2 hgt2m
    (Supported.map (Supported.fact hd1) (fun h => imaginaryGenus_primePowWitness h))
  have hmod4 : (rem m (two * two) ≐ one) ∈ theory M x :=
    ipra_fact [hpow] => (congrAp2 remF (.eqRefl m) pw_two_two_ig).eqSymm.eqTrans hpow
  refine ⟨ipra_fact [hmod4] => gcd_four_of_rem_one_ig hmod4, ?_⟩
  rw [inst2_modFourTag_ig, inst2_modFourTag_ig]
  ipra_derive [hmod4]
  exact hmod4.eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le pos_four_ig) idx1_lt4).andE₂.eqSymm

end UnconditionalSelectionSection

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
