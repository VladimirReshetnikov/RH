import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.InvolutiveSeparabilityFilter
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PureImaginaryQuadraticOrder
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.QuadraticBlockFixedAxis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarIdempotent
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Unramified biquadratic genus order `ℤ[i] ⊗ ℤ[√(-d)]` for `d = 4c + 1`

Complements `biquadraticGenusOrderProgram` (`d + 1 = 4c` in
`InvolutiveSeparabilityFilter.lean`) for primes `d = 4c + 1`:
1. `imaginaryGenusTraceOrder d := (pureQuadraticTraceOrder one).tensor (pureQuadraticTraceOrder d)`
   (dimension `two * two` literally, no `pw two (succ zero)` rewrites) and
   `imaginaryGenusOrderProgram d := traceToOrderProgram (imaginaryGenusTraceOrder d) d`.
2. `imaginaryGenus_valid`, `imaginaryGenus_unit_eq`, `imaginaryGenus_entries`,
   `imaginaryGenus_field` (for `prime d`, via `fixed_coordinates` on
   `pureConj ⊗ pureConj = diag(1, -1, -1, 1)` and `val d` parity on `d * (2 |num|)² = den²`),
   and `imaginaryGenus_orderData`.
3. `imaginaryGenus_isQuadraticBlockTable`: proves the degree-2 block-shift table condition over
   `pureQuadraticOrderProgram d` with wrap carry `matNeg (identityMat two) two two`.
4. `imaginaryGenus_enlarged_separates` (`prime d`, `d = 4c + 1`): applies Wave 81a's
   `maximal_divide_of_monic_quadratic` to `U = embedOver p (1 - i ⊗ √(-d))` at `b = two` to
   obtain integral `ω_+ = (1 - i ⊗ √(-d)) / 2` in `p.enlarged`, then applies
   `involutive_separates_of_skew_combination` for `S = quadraticBlockInvolution two`
   using `α₁ = i ⊗ 1` and `α₂ = ω_+` (`γ₁ δ₁ + γ₂ δ₂ = (d - 4c) e = e`).

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.RationalAlgebra (multiply_congr negative_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq subst_rationalEq)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative)
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor factor_one factor_zero)
open LeanProofs.IPRA.Analysis.RationalBlockShift (shifts step)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left
   matAdd_zero_right matNeg matNeg_congr_matEq matMul_zero_right zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalDeterminantFamily (boundedEntries)
open LeanProofs.IPRA.Analysis.RationalDeterminantOrder (dual_bounds)
open LeanProofs.IPRA.Analysis.RationalDivision
  (reciprocal multiply_reciprocal_right
   rationalEq_add_congr rationalEq_add_zero_left rationalEq_add_zero_right
   rationalEq_multiply_congr rationalEq_negative_congr rationalEq_of_eq rationalEq_recode
   rationalEq_refl rationalEq_symm rationalEq_trans)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (block)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalImageProjector
  (connected fixed_coordinates scalar_coordinates subst_trivialIdempotent)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIndependentColumns (subst_idempotent)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_mul integer_neg subst_integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_at matKron_congr_matEq matKron_id matKron_neg_left matKron_neg_right
   matKron_add_right matKron_scale_right matMul_matKron kron_quo_lt)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalLocalSmith (nonzero_or_rationalEq_zero)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (cell_congr identityMat identityMat_diag identityMat_off matEq matEq_at matEq_of_eq
   matEq_refl matEq_symm matEq_trans matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right matNeg_neg scaleMat_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_right matSub matSub_at matSub_congr_matEq matSub_self)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalMetricGraph
  (TraceOrder boundedOrder integer_tensor kron_one_left simpleTensor simple_vector tensorBasis
   tensorBasis_at tensor_action tensor_height_one)
open LeanProofs.IPRA.Analysis.RationalNaturalScaling (scalar_add scale_zero)
open LeanProofs.IPRA.Analysis.RationalRepresentations (represents_multiply represents_self)
open LeanProofs.IPRA.Analysis.RationalRepresentationOrder (zt_eq_of_rationalEq_repr)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode natCode_multiply natCode_represents)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algMul basisTraceGram basisTraceGram_symmetric colOfMat colOfMat_at isCommRatAlg
   isRatAlg isStarAlg matMul_stdCol regRep regRep_add regRep_congr_matEq regRep_neg regRep_scale
   regRep_stdCol regRep_sub stdCol stdCol_diag stdCol_off subst_basisTraceGram subst_inRegAlg
   subst_stdCol)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf denominatorOf_positive numeratorOf)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo (at00 at01 at10 at11 high low square)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul val_unique_all)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.IntOrder (zabs_mul)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Definitions, Kronecker basis identities, `field`, and `orderData`
-- ============================================================================

section Definitions

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-4 genus order `ℤ[i] ⊗ ℤ[√(-d)]` as a `TraceOrder` (dimension `two * two`). -/
def imaginaryGenusTraceOrder (d : PTm n) : TraceOrder n :=
  (pureQuadraticTraceOrder one).tensor (pureQuadraticTraceOrder d)

/-- The degree-4 genus order `ℤ[i] ⊗ ℤ[√(-d)]` as an `OrderProgram` with entry bound `d`. -/
def imaginaryGenusOrderProgram (d : PTm 1) : OrderProgram :=
  traceToOrderProgram (imaginaryGenusTraceOrder d) d

theorem pos_four_ig : Γ ⊢[PRAAx] le one (two * two) := by ipra_le!

theorem lt_two_cases_ig {u : PTm n} (hu : Γ ⊢[PRAAx] lt u two) :
    Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ one) := by
  ipra_rcases zero_or_succ u as hz | hs with [hu]
  · exact .orI₁ hz
  · ipra_rcases zero_or_succ (pred u) as hp0 | hp1 with [hu, hs]
    · exact .orI₂ (hs.eqTrans (congrSucc hp0))
    · have h2u : _ ⊢[PRAAx] le two u :=
        le_congr (.eqRefl two)
          ((by ipra_ring : _ ⊢[PRAAx] two + pred (pred u) ≐ succ (succ (pred (pred u)))).eqTrans
            ((congrSucc hp1.eqSymm).eqTrans hs.eqSymm))
          (le_add_right two (pred (pred u)))
      exact .botE _ (lt_irrefl two Fm.bot (lt_of_le_of_lt h2u hu))

theorem lt_four_cases_ig {u : PTm n} (hu : Γ ⊢[PRAAx] lt u (two * two)) :
    Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ one) ⋎ (u ≐ two) ⋎ (u ≐ succ two) := by
  have hq : Γ ⊢[PRAAx] lt (quo u two) two := kron_quo_lt hu
  have hr : Γ ⊢[PRAAx] lt (rem u two) two := (div_mod_at (x := u) Common.two_pos).andE₂
  have hdm : Γ ⊢[PRAAx] u ≐ two * quo u two + rem u two := (div_mod_at (x := u) Common.two_pos).andE₁
  ipra_rcases lt_two_cases_ig hq as hq0 | hq1 with [hdm, hr]
  · ipra_rcases lt_two_cases_ig hr as hr0 | hr1 with [hdm, hq0]
    · exact .orI₁ (hdm.eqTrans ((congrAdd (congrMul (.eqRefl two) hq0) hr0).eqTrans (by ipra_ring)))
    · exact .orI₂ (.orI₁ (hdm.eqTrans ((congrAdd (congrMul (.eqRefl two) hq0) hr1).eqTrans (by ipra_ring))))
  · ipra_rcases lt_two_cases_ig hr as hr0 | hr1 with [hdm, hq1]
    · exact .orI₂ (.orI₂ (.orI₁ (hdm.eqTrans ((congrAdd (congrMul (.eqRefl two) hq1) hr0).eqTrans (by ipra_ring)))))
    · exact .orI₂ (.orI₂ (.orI₂ (hdm.eqTrans ((congrAdd (congrMul (.eqRefl two) hq1) hr1).eqTrans (by ipra_ring)))))

theorem kron_stdCol_eq_stdCol {a b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] matEq (matKron (stdCol two a) (stdCol two b) two one two one)
      (stdCol (two * two) (a * two + b)) (two * two) one := by
  have ht : Γ ⊢[PRAAx] lt (a * two + b) (two * two) := Order.mul_add_lt_mul ha hb
  have hqr := BlockSum.qr_block (Γ := Γ) (i := a) Common.two_pos hb
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hz] with [ha, hb, ht, hqr] using [subst_cell, subst_rationalEq,
    RationalKroneckerProduct.subst_matKron, subst_stdCol]
  ipra_scope [i, z] _ Δ shifting [a, b]
  have hz0 : Δ ⊢[PRAAx] z ≐ zero := Order.eq_zero_of_lt_one hz
  with_reducible ipra_rw [hz0] using [subst_rationalEq, subst_cell]
  have h01 : Δ ⊢[PRAAx] lt (zero : PTm (n + 2)) one := le_refl one
  have hk := matKron_at (stdCol two a') (stdCol two b') two one two one i zero hi
    (by with_reducible ipra_rw [one_mul (one : PTm (n + 2))]; exact h01)
  have hq0 : Δ ⊢[PRAAx] quo (zero : PTm (n + 2)) one ≐ zero := quo_zero one
  have hr0 : Δ ⊢[PRAAx] rem (zero : PTm (n + 2)) one ≐ zero := rem_zero one
  have hqi : Δ ⊢[PRAAx] lt (quo i two) two := kron_quo_lt hi
  have hri : Δ ⊢[PRAAx] lt (rem i two) two := (div_mod_at (x := i) Common.two_pos).andE₂
  have hdm : Δ ⊢[PRAAx] i ≐ two * quo i two + rem i two := (div_mod_at (x := i) Common.two_pos).andE₁
  let idx := a' * two + b'
  refine rationalEq_of_eq (hk.eqTrans ((multiply_congr
    (cell_congr (.eqRefl _) (.eqRefl _) hq0)
    (cell_congr (.eqRefl _) (.eqRefl _) hr0)).eqTrans ?_))
  ipra_rcases eq_or_ne (quo i two) a' as hqa | hqne with [ha, hb, ht, hqr, hri, hdm, hi, hqi]
  · ipra_rcases eq_or_ne (rem i two) b' as hrb | hrne with [ha, hb, ht, hqr, hqa, hdm, hi, hqi, hri]
    · have hieq : _ ⊢[PRAAx] i ≐ idx :=
        hdm.eqTrans ((congrAdd (congrMul (.eqRefl two) hqa) hrb).eqTrans (by dsimp only [idx]; ipra_ring))
      exact (multiply_congr (stdCol_diag two a' _ hqi ha hqa) (stdCol_diag two b' _ hri hb hrb)).eqTrans
        ((by ipra_natcode : _ ⊢[PRAAx] multiply scalarOne scalarOne ≐ scalarOne).eqTrans
          (stdCol_diag (two * two) idx i hi ht hieq).eqSymm)
    · have hine : _ ⊢[PRAAx] neg (i ≐ idx) :=
        .impI (hrne.wk.impE ((congrAp2 remF Prf.hyp0 (.eqRefl two)).eqTrans hqr.wk.andE₂))
      exact (multiply_congr (stdCol_diag two a' _ hqi ha hqa) (stdCol_off two b' _ hri hb hrne)).eqTrans
        ((RationalDivision.multiply_zero_right scalarOne).eqTrans
          (stdCol_off (two * two) idx i hi ht hine).eqSymm)
  · have hine : _ ⊢[PRAAx] neg (i ≐ idx) :=
      .impI (hqne.wk.impE ((congrAp2 quoF Prf.hyp0 (.eqRefl two)).eqTrans hqr.wk.andE₁))
    exact (multiply_congr (stdCol_off two a' _ hqi ha hqne) (.eqRefl _)).eqTrans
      ((RationalDivision.multiply_zero_left _).eqTrans
        (stdCol_off (two * two) idx i hi ht hine).eqSymm)

private theorem simpleTensor_stdCol {a b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two) :
    Γ ⊢[PRAAx] matEq (simpleTensor (stdCol two a) (stdCol two b) two two)
      (stdCol (two * two) (a * two + b)) (two * two) one :=
  matEq_trans (simple_vector (stdCol two a) (stdCol two b) pos_four_ig)
    (kron_stdCol_eq_stdCol ha hb)

theorem imaginaryGenus_valid {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] (imaginaryGenusTraceOrder d).valid :=
  TraceOrder.tensor_valid (pureQuadratic_valid (le_refl one)) (pureQuadratic_valid hd)

theorem imaginaryGenus_entries {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] boundedEntries L.E L.dim L.dim d :=
  tensor_height_one (pureQuadratic_entries (le_refl one)) (pureQuadratic_entries hd)

theorem imaginaryGenus_unit_eq (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq L.a (stdCol (two * two) zero) (two * two) one := by
  have h := simpleTensor_stdCol (Γ := Γ) (a := zero) (b := zero) low low
  exact matEq_trans h (matEq_of_eq (by
    have h0 : Γ ⊢[PRAAx] (zero : PTm n) * two + zero ≐ zero := by ipra_ring
    with_reducible ipra_rw [h0] using [subst_stdCol]))

private theorem pure_mul_e1_e0 (d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (pureCompanion d) (stdCol two zero) two two one)
      (stdCol two one) two one := by
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans (matMul_stdCol (pureCompanion d) two two zero low) ?_
  refine RationalTwoByTwo.column_eq ?_ ?_
  · exact rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans
      ((at00 _ _ _ _).eqTrans (stdCol_off two one zero low high h01).eqSymm))
  · exact rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans
      ((at10 _ _ _ _).eqTrans (stdCol_diag two one one high high (.eqRefl _)).eqSymm))

private theorem pure_mul_e1_e1 (d : PTm n) :
    Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (stdCol two one) (stdCol two one))
      (matNeg (scaleMat (natCode d) (stdCol two zero) two one) two one) two one := by
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm (Common.ne_of_lt (le_refl one))
  have hr : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (stdCol two one)) (entry (pureBasis d) one) two two :=
    regRep_stdCol (pureBasis d) two one high
  have hmul : Γ ⊢[PRAAx] matEq (matMul (pureCompanion d) (stdCol two one) two two one)
      (matNeg (scaleMat (natCode d) (stdCol two zero) two one) two one) two one := by
    refine matEq_trans (matMul_stdCol (pureCompanion d) two two one high) ?_
    refine RationalTwoByTwo.column_eq ?_ ?_
    · exact rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans (at01 _ _ _ _)))
        (rationalEq_of_eq ((negative_congr
          ((scaleMat_at (natCode d) (stdCol two zero) two one zero zero low (le_refl one)).eqTrans
            ((multiply_congr (.eqRefl _) (stdCol_diag two zero zero low low (.eqRefl _))).eqTrans
              (by ipra_natcode : Γ ⊢[PRAAx] multiply (natCode d) scalarOne ≐ natCode d)))).eqSymm.eqTrans
          (RationalBlockTriangular.matNeg_at _ two one zero zero low (le_refl one)).eqSymm))
    · exact rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans (at11 _ _ _ _)))
        (rationalEq_of_eq ((by ipra_natcode : Γ ⊢[PRAAx] scalarZero ≐ negative scalarZero).eqTrans
          ((negative_congr
            ((scaleMat_at (natCode d) (stdCol two zero) two one one zero high (le_refl one)).eqTrans
              ((multiply_congr (.eqRefl _) (stdCol_off two zero one high low h10)).eqTrans
                (RationalDivision.multiply_zero_right _)))).eqSymm.eqTrans
            (RationalBlockTriangular.matNeg_at _ two one one zero high (le_refl one)).eqSymm)))
  exact matEq_trans (matMul_congr_left _ two two one hr)
    (matEq_trans (matMul_congr_left _ two two one (matEq_of_eq (RationalTwoByTwo.second _ _))) hmul)

private theorem pure_companion_e1 (d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (pureCompanion d) (stdCol two one) two two one)
      (matNeg (scaleMat (natCode d) (stdCol two zero) two one) two one) two one := by
  have hr : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (stdCol two one)) (pureCompanion d) two two :=
    matEq_trans (regRep_stdCol (pureBasis d) two one high) (matEq_of_eq (RationalTwoByTwo.second _ _))
  exact matEq_trans (matMul_congr_left _ two two one (matEq_symm hr)) (pure_mul_e1_e1 d)

private theorem matMul_matKron_col {k : ℕ} {Δ : List (Fm PTm k)} (A₁ B₁ x y : PTm k) :
    Δ ⊢[PRAAx] matEq
      (matMul (matKron A₁ B₁ two two two two) (matKron x y two one two one) (two * two) (two * two) one)
      (matKron (matMul A₁ x two two one) (matMul B₁ y two two one) two one two one)
      (two * two) one := by
  have hm := matMul_matKron (Γ := Δ) A₁ B₁ x y two two one two two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at hm using [subst_matEq, subst_matMul]
  exact hm

private theorem matKron_congr_col {k : ℕ} {Δ : List (Fm PTm k)} {x x' y y' : PTm k}
    (hx : Δ ⊢[PRAAx] matEq x x' two one) (hy : Δ ⊢[PRAAx] matEq y y' two one) :
    Δ ⊢[PRAAx] matEq (matKron x y two one two one) (matKron x' y' two one two one) (two * two) one := by
  have hc := matKron_congr_matEq (Γ := Δ) hx hy
  with_reducible ipra_rw [one_mul (one : PTm k)] at hc using [subst_matEq]
  exact hc

private theorem matKron_neg_left_col {k : ℕ} {Δ : List (Fm PTm k)} (x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron (matNeg x two one) y two one two one)
      (matNeg (matKron x y two one two one) (two * two) one) (two * two) one := by
  have h := matKron_neg_left (Γ := Δ) x y two one two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at h using [subst_matEq, RationalBlockTriangular.subst_matNeg]
  exact h

private theorem matKron_neg_right_col {k : ℕ} {Δ : List (Fm PTm k)} (x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron x (matNeg y two one) two one two one)
      (matNeg (matKron x y two one two one) (two * two) one) (two * two) one := by
  have h := matKron_neg_right (Γ := Δ) x y two one two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at h using [subst_matEq, RationalBlockTriangular.subst_matNeg]
  exact h

private theorem matKron_scale_right_col {k : ℕ} {Δ : List (Fm PTm k)} (s x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron x (scaleMat s y two one) two one two one)
      (scaleMat s (matKron x y two one two one) (two * two) one) (two * two) one := by
  have h := matKron_scale_right (Γ := Δ) s x y two one two one
  with_reducible ipra_rw [one_mul (one : PTm k)] at h using [subst_matEq, RationalMatrixScaling.subst_scaleMat]
  exact h

private theorem stdCol_idx_eq {k : ℕ} {Δ : List (Fm PTm k)} (d : PTm k) {i j : PTm k}
    (h : Δ ⊢[PRAAx] i ≐ j) :
    Δ ⊢[PRAAx] matEq (stdCol d i) (stdCol d j) d one :=
  matEq_of_eq (by with_reducible ipra_rw [h] using [subst_stdCol])

private theorem tensor_basis_sq {E F : PTm n} {a b : PTm n} {A B : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    (hA : Γ ⊢[PRAAx] matEq (algMul E two (stdCol two a) (stdCol two a)) A two one)
    (hB : Γ ⊢[PRAAx] matEq (algMul F two (stdCol two b) (stdCol two b)) B two one) :
    Γ ⊢[PRAAx] matEq
      (algMul (tensorBasis E F two two) (two * two)
        (stdCol (two * two) (a * two + b)) (stdCol (two * two) (a * two + b)))
      (matKron A B two one two one) (two * two) one := by
  have he : Γ ⊢[PRAAx] matEq (stdCol (two * two) (a * two + b))
      (simpleTensor (stdCol two a) (stdCol two b) two two) (two * two) one :=
    matEq_symm (simpleTensor_stdCol ha hb)
  have h1 := matEq_trans
    (matMul_congr_left (stdCol (two * two) (a * two + b)) (two * two) (two * two) one
      (regRep_congr_matEq (E := tensorBasis E F two two) he))
    (matMul_congr_right (regRep (tensorBasis E F two two) (two * two)
      (simpleTensor (stdCol two a) (stdCol two b) two two)) (two * two) (two * two) one he)
  have hact := tensor_action (Γ := Γ) E F (stdCol two a) (stdCol two b) pos_four_ig
  have hm := matMul_matKron_col (Δ := Γ) (regRep E two (stdCol two a)) (regRep F two (stdCol two b))
    (stdCol two a) (stdCol two b)
  have h2 := matEq_trans
    (matMul_congr_left (simpleTensor (stdCol two a) (stdCol two b) two two) (two * two) (two * two) one hact)
    (matEq_trans
      (matMul_congr_right (matKron (regRep E two (stdCol two a)) (regRep F two (stdCol two b)) two two two two)
        (two * two) (two * two) one (simple_vector (stdCol two a) (stdCol two b) pos_four_ig))
      hm)
  exact matEq_trans h1 (matEq_trans h2 (matKron_congr_col hA hB))

theorem genus_e2_sq (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) two) (stdCol (two * two) two))
      (matNeg (stdCol (two * two) zero) (two * two) one) (two * two) one := by
  intro L
  have halg_d := (pureQuadratic_star (Γ := Γ) d).andE₁.andE₁
  have hleft : Γ ⊢[PRAAx] matEq (algMul (pureBasis one) two (stdCol two one) (stdCol two one))
      (matNeg (stdCol two zero) two one) two one :=
    matEq_trans (pure_mul_e1_e1 (Γ := Γ) one) (matNeg_congr_matEq (scaleMat_one (stdCol two zero) two one))
  have hright : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (stdCol two zero) (stdCol two zero))
      (stdCol two zero) two one :=
    matEq_trans (matMul_congr_left (stdCol two zero) two two one halg_d.andE₂.andE₁) (matMul_id_left (stdCol two zero) two one)
  have hbase := tensor_basis_sq (E := pureBasis one) (F := pureBasis d) high low hleft hright
  have he2 : Γ ⊢[PRAAx] matEq (stdCol (two * two) two) (stdCol (two * two) ((one : PTm n) * two + zero)) (two * two) one :=
    stdCol_idx_eq (two * two) (by ipra_ring)
  have h0 : Γ ⊢[PRAAx] matEq (matKron (stdCol two zero) (stdCol two zero) two one two one)
      (stdCol (two * two) zero) (two * two) one :=
    matEq_trans (kron_stdCol_eq_stdCol (Γ := Γ) low low) (stdCol_idx_eq (two * two) (by ipra_ring))
  exact matEq_trans (matMul_congr_left (stdCol (two * two) two) (two * two) (two * two) one (regRep_congr_matEq (E := L.E) he2))
    (matEq_trans (matMul_congr_right (regRep L.E (two * two) (stdCol (two * two) ((one : PTm n) * two + zero))) (two * two) (two * two) one he2)
      (matEq_trans hbase
        (matEq_trans (matKron_neg_left_col (stdCol two zero) (stdCol two zero))
          (matNeg_congr_matEq h0))))

theorem genus_e3_sq (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] matEq (algMul L.E (two * two) (stdCol (two * two) (succ two)) (stdCol (two * two) (succ two)))
      (scaleMat (natCode d) (stdCol (two * two) zero) (two * two) one) (two * two) one := by
  intro L
  have hleft : Γ ⊢[PRAAx] matEq (algMul (pureBasis one) two (stdCol two one) (stdCol two one))
      (matNeg (stdCol two zero) two one) two one :=
    matEq_trans (pure_mul_e1_e1 (Γ := Γ) one) (matNeg_congr_matEq (scaleMat_one (stdCol two zero) two one))
  have hright := pure_mul_e1_e1 (Γ := Γ) d
  have hbase := tensor_basis_sq (E := pureBasis one) (F := pureBasis d) high high hleft hright
  have he3 : Γ ⊢[PRAAx] matEq (stdCol (two * two) (succ two)) (stdCol (two * two) ((one : PTm n) * two + one)) (two * two) one :=
    stdCol_idx_eq (two * two) (by ipra_ring)
  have h0 : Γ ⊢[PRAAx] matEq (matKron (stdCol two zero) (stdCol two zero) two one two one)
      (stdCol (two * two) zero) (two * two) one :=
    matEq_trans (kron_stdCol_eq_stdCol (Γ := Γ) low low) (stdCol_idx_eq (two * two) (by ipra_ring))
  let sd : PTm n := scaleMat (natCode d) (stdCol two zero) two one
  exact matEq_trans (matMul_congr_left (stdCol (two * two) (succ two)) (two * two) (two * two) one (regRep_congr_matEq (E := L.E) he3))
    (matEq_trans (matMul_congr_right (regRep L.E (two * two) (stdCol (two * two) ((one : PTm n) * two + one))) (two * two) (two * two) one he3)
      (matEq_trans hbase
        (matEq_trans (matKron_neg_left_col (stdCol two zero) (matNeg sd two one))
          (matEq_trans (matNeg_congr_matEq (matKron_neg_right_col (stdCol two zero) sd))
            (matEq_trans (matNeg_neg (matKron (stdCol two zero) sd two one two one) (two * two) one)
              (matEq_trans (matKron_scale_right_col (natCode d) (stdCol two zero) (stdCol two zero))
                (scaleMat_congr_matEq (rationalEq_refl (natCode d)) h0)))))))

private theorem genus_conj_stdCol {a b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a two) (hb : Γ ⊢[PRAAx] lt b two)
    {A B : PTm n}
    (hA : Γ ⊢[PRAAx] matEq (matMul pureConj (stdCol two a) two two one) A two one)
    (hB : Γ ⊢[PRAAx] matEq (matMul pureConj (stdCol two b) two two one) B two one) :
    let L := imaginaryGenusTraceOrder (zero : PTm n)
    Γ ⊢[PRAAx] matEq (matMul L.C (stdCol (two * two) (a * two + b)) (two * two) (two * two) one)
      (matKron A B two one two one) (two * two) one := by
  intro L
  exact matEq_trans (matMul_congr_right L.C (two * two) (two * two) one (matEq_symm (kron_stdCol_eq_stdCol ha hb)))
    (matEq_trans (matMul_matKron_col pureConj pureConj (stdCol two a) (stdCol two b))
      (matKron_congr_col hA hB))

private theorem pureConj_e0_ig :
    Γ ⊢[PRAAx] matEq (matMul (pureConj : PTm n) (stdCol two zero) two two one) (stdCol two zero) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans (matMul_stdCol pureConj two two zero low) ?_
  exact RationalTwoByTwo.column_eq
    (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans
      ((at00 _ _ _ _).eqTrans (stdCol_diag two zero zero low low (.eqRefl _)).eqSymm)))
    (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans
      ((at10 _ _ _ _).eqTrans (stdCol_off two zero one high low (Order.ne_symm ne)).eqSymm)))

private theorem pureConj_e1_ig :
    Γ ⊢[PRAAx] matEq (matMul (pureConj : PTm n) (stdCol two one) two two one)
      (matNeg (stdCol two one) two one) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans (matMul_stdCol pureConj two two one high) ?_
  exact RationalTwoByTwo.column_eq
    (rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans (at01 _ _ _ _)))
      (rationalEq_trans (rationalEq_of_eq (by ipra_natcode : Γ ⊢[PRAAx] scalarZero ≐ negative scalarZero))
        (rationalEq_of_eq ((negative_congr
          (stdCol_off two one zero low high ne)).eqSymm.eqTrans
          (RationalBlockTriangular.matNeg_at _ two one zero zero low (le_refl one)).eqSymm))))
    (rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans (at11 _ _ _ _)))
      (rationalEq_of_eq ((negative_congr
        (stdCol_diag two one one high high (.eqRefl _))).eqSymm.eqTrans
        (RationalBlockTriangular.matNeg_at _ two one one zero high (le_refl one)).eqSymm)))

private theorem ratEq_zero_of_neg_eq {a : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (negative a) a) :
    Γ ⊢[PRAAx] rationalEq a scalarZero := by
  have h2 : Γ ⊢[PRAAx] rationalEq (add a a) scalarZero :=
    rationalEq_trans (rationalEq_add_congr (rationalEq_symm h) (rationalEq_refl a))
      (rationalEq_of_eq (by
        have hr := RationalDivision.subtract_self (Γ := Γ) a
        unfold RationalDivision.subtract at hr
        exact (RationalAlgebra.add_commutative (negative a) a).eqTrans hr))
  let w := scaleMat a (stdCol one zero) one one
  have htwo_add (A : PTm n) : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) A one one) (matAdd A A one one) one one :=
    matEq_trans (nat_scale_congr A one one (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one))
      (matEq_trans (matEq_symm (nat_scale_add one one A one one))
        (matAdd_congr_matEq (scaleMat_one A one one) (scaleMat_one A one one)))
  have h2w : Γ ⊢[PRAAx] matEq (matAdd w w one one) (zeroMat one one) one one := by
    unfold matEq RationalMatrixAlgebra.matEqRow
    dsimp only [w]
    ipra_enter [hi, hj] with [h2] using [subst_cell, subst_rationalEq,
      RationalBlockTriangular.subst_matAdd, RationalBlockTriangular.subst_zeroMat,
      RationalMatrixScaling.subst_scaleMat, subst_stdCol,
      RationalArithmetic.subst_add, RationalGaussianEmbedding.subst_scalarZero]
    ipra_scope [i, j] _ Δ shifting [a]
    have hi0 : Δ ⊢[PRAAx] i ≐ zero := Order.eq_zero_of_lt_one hi
    have hj0 : Δ ⊢[PRAAx] j ≐ zero := Order.eq_zero_of_lt_one hj
    have hz : Δ ⊢[PRAAx] lt (zero : PTm (n + 2)) one := le_refl one
    have hw0 : Δ ⊢[PRAAx] rationalEq (cell (scaleMat a' (stdCol one zero) one one) zero zero) a' :=
      rationalEq_trans (rationalEq_of_eq ((scaleMat_at a' (stdCol one zero) one one zero zero hz hz).eqTrans
        (multiply_congr (.eqRefl a') (stdCol_diag one zero zero hz hz (.eqRefl zero)))))
        (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_right a')) (rationalEq_recode a'))
    have hcell : Δ ⊢[PRAAx] rationalEq (cell (matAdd (scaleMat a' (stdCol one zero) one one) (scaleMat a' (stdCol one zero) one one) one one) zero zero)
        (cell (zeroMat one one) zero zero) :=
      rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ one one zero zero hz hz))
        (rationalEq_trans (rationalEq_add_congr hw0 hw0)
          (rationalEq_trans h2 (rationalEq_of_eq (zeroMat_at one one zero zero hz hz).eqSymm)))
    let W : PTm (n + 2) := matAdd (scaleMat a' (stdCol one zero) one one) (scaleMat a' (stdCol one zero) one one) one one
    let Z : PTm (n + 2) := zeroMat one one
    exact rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl W) hi0 hj0))
      (rationalEq_trans hcell (rationalEq_of_eq (cell_congr (.eqRefl Z) hi0.eqSymm hj0.eqSymm)))
  have hc := cancel_scale (Γ := Γ) Common.one_le_two
    (matEq_trans (htwo_add w)
      (matEq_trans h2w
        (matEq_trans (matEq_symm (matAdd_zero_right (zeroMat one one) one one))
          (matEq_symm (htwo_add (zeroMat one one))))))
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  have hw0 : Γ ⊢[PRAAx] rationalEq (cell w zero zero) a :=
    rationalEq_trans (rationalEq_of_eq ((scaleMat_at a (stdCol one zero) one one zero zero hz hz).eqTrans
      (multiply_congr (.eqRefl a) (stdCol_diag one zero zero hz hz (.eqRefl zero)))))
      (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_right a)) (rationalEq_recode a))
  exact rationalEq_trans (rationalEq_symm hw0)
    (rationalEq_trans (matEq_at hc hz hz) (rationalEq_of_eq (zeroMat_at one one zero zero hz hz)))

private theorem val_self_ig {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p p ≐ one := by
  have hp2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  refine val_unique_all hp2 (e := one) (c := one) ?_ ?_
  · have h1 : Γ ⊢[PRAAx] pw p one ≐ p :=
      (pw_succ p zero).eqTrans ((congrMul (pw_zero p) (.eqRefl p)).eqTrans (one_mul p))
    exact (congrMul h1 (.eqRefl one)).eqTrans (Common.mul_one_right p) |>.eqSymm
  · have h1r : Γ ⊢[PRAAx] rem one p ≐ one :=
      (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hp2)) hp2).andE₂
    exact .impI (succ_ne_zero (a := zero) (h1r.wk.eqSymm.eqTrans Prf.hyp0))

/-- No rational `B` satisfies `4 d B² = 1` when `prime d`. -/
private theorem no_rat_sqrt_d {d B : PTm n} (hp : Γ ⊢[PRAAx] prime d)
    (hB : Γ ⊢[PRAAx] rationalEq (multiply (natCode (two * two * d)) (multiply B B)) scalarOne) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hden_pos : Γ ⊢[PRAAx] le one (denominatorOf B) := denominatorOf_positive B
  have hrepB := represents_self (Γ := Γ) B
  have hrepBB := represents_multiply (Γ := Γ) B B (numeratorOf B) (numeratorOf B) (denominatorOf B) (denominatorOf B)
    hrepB hrepB
  have hrepL := represents_multiply (Γ := Γ) (natCode (two * two * d)) (multiply B B)
    (ZT.ofNat (two * two * d)) (numeratorOf B * numeratorOf B) one (denominatorOf B * denominatorOf B)
    (natCode_represents (Γ := Γ) (two * two * d)) hrepBB
  have hrepR := natCode_represents (Γ := Γ) (one : PTm n)
  have hzt := zt_eq_of_rationalEq_repr hrepL hrepR hB
  have hza := zabs_congr (ZT.toZ_eq hzt)
  have heq_nat : Γ ⊢[PRAAx] d * ((two * zabs (numeratorOf B)) * (two * zabs (numeratorOf B))) ≐
      denominatorOf B * denominatorOf B := by
    have hL : Γ ⊢[PRAAx] zabs (ZT.ofNat one * (ZT.ofNat (two * two * d) * (numeratorOf B * numeratorOf B))) ≐
        d * ((two * zabs (numeratorOf B)) * (two * zabs (numeratorOf B))) :=
      (IntOrder.zabs_mul _ _).eqTrans ((congrMul (zabs_ofNat one)
        ((IntOrder.zabs_mul _ _).eqTrans (congrMul (zabs_ofNat (two * two * d)) (IntOrder.zabs_mul _ _)))).eqTrans (by ipra_ring))
    have hR : Γ ⊢[PRAAx] zabs (ZT.ofNat (one * (denominatorOf B * denominatorOf B)) * ZT.ofNat one) ≐
        denominatorOf B * denominatorOf B :=
      (IntOrder.zabs_mul _ _).eqTrans ((congrMul (zabs_ofNat _) (zabs_ofNat one)).eqTrans (by ipra_ring))
    exact hL.eqSymm.eqTrans (hza.eqTrans hR)
  have hmul_pos : Γ ⊢[PRAAx] le one (two * zabs (numeratorOf B)) := by
    ipra_rcases zero_or_succ (zabs (numeratorOf B)) as hz | hs with [heq_nat, hden_pos]
    · have h0 : _ ⊢[PRAAx] zero ≐ denominatorOf B * denominatorOf B :=
        ((by ipra_ring : _ ⊢[PRAAx] zero ≐ d * ((two * zero) * (two * zero))).eqTrans
          (congrMul (.eqRefl d) (congrMul (congrMul (.eqRefl two) hz.eqSymm) (congrMul (.eqRefl two) hz.eqSymm)))).eqTrans heq_nat
      have h1 : _ ⊢[PRAAx] le one (denominatorOf B * denominatorOf B) :=
        Common.one_le_mul _ _ hden_pos hden_pos
      exact .botE _ (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) h0.eqSymm h1))
    · exact le_congr (.eqRefl one)
        ((by ipra_ring : _ ⊢[PRAAx] one + (one + two * pred (zabs (numeratorOf B))) ≐ two * succ (pred (zabs (numeratorOf B)))).eqTrans
          (congrMul (.eqRefl two) hs.eqSymm))
        (le_add_right one _)
  have hm_succ : Γ ⊢[PRAAx] two * zabs (numeratorOf B) ≐ succ (pred (two * zabs (numeratorOf B))) :=
    Common.pos_of_one_le hmul_pos
  have hd_succ : Γ ⊢[PRAAx] d ≐ succ (pred d) :=
    Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have hden_succ : Γ ⊢[PRAAx] denominatorOf B ≐ succ (pred (denominatorOf B)) :=
    Common.pos_of_one_le hden_pos
  have hv_l : Γ ⊢[PRAAx] val d (d * ((two * zabs (numeratorOf B)) * (two * zabs (numeratorOf B)))) ≐
      one + (val d (two * zabs (numeratorOf B)) + val d (two * zabs (numeratorOf B))) :=
    (val_mul hp hd_succ (Common.pos_mul hm_succ hm_succ)).eqTrans
      (congrAdd (val_self_ig hp) (val_mul hp hm_succ hm_succ))
  have hv_r : Γ ⊢[PRAAx] val d (denominatorOf B * denominatorOf B) ≐
      val d (denominatorOf B) + val d (denominatorOf B) :=
    val_mul hp hden_succ hden_succ
  have hpar : Γ ⊢[PRAAx] rem (one + (val d (two * zabs (numeratorOf B)) + val d (two * zabs (numeratorOf B)))) two ≐
      rem (val d (denominatorOf B) + val d (denominatorOf B)) two :=
    congrAp2 remF (hv_l.eqSymm.eqTrans ((val_congr d heq_nat).eqTrans hv_r)) (.eqRefl two)
  have hl : Γ ⊢[PRAAx] rem (one + (val d (two * zabs (numeratorOf B)) + val d (two * zabs (numeratorOf B)))) two ≐ one :=
    (rem_of_eq (by ipra_ring : Γ ⊢[PRAAx] _ ≐ one + two * val d (two * zabs (numeratorOf B)))).eqTrans
      ((Division.rem_add_mul one two _).eqTrans ((Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂))
  have hr : Γ ⊢[PRAAx] rem (val d (denominatorOf B) + val d (denominatorOf B)) two ≐ zero :=
    (rem_of_eq (by ipra_ring : Γ ⊢[PRAAx] _ ≐ zero + two * val d (denominatorOf B))).eqTrans
      ((Division.rem_add_mul zero two _).eqTrans (rem_zero two))
  exact succ_ne_zero (a := zero) (hl.eqSymm.eqTrans (hpar.eqTrans hr))

private theorem col4_decomp {k : ℕ} {Δ : List (Fm PTm k)} (v : PTm k) :
    let e0 : PTm k := stdCol (two * two) zero
    let e1 : PTm k := stdCol (two * two) one
    let e2 : PTm k := stdCol (two * two) two
    let e3 : PTm k := stdCol (two * two) (succ two)
    Δ ⊢[PRAAx] matEq v
      (matAdd
        (matAdd (scaleMat (cell v zero zero) e0 (two * two) one)
                (scaleMat (cell v one zero) e1 (two * two) one) (two * two) one)
        (matAdd (scaleMat (cell v two zero) e2 (two * two) one)
                (scaleMat (cell v (succ two) zero) e3 (two * two) one) (two * two) one)
        (two * two) one) (two * two) one := by
  intro e0 e1 e2 e3
  dsimp only [e0, e1, e2, e3]
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hz] using [subst_cell, subst_rationalEq,
    RationalBlockTriangular.subst_matAdd, RationalMatrixScaling.subst_scaleMat, subst_stdCol]
  ipra_scope [i, z] _ Θ shifting [v]
  have hz0 : Θ ⊢[PRAAx] z ≐ zero := Order.eq_zero_of_lt_one hz
  with_reducible ipra_rw [hz0] using [subst_rationalEq, subst_cell]
  have h01 : Θ ⊢[PRAAx] lt (zero : PTm (k + 2)) one := le_refl one
  have h0 : Θ ⊢[PRAAx] lt (zero : PTm (k + 2)) (two * two) := by ipra_le!
  have h1 : Θ ⊢[PRAAx] lt (one : PTm (k + 2)) (two * two) := by ipra_le!
  have h2 : Θ ⊢[PRAAx] lt (two : PTm (k + 2)) (two * two) := by ipra_le!
  have h3 : Θ ⊢[PRAAx] lt (succ two : PTm (k + 2)) (two * two) := by ipra_le!
  have ne_of_lt' {Θ' : List (Fm PTm (k + 2))} {a b : PTm (k + 2)} (h : Θ' ⊢[PRAAx] lt a b) : Θ' ⊢[PRAAx] neg (a ≐ b) := Common.ne_of_lt h
  have hstep (r : PTm (k + 2)) (hr : Θ ⊢[PRAAx] lt r (two * two)) (j : PTm (k + 2)) (hj : Θ ⊢[PRAAx] lt j (two * two)) :
      Θ ⊢[PRAAx] rationalEq (cell (scaleMat (cell v' r zero) (stdCol (two * two) r) (two * two) one) j zero)
        (multiply (cell v' r zero) (cell (stdCol (two * two) r) j zero)) :=
    rationalEq_of_eq (scaleMat_at _ _ (two * two) one j zero hj h01)
  have heval_sum : Θ ⊢[PRAAx] rationalEq
      (cell (matAdd
        (matAdd (scaleMat (cell v' zero zero) (stdCol (two * two) zero) (two * two) one)
                (scaleMat (cell v' one zero) (stdCol (two * two) one) (two * two) one) (two * two) one)
        (matAdd (scaleMat (cell v' two zero) (stdCol (two * two) two) (two * two) one)
                (scaleMat (cell v' (succ two) zero) (stdCol (two * two) (succ two)) (two * two) one) (two * two) one)
        (two * two) one) i zero)
      (add (add (multiply (cell v' zero zero) (cell (stdCol (two * two) zero) i zero))
                (multiply (cell v' one zero) (cell (stdCol (two * two) one) i zero)))
           (add (multiply (cell v' two zero) (cell (stdCol (two * two) two) i zero))
                (multiply (cell v' (succ two) zero) (cell (stdCol (two * two) (succ two)) i zero)))) :=
    rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one i zero hi h01))
      (rationalEq_add_congr
        (rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one i zero hi h01))
          (rationalEq_add_congr (hstep zero h0 i hi) (hstep one h1 i hi)))
        (rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one i zero hi h01))
          (rationalEq_add_congr (hstep two h2 i hi) (hstep (succ two) h3 i hi))))
  have hmul_eq {Θ' : List (Fm PTm (k + 2))} (a b : PTm (k + 2)) (hb : Θ' ⊢[PRAAx] lt b (two * two)) (hab : Θ' ⊢[PRAAx] a ≐ b) :
      Θ' ⊢[PRAAx] rationalEq (multiply (cell v' b zero) (cell (stdCol (two * two) b) a zero)) (cell v' b zero) :=
    rationalEq_trans (rationalEq_of_eq ((multiply_congr (.eqRefl _) (stdCol_diag (two * two) b a (lt_congr hab.eqSymm (.eqRefl _) hb) hb hab)).eqTrans
      (RationalDivision.multiply_one_right _))) (rationalEq_recode _)
  have hmul_ne {Θ' : List (Fm PTm (k + 2))} (a b : PTm (k + 2)) (ha : Θ' ⊢[PRAAx] lt a (two * two)) (hb : Θ' ⊢[PRAAx] lt b (two * two)) (hne : Θ' ⊢[PRAAx] neg (a ≐ b)) :
      Θ' ⊢[PRAAx] rationalEq (multiply (cell v' b zero) (cell (stdCol (two * two) b) a zero)) scalarZero :=
    rationalEq_of_eq ((multiply_congr (.eqRefl _) (stdCol_off (two * two) b a ha hb hne)).eqTrans
      (RationalDivision.multiply_zero_right _))
  refine rationalEq_symm (rationalEq_trans heval_sum ?_)
  ipra_rcases lt_four_cases_ig hi as h_0 | h_1 | h_2 | h_3 with [h0, h1, h2, h3, hi]
  · have t0 := hmul_eq i zero h0 h_0
    have t1 := hmul_ne i one hi h1 (.impI (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (zero : PTm (k + 2)) one) |>.wk.impE (h_0.wk.eqSymm.eqTrans Prf.hyp0)))
    have t2 := hmul_ne i two hi h2 (.impI (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (zero : PTm (k + 2)) two) |>.wk.impE (h_0.wk.eqSymm.eqTrans Prf.hyp0)))
    have t3 := hmul_ne i (succ two) hi h3 (.impI (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (zero : PTm (k + 2)) (succ two)) |>.wk.impE (h_0.wk.eqSymm.eqTrans Prf.hyp0)))
    have hsum := rationalEq_trans (rationalEq_add_congr (rationalEq_add_congr t0 t1) (rationalEq_add_congr t2 t3))
      (rationalEq_trans (rationalEq_add_congr (rationalEq_add_zero_right _) (rationalEq_add_zero_right _))
        (rationalEq_add_zero_right _))
    exact rationalEq_trans hsum (rationalEq_of_eq (cell_congr (.eqRefl _) h_0.eqSymm (.eqRefl _)))
  · have t0 := hmul_ne i zero hi h0 (.impI (Order.ne_symm (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (zero : PTm (k + 2)) one)) |>.wk.impE (h_1.wk.eqSymm.eqTrans Prf.hyp0)))
    have t1 := hmul_eq i one h1 h_1
    have t2 := hmul_ne i two hi h2 (.impI (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (one : PTm (k + 2)) two) |>.wk.impE (h_1.wk.eqSymm.eqTrans Prf.hyp0)))
    have t3 := hmul_ne i (succ two) hi h3 (.impI (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (one : PTm (k + 2)) (succ two)) |>.wk.impE (h_1.wk.eqSymm.eqTrans Prf.hyp0)))
    have hsum := rationalEq_trans (rationalEq_add_congr (rationalEq_add_congr t0 t1) (rationalEq_add_congr t2 t3))
      (rationalEq_trans (rationalEq_add_congr (rationalEq_add_zero_left _) (rationalEq_add_zero_right _))
        (rationalEq_add_zero_right _))
    exact rationalEq_trans hsum (rationalEq_of_eq (cell_congr (.eqRefl _) h_1.eqSymm (.eqRefl _)))
  · have t0 := hmul_ne i zero hi h0 (.impI (Order.ne_symm (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (zero : PTm (k + 2)) two)) |>.wk.impE (h_2.wk.eqSymm.eqTrans Prf.hyp0)))
    have t1 := hmul_ne i one hi h1 (.impI (Order.ne_symm (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (one : PTm (k + 2)) two)) |>.wk.impE (h_2.wk.eqSymm.eqTrans Prf.hyp0)))
    have t2 := hmul_eq i two h2 h_2
    have t3 := hmul_ne i (succ two) hi h3 (.impI (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (two : PTm (k + 2)) (succ two)) |>.wk.impE (h_2.wk.eqSymm.eqTrans Prf.hyp0)))
    have hsum := rationalEq_trans (rationalEq_add_congr (rationalEq_add_congr t0 t1) (rationalEq_add_congr t2 t3))
      (rationalEq_trans (rationalEq_add_congr (rationalEq_add_zero_left _) (rationalEq_add_zero_right _))
        (rationalEq_add_zero_left _))
    exact rationalEq_trans hsum (rationalEq_of_eq (cell_congr (.eqRefl _) h_2.eqSymm (.eqRefl _)))
  · have t0 := hmul_ne i zero hi h0 (.impI (Order.ne_symm (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (zero : PTm (k + 2)) (succ two))) |>.wk.impE (h_3.wk.eqSymm.eqTrans Prf.hyp0)))
    have t1 := hmul_ne i one hi h1 (.impI (Order.ne_symm (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (one : PTm (k + 2)) (succ two))) |>.wk.impE (h_3.wk.eqSymm.eqTrans Prf.hyp0)))
    have t2 := hmul_ne i two hi h2 (.impI (Order.ne_symm (ne_of_lt' (by ipra_le! : _ ⊢[PRAAx] lt (two : PTm (k + 2)) (succ two))) |>.wk.impE (h_3.wk.eqSymm.eqTrans Prf.hyp0)))
    have t3 := hmul_eq i (succ two) h3 h_3
    have hsum := rationalEq_trans (rationalEq_add_congr (rationalEq_add_congr t0 t1) (rationalEq_add_congr t2 t3))
      (rationalEq_trans (rationalEq_add_congr (rationalEq_add_zero_left _) (rationalEq_add_zero_left _))
        (rationalEq_add_zero_left _))
    exact rationalEq_trans hsum (rationalEq_of_eq (cell_congr (.eqRefl _) h_3.eqSymm (.eqRefl _)))

private theorem genus_conj_kills_mid {k : ℕ} {Δ : List (Fm PTm k)} {d v : PTm k}
    (fix : Δ ⊢[PRAAx] matEq
      (matMul (imaginaryGenusTraceOrder d).C v (two * two) (two * two) one) v (two * two) one) :
    let e0 : PTm k := stdCol (two * two) zero
    let e3 : PTm k := stdCol (two * two) (succ two)
    Δ ⊢[PRAAx] matEq v
      (matAdd (scaleMat (cell v zero zero) e0 (two * two) one)
              (scaleMat (cell v (succ two) zero) e3 (two * two) one) (two * two) one) (two * two) one := by
  intro e0 e3
  let L' := imaginaryGenusTraceOrder d
  let e1 : PTm k := stdCol (two * two) one
  let e2 : PTm k := stdCol (two * two) two
  let c0 := cell v zero zero
  let c1 := cell v one zero
  let c2 := cell v two zero
  let c3 := cell v (succ two) zero
  have h01 : Δ ⊢[PRAAx] lt (zero : PTm k) one := le_refl one
  have h0 : Δ ⊢[PRAAx] lt (zero : PTm k) (two * two) := by ipra_le!
  have h1 : Δ ⊢[PRAAx] lt (one : PTm k) (two * two) := by ipra_le!
  have h2 : Δ ⊢[PRAAx] lt (two : PTm k) (two * two) := by ipra_le!
  have h3 : Δ ⊢[PRAAx] lt (succ two : PTm k) (two * two) := by ipra_le!
  have hCe0 : Δ ⊢[PRAAx] matEq (matMul L'.C e0 (two * two) (two * two) one) e0 (two * two) one := by
    have idx0 : Δ ⊢[PRAAx] (zero : PTm k) * two + zero ≐ zero := by ipra_ring
    have he := stdCol_idx_eq (two * two) idx0
    exact matEq_trans (matMul_congr_right L'.C (two * two) (two * two) one (matEq_symm he))
      (matEq_trans (genus_conj_stdCol (Γ := Δ) low low pureConj_e0_ig pureConj_e0_ig)
        (matEq_trans (kron_stdCol_eq_stdCol (Γ := Δ) low low) he))
  have hCe1 : Δ ⊢[PRAAx] matEq (matMul L'.C e1 (two * two) (two * two) one) (matNeg e1 (two * two) one) (two * two) one := by
    have idx1 : Δ ⊢[PRAAx] (zero : PTm k) * two + one ≐ one := by ipra_ring
    have he := stdCol_idx_eq (two * two) idx1
    exact matEq_trans (matMul_congr_right L'.C (two * two) (two * two) one (matEq_symm he))
      (matEq_trans (genus_conj_stdCol (Γ := Δ) low high pureConj_e0_ig pureConj_e1_ig)
        (matEq_trans (matKron_neg_right_col (stdCol two zero) (stdCol two one))
          (matNeg_congr_matEq (matEq_trans (kron_stdCol_eq_stdCol (Γ := Δ) low high) he))))
  have hCe2 : Δ ⊢[PRAAx] matEq (matMul L'.C e2 (two * two) (two * two) one) (matNeg e2 (two * two) one) (two * two) one := by
    have idx2 : Δ ⊢[PRAAx] (one : PTm k) * two + zero ≐ two := by ipra_ring
    have he := stdCol_idx_eq (two * two) idx2
    exact matEq_trans (matMul_congr_right L'.C (two * two) (two * two) one (matEq_symm he))
      (matEq_trans (genus_conj_stdCol (Γ := Δ) high low pureConj_e1_ig pureConj_e0_ig)
        (matEq_trans (matKron_neg_left_col (stdCol two one) (stdCol two zero))
          (matNeg_congr_matEq (matEq_trans (kron_stdCol_eq_stdCol (Γ := Δ) high low) he))))
  have hCe3 : Δ ⊢[PRAAx] matEq (matMul L'.C e3 (two * two) (two * two) one) e3 (two * two) one := by
    have idx3 : Δ ⊢[PRAAx] (one : PTm k) * two + one ≐ succ two := by ipra_ring
    have he := stdCol_idx_eq (two * two) idx3
    exact matEq_trans (matMul_congr_right L'.C (two * two) (two * two) one (matEq_symm he))
      (matEq_trans (genus_conj_stdCol (Γ := Δ) high high pureConj_e1_ig pureConj_e1_ig)
        (matEq_trans (matKron_neg_left_col (stdCol two one) (matNeg (stdCol two one) two one))
          (matEq_trans (matNeg_congr_matEq (matKron_neg_right_col (stdCol two one) (stdCol two one)))
            (matEq_trans (matNeg_neg (matKron (stdCol two one) (stdCol two one) two one two one) (two * two) one)
              (matEq_trans (kron_stdCol_eq_stdCol (Γ := Δ) high high) he)))))
  have hstep_pos (a i : PTm k) (hCi : Δ ⊢[PRAAx] matEq (matMul L'.C i (two * two) (two * two) one) i (two * two) one) :
      Δ ⊢[PRAAx] matEq (matMul L'.C (scaleMat a i (two * two) one) (two * two) (two * two) one) (scaleMat a i (two * two) one) (two * two) one :=
    matEq_trans (scaleMat_mul_left a L'.C i (two * two) (two * two) one)
      (scaleMat_congr_matEq (rationalEq_refl a) hCi)
  have hstep_neg (a i : PTm k) (hCi : Δ ⊢[PRAAx] matEq (matMul L'.C i (two * two) (two * two) one) (matNeg i (two * two) one) (two * two) one) :
      Δ ⊢[PRAAx] matEq (matMul L'.C (scaleMat a i (two * two) one) (two * two) (two * two) one) (matNeg (scaleMat a i (two * two) one) (two * two) one) (two * two) one :=
    matEq_trans (scaleMat_mul_left a L'.C i (two * two) (two * two) one)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl a) hCi) (scaleMat_neg a i (two * two) one))
  let W := matAdd
    (matAdd (scaleMat c0 e0 (two * two) one) (matNeg (scaleMat c1 e1 (two * two) one) (two * two) one) (two * two) one)
    (matAdd (matNeg (scaleMat c2 e2 (two * two) one) (two * two) one) (scaleMat c3 e3 (two * two) one) (two * two) one)
    (two * two) one
  have hCv : Δ ⊢[PRAAx] matEq (matMul L'.C v (two * two) (two * two) one) W (two * two) one :=
    matEq_trans (matMul_congr_right L'.C (two * two) (two * two) one (col4_decomp v))
      (matEq_trans (matMul_add_right L'.C _ _ (two * two) (two * two) one)
        (matAdd_congr_matEq
          (matEq_trans (matMul_add_right L'.C _ _ (two * two) (two * two) one)
            (matAdd_congr_matEq (hstep_pos c0 e0 hCe0) (hstep_neg c1 e1 hCe1)))
          (matEq_trans (matMul_add_right L'.C _ _ (two * two) (two * two) one)
            (matAdd_congr_matEq (hstep_neg c2 e2 hCe2) (hstep_pos c3 e3 hCe3)))))
  have hCv_eq_v : Δ ⊢[PRAAx] matEq W v (two * two) one := matEq_trans (matEq_symm hCv) fix
  have hne' {a b : PTm k} (h : Δ ⊢[PRAAx] lt a b) : Δ ⊢[PRAAx] neg (a ≐ b) := Common.ne_of_lt h
  have hc1_neg : Δ ⊢[PRAAx] rationalEq (negative c1) c1 := by
    have h0e := rationalEq_of_eq ((scaleMat_at c0 e0 (two * two) one one zero h1 h01).eqTrans
      ((multiply_congr (.eqRefl c0) (stdCol_off (two * two) zero one h1 h0 (Order.ne_symm (hne' (by ipra_le!))))).eqTrans
        (RationalDivision.multiply_zero_right c0)))
    have h1e := rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matNeg_at (scaleMat c1 e1 (two * two) one) (two * two) one one zero h1 h01))
      (rationalEq_negative_congr (rationalEq_trans (rationalEq_of_eq ((scaleMat_at c1 e1 (two * two) one one zero h1 h01).eqTrans
        ((multiply_congr (.eqRefl c1) (stdCol_diag (two * two) one one h1 h1 (.eqRefl one))).eqTrans
          (RationalDivision.multiply_one_right c1)))) (rationalEq_recode c1)))
    have h2e := rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matNeg_at (scaleMat c2 e2 (two * two) one) (two * two) one one zero h1 h01))
      (rationalEq_trans (rationalEq_negative_congr (rationalEq_of_eq ((scaleMat_at c2 e2 (two * two) one one zero h1 h01).eqTrans
        ((multiply_congr (.eqRefl c2) (stdCol_off (two * two) two one h1 h2 (hne' (by ipra_le!)))).eqTrans
          (RationalDivision.multiply_zero_right c2)))))
        (rationalEq_of_eq (by ipra_natcode : Δ ⊢[PRAAx] negative scalarZero ≐ scalarZero)))
    have h3e := rationalEq_of_eq ((scaleMat_at c3 e3 (two * two) one one zero h1 h01).eqTrans
      ((multiply_congr (.eqRefl c3) (stdCol_off (two * two) (succ two) one h1 h3 (hne' (by ipra_le!)))).eqTrans
        (RationalDivision.multiply_zero_right c3)))
    have hsum := rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one one zero h1 h01))
      (rationalEq_add_congr
        (rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one one zero h1 h01))
          (rationalEq_add_congr h0e h1e))
        (rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one one zero h1 h01))
          (rationalEq_add_congr h2e h3e)))
    have hsum' := rationalEq_trans hsum
      (rationalEq_trans (rationalEq_add_congr (rationalEq_add_zero_left _) (rationalEq_add_zero_left _))
        (rationalEq_add_zero_right _))
    exact rationalEq_trans (rationalEq_symm hsum') (matEq_at hCv_eq_v h1 h01)
  have hc2_neg : Δ ⊢[PRAAx] rationalEq (negative c2) c2 := by
    have h0e := rationalEq_of_eq ((scaleMat_at c0 e0 (two * two) one two zero h2 h01).eqTrans
      ((multiply_congr (.eqRefl c0) (stdCol_off (two * two) zero two h2 h0 (Order.ne_symm (hne' (by ipra_le!))))).eqTrans
        (RationalDivision.multiply_zero_right c0)))
    have h1e := rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matNeg_at (scaleMat c1 e1 (two * two) one) (two * two) one two zero h2 h01))
      (rationalEq_trans (rationalEq_negative_congr (rationalEq_of_eq ((scaleMat_at c1 e1 (two * two) one two zero h2 h01).eqTrans
        ((multiply_congr (.eqRefl c1) (stdCol_off (two * two) one two h2 h1 (Order.ne_symm (hne' (by ipra_le!))))).eqTrans
          (RationalDivision.multiply_zero_right c1)))))
        (rationalEq_of_eq (by ipra_natcode : Δ ⊢[PRAAx] negative scalarZero ≐ scalarZero)))
    have h2e := rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matNeg_at (scaleMat c2 e2 (two * two) one) (two * two) one two zero h2 h01))
      (rationalEq_negative_congr (rationalEq_trans (rationalEq_of_eq ((scaleMat_at c2 e2 (two * two) one two zero h2 h01).eqTrans
        ((multiply_congr (.eqRefl c2) (stdCol_diag (two * two) two two h2 h2 (.eqRefl two))).eqTrans
          (RationalDivision.multiply_one_right c2)))) (rationalEq_recode c2)))
    have h3e := rationalEq_of_eq ((scaleMat_at c3 e3 (two * two) one two zero h2 h01).eqTrans
      ((multiply_congr (.eqRefl c3) (stdCol_off (two * two) (succ two) two h2 h3 (hne' (by ipra_le!)))).eqTrans
        (RationalDivision.multiply_zero_right c3)))
    have hsum := rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one two zero h2 h01))
      (rationalEq_add_congr
        (rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one two zero h2 h01))
          (rationalEq_add_congr h0e h1e))
        (rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one two zero h2 h01))
          (rationalEq_add_congr h2e h3e)))
    have hsum' := rationalEq_trans hsum
      (rationalEq_trans (rationalEq_add_congr (rationalEq_add_zero_left _) (rationalEq_add_zero_right _))
        (rationalEq_add_zero_left _))
    exact rationalEq_trans (rationalEq_symm hsum') (matEq_at hCv_eq_v h2 h01)
  have hc1z : Δ ⊢[PRAAx] rationalEq c1 scalarZero := ratEq_zero_of_neg_eq hc1_neg
  have hc2z : Δ ⊢[PRAAx] rationalEq c2 scalarZero := ratEq_zero_of_neg_eq hc2_neg
  exact matEq_trans (col4_decomp v)
    (matAdd_congr_matEq
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ (two * two) one)
        (matEq_trans (scaleMat_congr_matEq hc1z (matEq_refl e1 (two * two) one)) (scale_zero e1 (two * two) one)))
        (matAdd_zero_right _ (two * two) one))
      (matEq_trans (matAdd_congr_matEq
        (matEq_trans (scaleMat_congr_matEq hc2z (matEq_refl e2 (two * two) one)) (scale_zero e2 (two * two) one))
        (matEq_refl _ (two * two) one))
        (matAdd_zero_left _ (two * two) one)))

private theorem alg_e03_sq_eq {k : ℕ} {Δ : List (Fm PTm k)} {E a h e0 e3 dCode c0 c3 : PTm k}
    (s : Δ ⊢[PRAAx] isCommRatAlg E a h)
    (he0_mul : ∀ X : PTm k, Δ ⊢[PRAAx] matEq (algMul E h e0 X) X h one)
    (he3_sq : Δ ⊢[PRAAx] matEq (algMul E h e3 e3) (scaleMat dCode e0 h one) h one) :
    let u0 := scaleMat c0 e0 h one
    let u3 := scaleMat c3 e3 h one
    Δ ⊢[PRAAx] matEq (algMul E h (matAdd u0 u3 h one) (matAdd u0 u3 h one))
      (matAdd (scaleMat (add (multiply c0 c0) (multiply dCode (multiply c3 c3))) e0 h one)
              (scaleMat (multiply (natCode two) (multiply c0 c3)) e3 h one) h one) h one := by
  intro u0 u3
  have h00 : Δ ⊢[PRAAx] matEq (algMul E h u0 u0) (scaleMat (multiply c0 c0) e0 h one) h one :=
    matEq_trans (matMul_congr_left u0 h h one (regRep_scale c0 E h e0))
      (matEq_trans (scaleMat_mul_right c0 (regRep E h e0) u0 h h one)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl c0) (he0_mul u0))
          (scaleMat_scaleMat c0 c0 e0 h one)))
  have h03 : Δ ⊢[PRAAx] matEq (algMul E h u0 u3) (scaleMat (multiply c0 c3) e3 h one) h one :=
    matEq_trans (matMul_congr_left u3 h h one (regRep_scale c0 E h e0))
      (matEq_trans (scaleMat_mul_right c0 (regRep E h e0) u3 h h one)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl c0) (he0_mul u3))
          (scaleMat_scaleMat c0 c3 e3 h one)))
  have h30 : Δ ⊢[PRAAx] matEq (algMul E h u3 u0) (scaleMat (multiply c0 c3) e3 h one) h one :=
    matEq_trans (algMul_comm s u3 u0) h03
  have h33 : Δ ⊢[PRAAx] matEq (algMul E h u3 u3) (scaleMat (multiply dCode (multiply c3 c3)) e0 h one) h one :=
    matEq_trans (matMul_congr_left u3 h h one (regRep_scale c3 E h e3))
      (matEq_trans (scaleMat_mul_right c3 (regRep E h e3) u3 h h one)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl c3) (scaleMat_mul_left c3 (regRep E h e3) e3 h h one))
          (matEq_trans (scaleMat_scaleMat c3 c3 (algMul E h e3 e3) h one)
            (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (multiply c3 c3)) he3_sq)
              (matEq_trans (scaleMat_scaleMat (multiply c3 c3) dCode e0 h one)
                (scaleMat_congr_matEq (rationalEq_of_eq (RationalAlgebra.multiply_commutative (multiply c3 c3) dCode)) (matEq_refl e0 h one)))))))
  let sum03 := matAdd u0 u3 h one
  let A00 := scaleMat (multiply c0 c0) e0 h one
  let A03 := scaleMat (multiply c0 c3) e3 h one
  let A33 := scaleMat (multiply dCode (multiply c3 c3)) e0 h one
  have hexp : Δ ⊢[PRAAx] matEq (algMul E h sum03 sum03)
      (matAdd (matAdd A00 A03 h one) (matAdd A03 A33 h one) h one) h one :=
    matEq_trans (matMul_congr_left sum03 h h one (regRep_add E h u0 u3))
      (matEq_trans (matMul_add_left (regRep E h u0) (regRep E h u3) sum03 h h one)
        (matAdd_congr_matEq
          (matEq_trans (matMul_add_right (regRep E h u0) u0 u3 h h one) (matAdd_congr_matEq h00 h03))
          (matEq_trans (matMul_add_right (regRep E h u3) u0 u3 h h one) (matAdd_congr_matEq h30 h33))))
  have hmid : Δ ⊢[PRAAx] matEq (matAdd A03 (matAdd A03 A33 h one) h one)
      (matAdd A33 (matAdd A03 A03 h one) h one) h one :=
    matEq_trans (matEq_symm (matAdd_assoc A03 A03 A33 h one))
      (matEq_trans (matAdd_comm (matAdd A03 A03 h one) A33 h one)
        (matEq_refl _ h one))
  have hrearr : Δ ⊢[PRAAx] matEq
      (matAdd (matAdd A00 A03 h one) (matAdd A03 A33 h one) h one)
      (matAdd (matAdd A00 A33 h one) (matAdd A03 A03 h one) h one) h one :=
    matEq_trans (matAdd_assoc A00 A03 (matAdd A03 A33 h one) h one)
      (matEq_trans (matAdd_congr_matEq (matEq_refl A00 h one) hmid)
        (matEq_symm (matAdd_assoc A00 A33 (matAdd A03 A03 h one) h one)))
  have hsum_e3 : Δ ⊢[PRAAx] matEq (matAdd A03 A03 h one)
      (scaleMat (multiply (natCode two) (multiply c0 c3)) e3 h one) h one :=
    matEq_trans (matAdd_congr_matEq (matEq_symm (scaleMat_one A03 h one)) (matEq_symm (scaleMat_one A03 h one)))
      (matEq_trans (nat_scale_add one one A03 h one)
        (matEq_trans (nat_scale_congr A03 h one (by ipra_ring : Δ ⊢[PRAAx] one + one ≐ two))
          (scaleMat_scaleMat (natCode two) (multiply c0 c3) e3 h one)))
  exact matEq_trans hexp (matEq_trans hrearr
    (matAdd_congr_matEq (scalar_add (multiply c0 c0) (multiply dCode (multiply c3 c3)) e0 h one) hsum_e3))

private theorem genus_e03_sq_eq {k : ℕ} {Δ : List (Fm PTm k)} {d c0 c3 : PTm k}
    (s : Δ ⊢[PRAAx] isCommRatAlg (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).a (two * two)) :
    let L' := imaginaryGenusTraceOrder d
    let e0 : PTm k := stdCol (two * two) zero
    let e3 : PTm k := stdCol (two * two) (succ two)
    let u0 := scaleMat c0 e0 (two * two) one
    let u3 := scaleMat c3 e3 (two * two) one
    Δ ⊢[PRAAx] matEq (algMul L'.E (two * two) (matAdd u0 u3 (two * two) one) (matAdd u0 u3 (two * two) one))
      (matAdd (scaleMat (add (multiply c0 c0) (multiply (natCode d) (multiply c3 c3))) e0 (two * two) one)
              (scaleMat (multiply (natCode two) (multiply c0 c3)) e3 (two * two) one) (two * two) one) (two * two) one := by
  intro L' e0 e3 _ _
  have hunit := imaginaryGenus_unit_eq (Γ := Δ) d
  have he0_mul (X : PTm k) : Δ ⊢[PRAAx] matEq (algMul L'.E (two * two) e0 X) X (two * two) one :=
    matEq_trans (matMul_congr_left X (two * two) (two * two) one (regRep_congr_matEq (E := L'.E) (matEq_symm hunit)))
      (matEq_trans (matMul_congr_left X (two * two) (two * two) one s.andE₁.andE₂.andE₁) (matMul_id_left X (two * two) one))
  exact alg_e03_sq_eq s he0_mul (genus_e3_sq (Γ := Δ) d)

private theorem genus_e03_coords_contradiction {k : ℕ} {Δ : List (Fm PTm k)} {d c0 c3 : PTm k}
    (hp : Δ ⊢[PRAAx] prime d)
    (hcoord0 : Δ ⊢[PRAAx] rationalEq (add (multiply c0 c0) (multiply (natCode d) (multiply c3 c3))) c0)
    (hcoord3 : Δ ⊢[PRAAx] rationalEq (multiply (natCode two) (multiply c0 c3)) c3)
    (hnz : Δ ⊢[PRAAx] RationalPrimeValuation.nonzero c3) :
    Δ ⊢[PRAAx] Fm.bot := by
  have h2c0 : Δ ⊢[PRAAx] rationalEq (multiply (natCode two) c0) scalarOne := by
    have hm := rationalEq_multiply_congr hcoord3 (rationalEq_refl (reciprocal c3))
    exact rationalEq_trans (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_right (multiply (natCode two) c0))) (rationalEq_recode (multiply (natCode two) c0))))
      (rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl (multiply (natCode two) c0)) (multiply_reciprocal_right c3 hnz)).eqSymm)
        (rationalEq_trans (rationalEq_of_eq (RationalAlgebra.multiply_associative (multiply (natCode two) c0) c3 (reciprocal c3)).eqSymm)
          (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq (RationalAlgebra.multiply_associative (natCode two) c0 c3)) (rationalEq_refl (reciprocal c3)))
            (rationalEq_trans hm (rationalEq_of_eq (multiply_reciprocal_right c3 hnz))))))
  have h4_eq : Δ ⊢[PRAAx] rationalEq (add (multiply (multiply (natCode two) c0) (multiply (natCode two) c0))
      (multiply (natCode (two * two * d)) (multiply c3 c3))) (multiply (natCode two) (multiply (natCode two) c0)) := by
    have hm := rationalEq_multiply_congr (rationalEq_refl (natCode (two * two))) hcoord0
    have h4d : Δ ⊢[PRAAx] multiply (natCode (two * two)) (natCode d) ≐ natCode (two * two * d) :=
      natCode_multiply (two * two) d
    have hL1 : Δ ⊢[PRAAx] rationalEq
        (multiply (natCode (two * two)) (add (multiply c0 c0) (multiply (natCode d) (multiply c3 c3))))
        (add (multiply (natCode (two * two)) (multiply c0 c0))
             (multiply (natCode (two * two)) (multiply (natCode d) (multiply c3 c3)))) :=
      rationalEq_of_eq (RationalAlgebra.multiply_add (natCode (two * two)) (multiply c0 c0) (multiply (natCode d) (multiply c3 c3)))
    have h22 : Δ ⊢[PRAAx] multiply (natCode two) (natCode two) ≐ natCode (two * two) :=
      natCode_multiply two two
    have hterm0 : Δ ⊢[PRAAx] multiply (natCode (two * two)) (multiply c0 c0) ≐
        multiply (multiply (natCode two) c0) (multiply (natCode two) c0) :=
      (multiply_congr h22.eqSymm (.eqRefl (multiply c0 c0))).eqTrans
        ((RationalAlgebra.multiply_associative (natCode two) (natCode two) (multiply c0 c0)).eqTrans
          ((multiply_congr (.eqRefl (natCode two))
            ((RationalAlgebra.multiply_associative (natCode two) c0 c0).eqSymm.eqTrans
              ((multiply_congr (RationalAlgebra.multiply_commutative (natCode two) c0) (.eqRefl c0)).eqTrans
                (RationalAlgebra.multiply_associative c0 (natCode two) c0)))).eqTrans
            (RationalAlgebra.multiply_associative (natCode two) c0 (multiply (natCode two) c0)).eqSymm))
    have hterm1 : Δ ⊢[PRAAx] multiply (natCode (two * two)) (multiply (natCode d) (multiply c3 c3)) ≐
        multiply (natCode (two * two * d)) (multiply c3 c3) :=
      (RationalAlgebra.multiply_associative (natCode (two * two)) (natCode d) (multiply c3 c3)).eqSymm.eqTrans
        (multiply_congr h4d (.eqRefl (multiply c3 c3)))
    have hR : Δ ⊢[PRAAx] multiply (natCode (two * two)) c0 ≐ multiply (natCode two) (multiply (natCode two) c0) :=
      (multiply_congr h22.eqSymm (.eqRefl c0)).eqTrans (RationalAlgebra.multiply_associative (natCode two) (natCode two) c0)
    exact rationalEq_trans (rationalEq_of_eq (RationalAlgebra.add_congr hterm0.eqSymm hterm1.eqSymm))
      (rationalEq_trans (rationalEq_symm hL1) (rationalEq_trans hm (rationalEq_of_eq hR)))
  let X := multiply (natCode (two * two * d)) (multiply c3 c3)
  have h1_plus : Δ ⊢[PRAAx] rationalEq (add scalarOne X) (natCode two) :=
    rationalEq_trans
      (rationalEq_add_congr (rationalEq_trans (rationalEq_of_eq (by ipra_natcode : Δ ⊢[PRAAx] scalarOne ≐ multiply scalarOne scalarOne))
        (rationalEq_multiply_congr (rationalEq_symm h2c0) (rationalEq_symm h2c0))) (rationalEq_refl X))
      (rationalEq_trans h4_eq
        (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (natCode two)) h2c0)
          (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_right (natCode two))) (rationalEq_recode (natCode two)))))
  have hs := RationalDivision.rationalEq_subtract_congr h1_plus (rationalEq_refl scalarOne)
  have hL : Δ ⊢[PRAAx] rationalEq (RationalDivision.subtract (add scalarOne X) scalarOne) X :=
    rationalEq_trans
      (rationalEq_of_eq (by
        unfold RationalDivision.subtract
        exact (RationalAlgebra.add_congr (RationalAlgebra.add_commutative scalarOne X) (.eqRefl (negative scalarOne))).eqTrans
          ((RationalAlgebra.add_associative X scalarOne (negative scalarOne)).eqTrans
            (RationalAlgebra.add_congr (.eqRefl X) (RationalDivision.subtract_self scalarOne)))))
      (rationalEq_add_zero_right X)
  have hR : Δ ⊢[PRAAx] rationalEq (RationalDivision.subtract (natCode two) scalarOne) scalarOne :=
    rationalEq_of_eq (by unfold RationalDivision.subtract; ipra_natcode)
  exact no_rat_sqrt_d hp (rationalEq_trans (rationalEq_symm hL) (rationalEq_trans hs hR))

private theorem imaginaryGenus_trivialIdempotent {k : ℕ} {Δ : List (Fm PTm k)} {d P : PTm k}
    (hp : Δ ⊢[PRAAx] prime d)
    (piv : Δ ⊢[PRAAx] RationalSymmetricFactorization.positivePivots
      (basisTraceGram (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).C (two * two)) (two * two))
    (reg : Δ ⊢[PRAAx] RationalStarAlgebraTraceForm.inRegAlg (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).a (two * two) P)
    (idem : Δ ⊢[PRAAx] RationalIndependentColumns.idempotent P (two * two)) :
    Δ ⊢[PRAAx] RationalImageProjector.trivialIdempotent P (two * two) := by
  let L' := imaginaryGenusTraceOrder d
  have s : Δ ⊢[PRAAx] isStarAlg L'.E L'.a L'.C (two * two) :=
    (imaginaryGenus_valid (le_trans Common.one_le_two hp.andE₁)).andE₂.andE₁
  let e0 : PTm k := stdCol (two * two) zero
  let e3 : PTm k := stdCol (two * two) (succ two)
  let v : PTm k := algCoords P L'.a (two * two)
  let c0 := cell v zero zero
  let c3 := cell v (succ two) zero
  have h01 : Δ ⊢[PRAAx] lt (zero : PTm k) one := le_refl one
  have h0 : Δ ⊢[PRAAx] lt (zero : PTm k) (two * two) := by ipra_le!
  have h3 : Δ ⊢[PRAAx] lt (succ two : PTm k) (two * two) := by ipra_le!
  have fix : Δ ⊢[PRAAx] matEq (matMul L'.C v (two * two) (two * two) one) v (two * two) one :=
    fixed_coordinates s piv reg idem
  have hv_red : Δ ⊢[PRAAx] matEq v
      (matAdd (scaleMat c0 e0 (two * two) one) (scaleMat c3 e3 (two * two) one) (two * two) one) (two * two) one :=
    genus_conj_kills_mid fix
  let R := regRep L'.E (two * two) v
  have hRR : Δ ⊢[PRAAx] matEq (matMul R R (two * two) (two * two) (two * two)) R (two * two) (two * two) :=
    matEq_trans (matMul_congr_left R (two * two) (two * two) (two * two) (matEq_symm reg))
      (matEq_trans (matMul_congr_right P (two * two) (two * two) (two * two) (matEq_symm reg))
        (matEq_trans idem reg))
  have hP_vv : Δ ⊢[PRAAx] matEq (algMul L'.E (two * two) v v) v (two * two) one :=
    matEq_trans (matMul_congr_right R (two * two) (two * two) one (matMul_congr_left L'.a (two * two) (two * two) one reg))
      (matEq_trans (matEq_symm (matMul_assoc R R L'.a (two * two) (two * two) (two * two) one))
        (matEq_trans (matMul_congr_left L'.a (two * two) (two * two) one hRR)
          (matMul_congr_left L'.a (two * two) (two * two) one (matEq_symm reg))))
  have htwo_e03 := genus_e03_sq_eq (c0 := c0) (c3 := c3) s.andE₁
  have hcoeff_eq : Δ ⊢[PRAAx] matEq
      (matAdd (scaleMat (add (multiply c0 c0) (multiply (natCode d) (multiply c3 c3))) e0 (two * two) one)
              (scaleMat (multiply (natCode two) (multiply c0 c3)) e3 (two * two) one) (two * two) one)
      (matAdd (scaleMat c0 e0 (two * two) one) (scaleMat c3 e3 (two * two) one) (two * two) one) (two * two) one :=
    matEq_trans (matEq_symm htwo_e03)
      (matEq_trans (matMul_congr_left _ (two * two) (two * two) one (regRep_congr_matEq (E := L'.E) (matEq_symm hv_red)))
        (matEq_trans (matMul_congr_right _ (two * two) (two * two) one (matEq_symm hv_red))
          (matEq_trans hP_vv hv_red)))
  have hne' {a b : PTm k} (h : Δ ⊢[PRAAx] lt a b) : Δ ⊢[PRAAx] neg (a ≐ b) := Common.ne_of_lt h
  have hcoord0 : Δ ⊢[PRAAx] rationalEq (add (multiply c0 c0) (multiply (natCode d) (multiply c3 c3))) c0 := by
    have read (x y : PTm k) : Δ ⊢[PRAAx] rationalEq
        (cell (matAdd (scaleMat x e0 (two * two) one) (scaleMat y e3 (two * two) one) (two * two) one) zero zero) x :=
      rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one zero zero h0 h01))
        (rationalEq_trans (rationalEq_add_congr
          (rationalEq_trans (rationalEq_of_eq ((scaleMat_at x e0 (two * two) one zero zero h0 h01).eqTrans
            ((multiply_congr (.eqRefl x) (stdCol_diag (two * two) zero zero h0 h0 (.eqRefl zero))).eqTrans
              (RationalDivision.multiply_one_right x)))) (rationalEq_recode x))
          (rationalEq_of_eq ((scaleMat_at y e3 (two * two) one zero zero h0 h01).eqTrans
            ((multiply_congr (.eqRefl y) (stdCol_off (two * two) (succ two) zero h0 h3 (hne' (by ipra_le!)))).eqTrans
              (RationalDivision.multiply_zero_right y)))))
          (rationalEq_add_zero_right x))
    exact rationalEq_trans (rationalEq_symm (read _ _))
      (rationalEq_trans (matEq_at hcoeff_eq h0 h01) (read c0 c3))
  have hcoord3 : Δ ⊢[PRAAx] rationalEq (multiply (natCode two) (multiply c0 c3)) c3 := by
    have read (x y : PTm k) : Δ ⊢[PRAAx] rationalEq
        (cell (matAdd (scaleMat x e0 (two * two) one) (scaleMat y e3 (two * two) one) (two * two) one) (succ two) zero) y :=
      rationalEq_trans (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ (two * two) one (succ two) zero h3 h01))
        (rationalEq_trans (rationalEq_add_congr
          (rationalEq_of_eq ((scaleMat_at x e0 (two * two) one (succ two) zero h3 h01).eqTrans
            ((multiply_congr (.eqRefl x) (stdCol_off (two * two) zero (succ two) h3 h0 (Order.ne_symm (hne' (by ipra_le!))))).eqTrans
              (RationalDivision.multiply_zero_right x))))
          (rationalEq_trans (rationalEq_of_eq ((scaleMat_at y e3 (two * two) one (succ two) zero h3 h01).eqTrans
            ((multiply_congr (.eqRefl y) (stdCol_diag (two * two) (succ two) (succ two) h3 h3 (.eqRefl _))).eqTrans
              (RationalDivision.multiply_one_right y)))) (rationalEq_recode y)))
          (rationalEq_add_zero_left y))
    exact rationalEq_trans (rationalEq_symm (read _ _))
      (rationalEq_trans (matEq_at hcoeff_eq h3 h01) (read c0 c3))
  have hunit : Δ ⊢[PRAAx] matEq L'.a e0 (two * two) one := imaginaryGenus_unit_eq d
  ipra_rcases nonzero_or_rationalEq_zero c3 as hnz | hz with [hp, reg, idem, hv_red, hcoord0, hcoord3, hunit]
  · exact .botE _ (genus_e03_coords_contradiction hp hcoord0 hcoord3 hnz)
  · have hline : _ ⊢[PRAAx] matEq v (scaleMat c0 L'.a (two * two) one) (two * two) one :=
      matEq_trans hv_red
        (matEq_trans (matAdd_congr_matEq (matEq_refl _ (two * two) one)
          (matEq_trans (scaleMat_congr_matEq hz (matEq_refl e3 (two * two) one)) (scale_zero e3 (two * two) one)))
          (matEq_trans (matAdd_zero_right _ (two * two) one)
            (scaleMat_congr_matEq (rationalEq_refl c0) (matEq_symm hunit))))
    have s' := (imaginaryGenus_valid (le_trans Common.one_le_two hp.andE₁)).andE₂.andE₁.andE₁.andE₁
    exact scalar_coordinates s' reg idem hline

theorem imaginaryGenus_field {d : PTm n} (hp : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] (imaginaryGenusTraceOrder d).field := by
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hp.andE₁
  have ok := imaginaryGenus_valid hd1
  unfold TraceOrder.valid boundedOrder at ok
  ipra_rcases ok as ⟨_, s, _, _, _, w⟩
  have piv : Γ ⊢[PRAAx] RationalSymmetricFactorization.positivePivots
      (basisTraceGram (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).C (two * two)) (two * two) :=
    (dual_bounds (basisTraceGram_symmetric _ _ _ _ s) w).andE₁
  have conn : Γ ⊢[PRAAx] connected (imaginaryGenusTraceOrder d).E (imaginaryGenusTraceOrder d).a (two * two) := by
    unfold connected
    dsimp only [imaginaryGenusTraceOrder, TraceOrder.tensor, pureQuadraticTraceOrder, pureQuadraticTables] at piv ⊢
    ipra_enter [reg, idem] with [hp, piv] using
      [subst_inRegAlg, subst_stdCol, subst_idempotent, subst_trivialIdempotent,
       RationalSymmetricFactorization.subst_positivePivots, subst_basisTraceGram,
       LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime,
       RationalMetricGraph.subst_tensorBasis, RationalMetricGraph.subst_simpleTensor,
       RationalKroneckerProduct.subst_matKron, subst_pureBasis, subst_pureConj]
    ipra_scope P sh Δ
    exact imaginaryGenus_trivialIdempotent hp piv reg idem
  exact RationalImageProjector.field s piv conn

theorem imaginaryGenus_orderData {d : PTm n} (hp : Γ ⊢[PRAAx] prime d) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] orderData L.E L.a L.dim d := by
  intro L
  have hd1 : Γ ⊢[PRAAx] le one d := le_trans Common.one_le_two hp.andE₁
  have vL := imaginaryGenus_valid hd1
  have hu : Γ ⊢[PRAAx] integerRect L.a L.dim one :=
    integer_tensor vL.andE₁
      (RationalNegacyclic.integer_standard low)
      (RationalNegacyclic.integer_standard low)
  exact .andI (imaginaryGenus_field hp)
    (.andI vL.andE₂.andE₂.andE₁
      (.andI hu (.andI (imaginaryGenus_entries hd1) pos_four_ig)))

end Definitions

-- ============================================================================
-- Section 2: Degree-2 block-shift table over `pureQuadraticOrderProgram d`
-- ============================================================================

section BlockTable

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor_carry_eq (X : PTm n) :
    Γ ⊢[PRAAx] matEq (factor (matNeg (identityMat two) two two) X two one)
      (matNeg X two two) two two := by
  exact matEq_trans (factor_one _ X two)
    (matEq_trans (matMul_neg_left (identityMat two) X two two two)
      (matNeg_congr_matEq (matMul_id_left X two two)))

private theorem matMul_matKron_block {k : ℕ} {Δ : List (Fm PTm k)} (A₁ B₁ A₂ B₂ : PTm k) :
    Δ ⊢[PRAAx] matEq
      (matMul (matKron A₁ B₁ two two two two) (matKron A₂ B₂ two one two two) (two * two) (two * two) two)
      (matKron (matMul A₁ A₂ two two one) (matMul B₁ B₂ two two two) two one two two)
      (two * two) two := by
  have hm := matMul_matKron (Γ := Δ) A₁ B₁ A₂ B₂ two two one two two two
  with_reducible ipra_rw [one_mul (two : PTm k)] at hm using [subst_matEq, subst_matMul]
  exact hm

private theorem matKron_congr_block {k : ℕ} {Δ : List (Fm PTm k)} {x x' y y' : PTm k}
    (hx : Δ ⊢[PRAAx] matEq x x' two one) (hy : Δ ⊢[PRAAx] matEq y y' two two) :
    Δ ⊢[PRAAx] matEq (matKron x y two one two two) (matKron x' y' two one two two) (two * two) two := by
  have hc := matKron_congr_matEq (Γ := Δ) hx hy
  with_reducible ipra_rw [one_mul (two : PTm k)] at hc using [subst_matEq]
  exact hc

private theorem matKron_neg_left_block {k : ℕ} {Δ : List (Fm PTm k)} (x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron (matNeg x two one) y two one two two)
      (matNeg (matKron x y two one two two) (two * two) two) (two * two) two := by
  have h := matKron_neg_left (Γ := Δ) x y two one two two
  with_reducible ipra_rw [one_mul (two : PTm k)] at h using [subst_matEq, RationalBlockTriangular.subst_matNeg]
  exact h

private theorem matKron_neg_right_block {k : ℕ} {Δ : List (Fm PTm k)} (x y : PTm k) :
    Δ ⊢[PRAAx] matEq (matKron x (matNeg y two two) two one two two)
      (matNeg (matKron x y two one two two) (two * two) two) (two * two) two := by
  have h := matKron_neg_right (Γ := Δ) x y two one two two
  with_reducible ipra_rw [one_mul (two : PTm k)] at h using [subst_matEq, RationalBlockTriangular.subst_matNeg]
  exact h

private theorem block_shift_rhs (X : PTm n) (r q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (block two two r) (factor (matNeg (identityMat two) two two) X two q) (two * two) two two)
      (matKron (stdCol two r) (factor (matNeg (identityMat two) two two) X two q) two one two two)
      (two * two) two := by
  let F := factor (matNeg (identityMat two) two two) X two q
  have hm := matMul_matKron (Γ := Γ) (stdCol two r) (identityMat two) (identityMat one) F
    two one one two two two
  with_reducible ipra_rw [one_mul (two : PTm n)] at hm using [subst_matEq, subst_matMul]
  exact matEq_trans (matMul_congr_right (block two two r) (two * two) two two (matEq_symm (kron_one_left F two two)))
    (matEq_trans hm (matKron_congr_block (matMul_id_right (stdCol two r) two one) (matMul_id_left F two two)))

theorem imaginaryGenus_isQuadraticBlockTable (d : PTm n) :
    let L := imaginaryGenusTraceOrder d
    Γ ⊢[PRAAx] isQuadraticBlockTable L.E (pureBasis d) (matNeg (identityMat two) two two) two (two * two) := by
  intro L
  unfold isQuadraticBlockTable shifts step
  dsimp only [L, imaginaryGenusTraceOrder, TraceOrder.tensor, pureQuadraticTraceOrder, pureQuadraticTables]
  ipra_enter [hj, hu] using [subst_entry, subst_matEq, subst_matMul, RationalFirstBlock.subst_block,
    RationalBlockCarry.subst_factor, quo, rem, subst_pureBasis, RationalBlockTriangular.subst_matNeg,
    subst_identityMat]
  ipra_scope [j, u] _ Δ shifting [d]
  let B : PTm (n + 2) := matNeg (identityMat two) two two
  let s := quo j two
  let k := rem j two
  let X := entry (pureBasis d') k
  have hE : Δ ⊢[PRAAx] entry (imaginaryGenusTraceOrder d').E j ≐
      matKron (entry (pureBasis one) s) X two two two two :=
    tensorBasis_at (pureBasis one) (pureBasis d') hj
  have hL_kron : Δ ⊢[PRAAx] matEq
      (matMul (entry (imaginaryGenusTraceOrder d').E j) (block two two u) (two * two) (two * two) two)
      (matKron (matMul (entry (pureBasis one) s) (stdCol two u) two two one) X two one two two)
      (two * two) two :=
    matEq_trans (matMul_congr_left (block two two u) (two * two) (two * two) two (matEq_of_eq hE))
      (matEq_trans (matMul_matKron_block (entry (pureBasis one) s) X (stdCol two u) (identityMat two))
        (matKron_congr_block (matEq_refl (matMul (entry (pureBasis one) s) (stdCol two u) two two one) two one)
          (matMul_id_right X two two)))
  have hs_lt : Δ ⊢[PRAAx] lt s two := kron_quo_lt hj
  have hfac_eq {Δ' : List (Fm PTm (n + 2))} {a b : PTm (n + 2)} (h : Δ' ⊢[PRAAx] a ≐ b) :
      Δ' ⊢[PRAAx] matEq (factor B X two a) (factor B X two b) two two :=
    matEq_of_eq (by with_reducible ipra_rw [h] using [RationalBlockCarry.subst_factor])
  have hentry_eq {Δ' : List (Fm PTm (n + 2))} {a b : PTm (n + 2)} (h : Δ' ⊢[PRAAx] a ≐ b) :
      Δ' ⊢[PRAAx] matEq (entry (pureBasis one) a) (entry (pureBasis one) b) two two :=
    matEq_of_eq (Foundations.MasterCertificate.entry_congr (.eqRefl (pureBasis one)) h)
  have hR : Δ ⊢[PRAAx] _ := block_shift_rhs (Γ := Δ) X (rem (s + u) two) (quo (s + u) two)
  ipra_rcases lt_two_cases_ig hs_lt as hs0 | hs1 with [hu, hL_kron, hR]
  · have hq0 : _ ⊢[PRAAx] quo (s + u) two ≐ zero :=
      (congrAp2 quoF (congrAdd hs0 (.eqRefl u)) (.eqRefl two)).eqTrans
        ((congrAp2 quoF (zero_add u) (.eqRefl two)).eqTrans (Division.div_mod_of_lt Common.two_pos hu).andE₁)
    have hr_u : _ ⊢[PRAAx] rem (s + u) two ≐ u :=
      (congrAp2 remF (congrAdd hs0 (.eqRefl u)) (.eqRefl two)).eqTrans
        ((congrAp2 remF (zero_add u) (.eqRefl two)).eqTrans (Division.div_mod_of_lt Common.two_pos hu).andE₂)
    have hA0 : _ ⊢[PRAAx] matEq (matMul (entry (pureBasis one) s) (stdCol two u) two two one) (stdCol two u) two one :=
      matEq_trans (matMul_congr_left (stdCol two u) two two one
        (matEq_trans (hentry_eq hs0) (matEq_of_eq (RationalTwoByTwo.first _ _))))
        (matMul_id_left (stdCol two u) two one)
    have hfac := matEq_trans (hfac_eq hq0) (factor_zero B X two)
    have hR' := matEq_trans hR (matKron_congr_block (stdCol_idx_eq two hr_u) hfac)
    exact matEq_trans hL_kron (matEq_trans (matKron_congr_block hA0 (matEq_refl X two two)) (matEq_symm hR'))
  · ipra_rcases lt_two_cases_ig hu as hu0 | hu1 with [hs1, hL_kron, hR]
    · have hq0 : _ ⊢[PRAAx] quo (s + u) two ≐ zero :=
        (congrAp2 quoF (congrAdd hs1 hu0) (.eqRefl two)).eqTrans
          ((congrAp2 quoF (add_zero one) (.eqRefl two)).eqTrans (Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₁)
      have hr1 : _ ⊢[PRAAx] rem (s + u) two ≐ one :=
        (congrAp2 remF (congrAdd hs1 hu0) (.eqRefl two)).eqTrans
          ((congrAp2 remF (add_zero one) (.eqRefl two)).eqTrans (Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂)
      have hA10 : _ ⊢[PRAAx] matEq (matMul (entry (pureBasis one) s) (stdCol two u) two two one) (stdCol two one) two one :=
        matEq_trans (matMul_congr_left (stdCol two u) two two one
          (matEq_trans (hentry_eq hs1) (matEq_of_eq (RationalTwoByTwo.second _ _))))
          (matEq_trans (matMul_congr_right (pureCompanion one) two two one (stdCol_idx_eq two hu0))
            (pure_mul_e1_e0 one))
      have hfac := matEq_trans (hfac_eq hq0) (factor_zero B X two)
      have hR' := matEq_trans hR (matKron_congr_block (stdCol_idx_eq two hr1) hfac)
      exact matEq_trans hL_kron (matEq_trans (matKron_congr_block hA10 (matEq_refl X two two)) (matEq_symm hR'))
    · have h2eq : _ ⊢[PRAAx] s + u ≐ one * two + zero :=
        (congrAdd hs1 hu1).eqTrans (by ipra_ring)
      have hq1 : _ ⊢[PRAAx] quo (s + u) two ≐ one :=
        (congrAp2 quoF h2eq (.eqRefl two)).eqTrans
          (BlockSum.qr_block (N := two) (i := one) (j := zero) Common.two_pos low).andE₁
      have hr0 : _ ⊢[PRAAx] rem (s + u) two ≐ zero :=
        (congrAp2 remF h2eq (.eqRefl two)).eqTrans
          (BlockSum.qr_block (N := two) (i := one) (j := zero) Common.two_pos low).andE₂
      have hA11 : _ ⊢[PRAAx] matEq (matMul (entry (pureBasis one) s) (stdCol two u) two two one)
          (matNeg (stdCol two zero) two one) two one :=
        matEq_trans (matMul_congr_left (stdCol two u) two two one
          (matEq_trans (hentry_eq hs1) (matEq_of_eq (RationalTwoByTwo.second _ _))))
          (matEq_trans (matMul_congr_right (pureCompanion one) two two one (stdCol_idx_eq two hu1))
            (matEq_trans (pure_companion_e1 one) (matNeg_congr_matEq (scaleMat_one (stdCol two zero) two one))))
      have hfac := matEq_trans (hfac_eq hq1) (factor_carry_eq X)
      have hR' := matEq_trans hR (matKron_congr_block (stdCol_idx_eq two hr0) hfac)
      exact matEq_trans hL_kron
        (matEq_trans (matKron_congr_block hA11 (matEq_refl X two two))
          (matEq_trans (matKron_neg_left_block (stdCol two zero) X)
            (matEq_trans (matEq_symm (matKron_neg_right_block (stdCol two zero) X))
              (matEq_symm hR'))))

end BlockTable

-- ============================================================================
-- Section 3: Separability filter on `p.enlarged` for `quadraticBlockInvolution two`
-- ============================================================================

section Separability

private theorem inv_second_block_col {Δ : List (Fm PTm 1)} {k : PTm 1}
    (hk : Δ ⊢[PRAAx] lt k two) :
    Δ ⊢[PRAAx] matEq
      (matMul (quadraticBlockInvolution two) (stdCol (two * two) (one * two + k)) (two * two) (two * two) one)
      (matNeg (stdCol (two * two) (one * two + k)) (two * two) one) (two * two) one := by
  have hb := RationalFirstBlock.block_standard (Γ := Δ) (n := two) (h := two) (d := two * two)
    (s := one) (k := k) high (.eqRefl _) hk
  have h1 := quadraticBlockInvolution_block_one (Γ := Δ) (h := two) (d := two * two) (.eqRefl _)
  exact matEq_trans (matMul_congr_right (quadraticBlockInvolution two) (two * two) (two * two) one (matEq_symm hb))
    (matEq_trans (matEq_symm (matMul_assoc (quadraticBlockInvolution two) (block two two one) (stdCol two k) (two * two) (two * two) two one))
      (matEq_trans (matMul_congr_left (stdCol two k) (two * two) two one h1)
        (matEq_trans (matMul_neg_left (block two two one) (stdCol two k) (two * two) two one)
          (matNeg_congr_matEq hb))))

private theorem inv_e2 {Δ : List (Fm PTm 1)} :
    Δ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution two) (stdCol (two * two) two) (two * two) (two * two) one)
      (matNeg (stdCol (two * two) two) (two * two) one) (two * two) one := by
  have he := stdCol_idx_eq (two * two) (by ipra_ring : Δ ⊢[PRAAx] two ≐ (one : PTm 1) * two + zero)
  exact matEq_trans (matMul_congr_right (quadraticBlockInvolution two) (two * two) (two * two) one he)
    (matEq_trans (inv_second_block_col (Δ := Δ) (k := zero) low)
      (matNeg_congr_matEq (matEq_symm he)))

private theorem inv_e3 {Δ : List (Fm PTm 1)} :
    Δ ⊢[PRAAx] matEq (matMul (quadraticBlockInvolution two) (stdCol (two * two) (succ two)) (two * two) (two * two) one)
      (matNeg (stdCol (two * two) (succ two)) (two * two) one) (two * two) one := by
  have he := stdCol_idx_eq (two * two) (by ipra_ring : Δ ⊢[PRAAx] succ two ≐ (one : PTm 1) * two + one)
  exact matEq_trans (matMul_congr_right (quadraticBlockInvolution two) (two * two) (two * two) one he)
    (matEq_trans (inv_second_block_col (Δ := Δ) (k := one) high)
      (matNeg_congr_matEq (matEq_symm he)))

private theorem neg_sub_self_eq_two {k : ℕ} {Δ : List (Fm PTm k)} {A B R C : PTm k}
    (hB : Δ ⊢[PRAAx] matEq B (matNeg A R C) R C) :
    Δ ⊢[PRAAx] matEq (matSub A B R C) (scaleMat (natCode two) A R C) R C := by
  have h2 : Δ ⊢[PRAAx] matEq (matAdd A A R C) (scaleMat (natCode two) A R C) R C :=
    matEq_trans (matAdd_congr_matEq (matEq_symm (scaleMat_one A R C)) (matEq_symm (scaleMat_one A R C)))
      (matEq_trans (nat_scale_add one one A R C)
        (nat_scale_congr A R C (by ipra_ring : Δ ⊢[PRAAx] one + one ≐ two)))
  exact matEq_trans (matSub_congr_matEq (matEq_refl A R C) hB)
    (matEq_trans (matAdd_congr_matEq (matEq_refl A R C) (matNeg_neg A R C)) h2)

private theorem matNeg_add_ig {k : ℕ} {Δ : List (Fm PTm k)} (A B R C : PTm k) :
    Δ ⊢[PRAAx] matEq (matNeg (matAdd A B R C) R C) (matAdd (matNeg A R C) (matNeg B R C) R C) R C := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq,
    RationalBlockTriangular.subst_matNeg, RationalBlockTriangular.subst_matAdd]
  ipra_scope [i, j] _ Θ shifting [A, B, R, C]
  exact rationalEq_of_eq
    ((RationalBlockTriangular.matNeg_at (matAdd A' B' R' C') R' C' i j hi hj).eqTrans
      ((negative_congr (RationalBlockTriangular.matAdd_at A' B' R' C' i j hi hj)).eqTrans
        ((RationalAlgebra.negative_add _ _).eqTrans
          ((RationalAlgebra.add_congr
            (RationalBlockTriangular.matNeg_at A' R' C' i j hi hj).eqSymm
            (RationalBlockTriangular.matNeg_at B' R' C' i j hi hj).eqSymm).eqTrans
            (RationalBlockTriangular.matAdd_at _ _ R' C' i j hi hj).eqSymm))))

private theorem sub_add_neg_two {k : ℕ} {Δ : List (Fm PTm k)} (A B R C : PTm k) :
    Δ ⊢[PRAAx] matEq (matSub (matSub A B R C) (matAdd A B R C) R C)
      (scaleMat (natCode two) (matNeg B R C) R C) R C := by
  have hneg : Δ ⊢[PRAAx] matEq (matNeg (matAdd A B R C) R C)
      (matAdd (matNeg A R C) (matNeg B R C) R C) R C :=
    matNeg_add_ig A B R C
  have hrearr : Δ ⊢[PRAAx] matEq
      (matAdd (matAdd A (matNeg B R C) R C) (matAdd (matNeg A R C) (matNeg B R C) R C) R C)
      (matAdd (matAdd A (matNeg A R C) R C) (matAdd (matNeg B R C) (matNeg B R C) R C) R C) R C :=
    matEq_trans (matAdd_assoc A (matNeg B R C) _ R C)
      (matEq_trans (matAdd_congr_matEq (matEq_refl A R C)
        (matEq_trans (matEq_symm (matAdd_assoc (matNeg B R C) (matNeg A R C) (matNeg B R C) R C))
          (matEq_trans (matAdd_congr_matEq (matAdd_comm (matNeg B R C) (matNeg A R C) R C) (matEq_refl _ R C))
            (matAdd_assoc (matNeg A R C) (matNeg B R C) (matNeg B R C) R C))))
        (matEq_symm (matAdd_assoc A (matNeg A R C) _ R C)))
  have hcancel : Δ ⊢[PRAAx] matEq
      (matAdd (matAdd A (matNeg A R C) R C) (matAdd (matNeg B R C) (matNeg B R C) R C) R C)
      (matAdd (matNeg B R C) (matNeg B R C) R C) R C :=
    matEq_trans (matAdd_congr_matEq (matAdd_neg_cancel A R C) (matEq_refl _ R C))
      (matAdd_zero_left _ R C)
  have h2 : Δ ⊢[PRAAx] matEq (matAdd (matNeg B R C) (matNeg B R C) R C)
      (scaleMat (natCode two) (matNeg B R C) R C) R C :=
    matEq_trans (matAdd_congr_matEq (matEq_symm (scaleMat_one _ R C)) (matEq_symm (scaleMat_one _ R C)))
      (matEq_trans (nat_scale_add one one _ R C)
        (nat_scale_congr _ R C (by ipra_ring : Δ ⊢[PRAAx] one + one ≐ two)))
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ R C) hneg)
    (matEq_trans hrearr (matEq_trans hcancel h2))

private theorem quad_e0_sub_e3 {c d : PTm 1} {Δ : List (Fm PTm 1)}
    (disc : Δ ⊢[PRAAx] d ≐ two * two * c + one) :
    let L := imaginaryGenusTraceOrder d
    let e0 : PTm 1 := stdCol (two * two) zero
    let e3 : PTm 1 := stdCol (two * two) (succ two)
    let U0 := matSub e0 e3 (two * two) one
    Δ ⊢[PRAAx] matEq (algMul L.E (two * two) U0 U0)
      (matAdd (scaleMat (natCode two) U0 (two * two) one)
              (scaleMat (natCode (two * two)) (scaleMat (natCode c) e0 (two * two) one) (two * two) one)
              (two * two) one) (two * two) one := by
  intro L e0 e3 U0
  have hd1 : Δ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) disc.eqSymm (le_add_left one (two * two * c))
  have halg := (imaginaryGenus_valid hd1).andE₂.andE₁
  have hunit := imaginaryGenus_unit_eq (Γ := Δ) d
  have he0_mul (X : PTm 1) : Δ ⊢[PRAAx] matEq (algMul L.E (two * two) e0 X) X (two * two) one :=
    matEq_trans (matMul_congr_left X (two * two) (two * two) one (regRep_congr_matEq (E := L.E) (matEq_symm hunit)))
      (matEq_trans (matMul_congr_left X (two * two) (two * two) one halg.andE₁.andE₁.andE₂.andE₁) (matMul_id_left X (two * two) one))
  have hmul_e0 (X : PTm 1) : Δ ⊢[PRAAx] matEq (algMul L.E (two * two) X e0) X (two * two) one :=
    matEq_trans (algMul_comm halg.andE₁ X e0) (he0_mul X)
  have he3_sq := genus_e3_sq (Γ := Δ) d
  -- (e0 - e3)^2 = (e0 - e3) + (-e3 + d·e0)
  have h1 : Δ ⊢[PRAAx] matEq (algMul L.E (two * two) U0 U0)
      (matSub U0 (matSub e3 (scaleMat (natCode d) e0 (two * two) one) (two * two) one) (two * two) one) (two * two) one :=
    matEq_trans (matMul_congr_left U0 (two * two) (two * two) one (regRep_sub L.E (two * two) e0 e3))
      (matEq_trans (RationalMatrixTraceAndProjectors.matMul_sub_left (regRep L.E (two * two) e0) (regRep L.E (two * two) e3) U0 (two * two) (two * two) one)
        (matSub_congr_matEq (he0_mul U0)
          (matEq_trans (matMul_sub_right (regRep L.E (two * two) e3) e0 e3 (two * two) (two * two) one)
            (matSub_congr_matEq (hmul_e0 e3) he3_sq))))
  have hdeq : Δ ⊢[PRAAx] matEq (scaleMat (natCode d) e0 (two * two) one)
      (matAdd (scaleMat (natCode (two * two * c)) e0 (two * two) one) e0 (two * two) one) (two * two) one :=
    matEq_trans (nat_scale_congr e0 _ _ disc)
      (matEq_trans (matEq_symm (nat_scale_add (two * two * c) one e0 _ _))
        (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_one e0 _ _)))
  have h2U0 : Δ ⊢[PRAAx] matEq (scaleMat (natCode two) U0 (two * two) one)
      (matAdd U0 U0 (two * two) one) (two * two) one :=
    matEq_trans (nat_scale_congr U0 _ _ (by ipra_ring : Δ ⊢[PRAAx] two ≐ one + one))
      (matEq_trans (matEq_symm (nat_scale_add one one U0 _ _))
        (matAdd_congr_matEq (scaleMat_one U0 _ _) (scaleMat_one U0 _ _)))
  have h4c : Δ ⊢[PRAAx] matEq
      (scaleMat (natCode (two * two)) (scaleMat (natCode c) e0 (two * two) one) (two * two) one)
      (scaleMat (natCode (two * two * c)) e0 (two * two) one) (two * two) one :=
    nat_scale_mul (two * two) c e0 (two * two) one
  have hmid : Δ ⊢[PRAAx] matEq
      (matSub U0 (matSub e3 (matAdd (scaleMat (natCode (two * two * c)) e0 (two * two) one) e0 (two * two) one) (two * two) one) (two * two) one)
      (matAdd (matAdd U0 U0 (two * two) one) (scaleMat (natCode (two * two * c)) e0 (two * two) one) (two * two) one) (two * two) one := by
    let P := scaleMat (natCode (two * two * c)) e0 (two * two) one
    have hneg_sub : Δ ⊢[PRAAx] matEq
        (matNeg (matSub e3 (matAdd P e0 (two * two) one) (two * two) one) (two * two) one)
        (matAdd (matNeg e3 (two * two) one) (matAdd P e0 (two * two) one) (two * two) one) (two * two) one :=
      matEq_trans (matNeg_add_ig e3 (matNeg (matAdd P e0 _ _) _ _) _ _)
        (matAdd_congr_matEq (matEq_refl _ _ _) (matNeg_neg _ _ _))
    have hsplit : Δ ⊢[PRAAx] matEq (matAdd (matNeg e3 _ _) (matAdd P e0 _ _) _ _)
        (matAdd U0 P _ _) _ _ :=
      matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_comm P e0 _ _))
        (matEq_trans (matEq_symm (matAdd_assoc (matNeg e3 _ _) e0 P _ _))
          (matAdd_congr_matEq (matAdd_comm (matNeg e3 _ _) e0 _ _) (matEq_refl P _ _)))
    exact matEq_trans (matAdd_congr_matEq (matEq_refl U0 _ _) (matEq_trans hneg_sub hsplit))
      (matEq_symm (matAdd_assoc U0 U0 P _ _))
  exact matEq_trans h1
    (matEq_trans (matSub_congr_matEq (matEq_refl U0 _ _) (matSub_congr_matEq (matEq_refl e3 _ _) hdeq))
      (matEq_trans hmid (matAdd_congr_matEq (matEq_symm h2U0) (matEq_symm h4c))))

/-- Explicit 4-term `Separates` filter on the computed maximal overorder of
`ℤ[i] ⊗ ℤ[√(-d)]` (`prime d`, `d = 4c + 1`) for `quadraticBlockInvolution two`. -/
private theorem embedOver_congr_ig {Δ : List (Fm PTm 1)} {p : OrderProgram} {X Y : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Δ ⊢[PRAAx] integerRect X p.d one)
    (iy : Δ ⊢[PRAAx] integerRect Y p.d one)
    (heq : Δ ⊢[PRAAx] matEq X Y p.d one) :
    Δ ⊢[PRAAx] matEq (embedOver p X) (embedOver p Y) p.d one := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hch, _⟩
  have bf := stage_full ord a hch (le_refl p.d)
  exact cancel_left bf.andE₂
    (matEq_trans (embedOver_spec ord ix).andE₂
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) heq)
        (matEq_symm (embedOver_spec ord iy).andE₂)))

theorem imaginaryGenus_enlarged_separates {M : PRAModel} {x : M.V} {c d : PTm 1}
    (hd : prime d ∈ theory M x)
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    let p := imaginaryGenusOrderProgram d
    let S := quadraticBlockInvolution two
    let V := transportMatrix p p S
    let e0 := stdCol (two * two) zero
    let e2 := stdCol (two * two) two
    let e3 := stdCol (two * two) (succ two)
    let U := embedOver p (matSub e0 e3 (two * two) one)
    let α₁ := embedOver p e2
    let ω_plus := divideVector U p.d two
    let γ₁ := scaleMat (natCode (two * c)) α₁ p.d one
    let γ₂ := matNeg (embedOver p e3) p.d one
    Separates M x p.enlarged.E V p.d two
      (skewFilterLeft p.enlarged.E V p.d α₁ ω_plus γ₁ γ₂)
      (skewFilterRight p.d p.enlarged.e α₁ ω_plus)
      (succ (succ two)) := by
  intro p S V e0 e2 e3 U α₁ ω_plus γ₁ γ₂
  let U0 := matSub e0 e3 (two * two) one
  have hord : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [hd] => imaginaryGenus_orderData hd
  have hordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x :=
    ipra_fact [hord] => OrderProgram.enlarged_data (p := p) hord
  have hunit : matEq p.e e0 (two * two) one ∈ theory M x :=
    of_derivation .nil (imaginaryGenus_unit_eq d)
  have hS_int : integerRect S p.d p.d ∈ theory M x :=
    of_derivation .nil (quadraticBlockInvolution_integral (h := two) (d := two * two) (.eqRefl _))
  have hS_unit : matEq (matMul S p.e p.d p.d one) p.e p.d one ∈ theory M x := by
    ipra_derive [hunit]
    exact matEq_trans (matMul_congr_right S p.d p.d one hunit)
      (matEq_trans (quadraticBlockInvolution_fixes_unit Common.one_le_two (.eqRefl _)) (matEq_symm hunit))
  have hgen : UnitalTransport M x p p S := ⟨hord, hord, hS_int, hS_unit⟩
  have hact : respects p.E S p.d ∈ theory M x :=
    of_derivation .nil (quadraticBlock_respects_involution Common.one_le_two (.eqRefl _) (imaginaryGenus_isQuadraticBlockTable d))
  have iV : integerRect V p.d p.d ∈ theory M x :=
    (hgen.matrix (action_of_respects (p := p) hord hact)).1
  have actE : respects p.enlarged.E V p.d ∈ theory M x :=
    hgen.respects_matrix hact
  have ie0 : integerRect e0 (two * two) one ∈ theory M x :=
    of_derivation .nil (RationalNegacyclic.integer_standard pos_four_ig)
  have ie2 : integerRect e2 (two * two) one ∈ theory M x :=
    of_derivation .nil (RationalNegacyclic.integer_standard (by ipra_le! : _ ⊢[PRAAx] lt two (two * two)))
  have ie3 : integerRect e3 (two * two) one ∈ theory M x :=
    of_derivation .nil (RationalNegacyclic.integer_standard (by ipra_le! : _ ⊢[PRAAx] lt (succ two) (two * two)))
  have iU0 : integerRect U0 (two * two) one ∈ theory M x :=
    ipra_fact [ie0, ie3] => integer_add ie0 (integer_neg ie3)
  have iU : integerRect U p.d one ∈ theory M x :=
    ipra_fact [hord, iU0] => (embedOver_spec hord iU0).andE₁
  have iα₁ : integerRect α₁ p.d one ∈ theory M x :=
    ipra_fact [hord, ie2] => (embedOver_spec hord ie2).andE₁
  have ie3E : integerRect (embedOver p e3) p.d one ∈ theory M x :=
    ipra_fact [hord, ie3] => (embedOver_spec hord ie3).andE₁
  have iγ₁ : integerRect γ₁ p.d one ∈ theory M x :=
    ipra_fact [iα₁] => integer_scale (two * c) iα₁
  have iγ₂ : integerRect γ₂ p.d one ∈ theory M x :=
    ipra_fact [ie3E] => integer_neg ie3E
  let Z := scaleMat (natCode c) p.enlarged.e p.d one
  have iZ : integerRect Z p.d one ∈ theory M x :=
    ipra_fact [hordE] => integer_scale c hordE.andE₂.andE₂.andE₁
  have hquad : matEq (algMul p.enlarged.E p.d U U)
      (matAdd (scaleMat (natCode two) U p.d one) (scaleMat (natCode (two * two)) Z p.d one) p.d one) p.d one ∈ theory M x := by
    ipra_derive [hord, iU0, disc, hunit]
    have ie_p : _ ⊢[PRAAx] integerRect p.e p.d one := hord.andE₂.andE₂.andE₁
    have hZ_eq : _ ⊢[PRAAx] matEq Z (embedOver p (scaleMat (natCode c) p.e p.d one)) p.d one :=
      matEq_symm (embedOver_scale c hord ie_p)
    have h4Z : _ ⊢[PRAAx] matEq (scaleMat (natCode (two * two)) Z p.d one)
        (embedOver p (scaleMat (natCode (two * two)) (scaleMat (natCode c) p.e p.d one) p.d one)) p.d one :=
      matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hZ_eq)
        (matEq_symm (embedOver_scale (two * two) hord (integer_scale c ie_p)))
    have h2U : _ ⊢[PRAAx] matEq (scaleMat (natCode two) U p.d one)
        (embedOver p (scaleMat (natCode two) U0 p.d one)) p.d one :=
      matEq_symm (embedOver_scale two hord iU0)
    have hsum := matEq_trans (matAdd_congr_matEq h2U h4Z)
      (matEq_symm (embedOver_add hord (integer_scale two iU0) (integer_scale (two * two) (integer_scale c ie_p))))
    have hsrc : _ ⊢[PRAAx] matEq (algMul p.E p.d U0 U0)
        (matAdd (scaleMat (natCode two) U0 p.d one)
                (scaleMat (natCode (two * two)) (scaleMat (natCode c) p.e p.d one) p.d one) p.d one) p.d one :=
      matEq_trans (quad_e0_sub_e3 disc)
        (matAdd_congr_matEq (matEq_refl _ _ _)
          (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm hunit))))
    exact matEq_trans (matEq_symm (embedOver_mul hord iU0 iU0))
      (matEq_trans (embedOver_congr_ig hord (integer_product hord.andE₂.andE₁ iU0 iU0)
        (integer_add (integer_scale two iU0) (integer_scale (two * two) (integer_scale c ie_p))) hsrc)
        (matEq_symm hsum))
  have ⟨iω, h2ω⟩ := maximal_divide_of_monic_quadratic (OrderProgram.enlarged_maximal hord)
    (of_derivation .nil Common.one_le_two) iU iZ hquad
  have hVe2 := embedOver_transportMatrix hgen hact ie2
  have hVU := embedOver_transportMatrix hgen hact iU0
  have hcomb : matEq
      (matAdd (algMul p.enlarged.E p.d γ₁ (matSub α₁ (matMul V α₁ p.d p.d one) p.d one))
              (algMul p.enlarged.E p.d γ₂ (matSub ω_plus (matMul V ω_plus p.d p.d one) p.d one)) p.d one)
      p.enlarged.e p.d one ∈ theory M x := by
    ipra_derive [hord, hordE, hunit, hS_int, hS_unit, disc, ie0, ie2, ie3, iU0, hVe2, hVU, h2ω]
    have hVα₁ : _ ⊢[PRAAx] matEq (matMul V α₁ p.d p.d one) (matNeg α₁ p.d one) p.d one :=
      matEq_trans hVe2
        (matEq_trans (embedOver_congr_ig hord (integer_mul hS_int ie2) (integer_neg ie2) inv_e2)
          (embedOver_neg hord ie2))
    have hδ₁ : _ ⊢[PRAAx] matEq (matSub α₁ (matMul V α₁ p.d p.d one) p.d one)
        (scaleMat (natCode two) α₁ p.d one) p.d one :=
      neg_sub_self_eq_two hVα₁
    have hα₁_sq : _ ⊢[PRAAx] matEq (algMul p.enlarged.E p.d α₁ α₁)
        (matNeg p.enlarged.e p.d one) p.d one :=
      matEq_trans (matEq_symm (embedOver_mul hord ie2 ie2))
        (matEq_trans (embedOver_congr_ig hord (integer_product hord.andE₂.andE₁ ie2 ie2) (integer_neg hord.andE₂.andE₂.andE₁)
          (matEq_trans (genus_e2_sq d) (matNeg_congr_matEq (matEq_symm hunit))))
          (embedOver_neg hord hord.andE₂.andE₂.andE₁))
    have hterm1 : _ ⊢[PRAAx] matEq
        (algMul p.enlarged.E p.d γ₁ (matSub α₁ (matMul V α₁ p.d p.d one) p.d one))
        (matNeg (scaleMat (natCode (two * two * c)) p.enlarged.e p.d one) p.d one) p.d one :=
      matEq_trans (matMul_congr_right (regRep p.enlarged.E p.d γ₁) p.d p.d one hδ₁)
        (matEq_trans (matMul_congr_left (scaleMat (natCode two) α₁ p.d one) p.d p.d one (regRep_scale (natCode (two * c)) p.enlarged.E p.d α₁))
          (matEq_trans (scaleMat_mul_right (natCode (two * c)) (regRep p.enlarged.E p.d α₁) (scaleMat (natCode two) α₁ p.d one) p.d p.d one)
            (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode (two * c)))
              (scaleMat_mul_left (natCode two) (regRep p.enlarged.E p.d α₁) α₁ p.d p.d one))
              (matEq_trans (nat_scale_mul (two * c) two (algMul p.enlarged.E p.d α₁ α₁) p.d one)
                (matEq_trans (nat_scale_congr (algMul p.enlarged.E p.d α₁ α₁) p.d one (by ipra_ring : _ ⊢[PRAAx] (two * c) * two ≐ two * two * c))
                  (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode (two * two * c))) hα₁_sq)
                    (scaleMat_neg (natCode (two * two * c)) p.enlarged.e p.d one)))))))
    have hSU0 : _ ⊢[PRAAx] matEq (matMul S U0 p.d p.d one) (matAdd e0 e3 p.d one) p.d one :=
      matEq_trans (matMul_sub_right S e0 e3 p.d p.d one)
        (matEq_trans (matSub_congr_matEq
          (matEq_trans (matMul_congr_right S p.d p.d one (matEq_symm hunit))
            (matEq_trans hS_unit hunit)) inv_e3)
          (matAdd_congr_matEq (matEq_refl e0 p.d one) (matNeg_neg e3 p.d one)))
    have hV2 : _ ⊢[PRAAx] matEq (scaleMat (natCode two) (matMul V ω_plus p.d p.d one) p.d one)
        (matMul V U p.d p.d one) p.d one :=
      matEq_trans (matEq_symm (scaleMat_mul_left (natCode two) V ω_plus p.d p.d one))
        (matMul_congr_right V p.d p.d one (matEq_symm h2ω))
    have hVU_add : _ ⊢[PRAAx] matEq (matMul V U p.d p.d one)
        (matAdd (embedOver p e0) (embedOver p e3) p.d one) p.d one :=
      matEq_trans hVU
        (matEq_trans (embedOver_congr_ig hord (integer_mul hS_int iU0) (integer_add ie0 ie3) hSU0)
          (embedOver_add hord ie0 ie3))
    have hU_sub := embedOver_sub hord ie0 ie3
    have h2δ₂_eq : _ ⊢[PRAAx] matEq
        (scaleMat (natCode two) (matSub ω_plus (matMul V ω_plus p.d p.d one) p.d one) p.d one)
        (scaleMat (natCode two) γ₂ p.d one) p.d one :=
      matEq_trans
        (RationalMatrixTraceAndProjectors.scaleMat_sub (natCode two) ω_plus (matMul V ω_plus p.d p.d one) p.d one)
        (matEq_trans (matSub_congr_matEq (matEq_symm h2ω) hV2)
          (matEq_trans (matSub_congr_matEq hU_sub hVU_add)
            (matEq_trans (sub_add_neg_two (embedOver p e0) (embedOver p e3) p.d one)
              (matEq_refl _ p.d one))))
    have hδ₂ : _ ⊢[PRAAx] matEq (matSub ω_plus (matMul V ω_plus p.d p.d one) p.d one) γ₂ p.d one :=
      cancel_scale Common.one_le_two h2δ₂_eq
    let β₃ := embedOver p e3
    have hterm2 : _ ⊢[PRAAx] matEq
        (algMul p.enlarged.E p.d γ₂ (matSub ω_plus (matMul V ω_plus p.d p.d one) p.d one))
        (scaleMat (natCode d) p.enlarged.e p.d one) p.d one :=
      matEq_trans (matMul_congr_right (regRep p.enlarged.E p.d γ₂) p.d p.d one hδ₂)
        (matEq_trans (matMul_congr_left γ₂ p.d p.d one (regRep_neg p.enlarged.E p.d β₃))
          (matEq_trans (matMul_neg_left (regRep p.enlarged.E p.d β₃) γ₂ p.d p.d one)
            (matEq_trans (matNeg_congr_matEq (matMul_neg_right (regRep p.enlarged.E p.d β₃) β₃ p.d p.d one))
              (matEq_trans (matNeg_neg (algMul p.enlarged.E p.d β₃ β₃) p.d one)
                (matEq_trans (matEq_symm (embedOver_mul hord ie3 ie3))
                  (matEq_trans (embedOver_congr_ig hord (integer_product hord.andE₂.andE₁ ie3 ie3)
                    (integer_scale d hord.andE₂.andE₂.andE₁)
                    (matEq_trans (genus_e3_sq d)
                      (scaleMat_congr_matEq (rationalEq_refl (natCode d)) (matEq_symm hunit))))
                    (embedOver_scale d hord hord.andE₂.andE₂.andE₁)))))))
    have hdsplit : _ ⊢[PRAAx] matEq (scaleMat (natCode d) p.enlarged.e p.d one)
        (matAdd (scaleMat (natCode (two * two * c)) p.enlarged.e p.d one) p.enlarged.e p.d one) p.d one :=
      matEq_trans (nat_scale_congr p.enlarged.e p.d one disc)
        (matEq_trans (matEq_symm (nat_scale_add (two * two * c) one p.enlarged.e p.d one))
          (matAdd_congr_matEq (matEq_refl _ p.d one) (scaleMat_one p.enlarged.e p.d one)))
    let A4c := scaleMat (natCode (two * two * c)) p.enlarged.e p.d one
    exact matEq_trans (matAdd_congr_matEq hterm1 hterm2)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ p.d one) hdsplit)
        (matEq_trans (matEq_symm (matAdd_assoc (matNeg A4c p.d one) A4c p.enlarged.e p.d one))
          (matEq_trans (matAdd_congr_matEq (matEq_trans (matAdd_comm (matNeg A4c p.d one) A4c p.d one)
            (matAdd_neg_cancel A4c p.d one)) (matEq_refl _ p.d one))
            (matAdd_zero_left p.enlarged.e p.d one))))
  exact involutive_separates_of_skew_combination hordE iV actE iα₁ iω iγ₁ iγ₂ hcomb

end Separability

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
