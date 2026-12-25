import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealCriterion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerQuotient
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ResidueCharacterNormTags
import IPRADerivations.DiophantineNumberTheory.FourSquares

/-! # Pure imaginary quadratic order `ℤ[√(-d)]`, monic quadratic closure, and mod-4 norm tag

1. **Monic quadratic integral closure (`divide_of_monic_quadratic`)**:
   In any maximal `OrderProgram` (`h : p.Maximal M x`), if integral elements `U, Z` satisfy
   `U² = b · U + b² · Z` for `b ≥ 1`, then `U / b` (`divideVector U p.d b`) is integral in `p`
   with `U = b · (U / b)`.
2. **Pure imaginary quadratic order `ℤ[√(-d)]` (`d ≥ 1`)**:
   `pureCompanion`, `pureConj`, `pureConjugate`, `pureBasis`, `pureMetric`, `pureAdjugate`,
   `pureCorner`, `pureFrame`, `pureQuadraticTables`, `pureQuadraticTraceOrder`, and
   `pureQuadraticOrderProgram`, together with `pureQuadratic_star`,
   `pureQuadratic_trace_metric`, `pureQuadratic_valid`, `pureQuadratic_field`,
   `pureQuadratic_entries`, and `pureQuadratic_orderData`.
3. **Mod-4 `NormTag` for `d = 4c + 1`**:
   `pureQuadratic_norm_eq` computes `norm (pureBasis d) two Y = a² + d b²`,
   `sum_sq_d_mod_four_of_scaled` strips common powers of `2` using `d ≡ 1 (mod 4)`, and
   `pureQuadratic_enlarged_modFour_normTag` proves that `modFourTag` (`u ↦ rem u 4`) is a
   `NormTag` on `(pureQuadraticOrderProgram d).enlarged`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr bounded_negative)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_order)
open LeanProofs.IPRA.Analysis.RationalAlgebra (add_congr multiply_congr negative_congr)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalEq subst_rationalEq rationalLE_congr subst_rationalLE)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add multiply negative subst_add subst_negative)
open LeanProofs.IPRA.Analysis.RationalBlockMatrices (vcatMat)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matNeg matNeg_congr_matEq matMul_zero_right zeroMat)
open LeanProofs.IPRA.Analysis.RationalBorderScale (border subst_border)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code_zero_of_product columnsIn latticeMem latticeMem_congr product_of_code_zero
   subst_columnsIn subst_latticeMem)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalDeterminantFamily (boundedEntries)
open LeanProofs.IPRA.Analysis.RationalDeterminantOrder
  (border_diag_at diagLe dualWitness dual_bounds dual_congr diagLe_congr)
open LeanProofs.IPRA.Analysis.RationalDeterminantTransfer (absolute_weight)
open LeanProofs.IPRA.Analysis.RationalDivision
  (rationalEq_add_congr rationalEq_add_zero_left rationalEq_add_zero_right
   rationalEq_multiply_congr rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
   subtract_zero_right)
open LeanProofs.IPRA.Analysis.RationalEmbeddedLength (entries identity_entries)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (term)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
  (bounded_fraction_iff embed embed_congr embed_negative scalarOne scalarZero
   subst_scalarOne subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalImageProjector
  (connected fixed_coordinates scalar_coordinates subst_trivialIdempotent)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIndependentColumns (subst_idempotent)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerBasis integerRect subst_integerRect integer_add integer_at integer_mul integer_regular)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLatticeBox (integer_column)
open LeanProofs.IPRA.Analysis.RationalLevelBasis (cancel_scale)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat identityMat_diag identityMat_off
   matEq matEq_at matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left matMul_id_right
   subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right matNeg_neg)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_one
   subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (diagSumBody inst2_diagSumBody matSub matSub_at matSub_congr_matEq matTrace
   matTrace_congr_matEq metricGram)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder powerBasis power_top boundedOrder)
open LeanProofs.IPRA.Analysis.RationalNegacyclic (border_off)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (natCode_inj)
open LeanProofs.IPRA.Analysis.RationalQuadratic (leg leg_gram)
open LeanProofs.IPRA.Analysis.RationalRowPrefix (signed_value)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode_represents normalize_one)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algMul algNorm_star algStar basisTraceGram basisTraceGram_at basisTraceGram_symmetric
   colOfMat colOfMat_at isCommRatAlg isRatAlg isStarAlg isStarAlgBasis regRep regRep_add
   regRep_congr_matEq regRep_neg regRep_scale regRep_stdCol stdCol stdCol_diag stdCol_off
   subst_basisTraceGram subst_colOfMat subst_inRegAlg subst_regRep subst_stdCol)
open LeanProofs.IPRA.Analysis.RationalSelectedTests (algMul_assoc)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Analysis.RationalTwoByTwo
  (at00 at01 at10 at11 column_eq dot dot_congr first_line gram_square high low of_entries
   pair pair_entries product second first stack square square_entries sum_square
   subst_pair subst_square integer_generators integer_negative integer_square)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd val_not_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.FourSquares (Wf four_squares)
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat)

-- ============================================================================
-- Section 1: Monic quadratic integral closure in `OrderProgram.Maximal`
-- ============================================================================

section MonicQuadraticClosure

private theorem divide_of_monic_quadratic_prf {n : ℕ} {Γ : List (Fm PTm n)}
    {E e d D U Z b X : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hb : Γ ⊢[PRAAx] le one b)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (hquad : Γ ⊢[PRAAx] matEq (algMul E d U U)
      (matAdd (scaleMat (natCode b) U d one) (scaleMat (natCode (b * b)) Z d one) d one) d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E (identityMat d) d U b) d X) :
    Γ ⊢[PRAAx] latticeMem (scaleMat (natCode b) (idealKernel E (identityMat d) d U b) d d) d
      (algMul E d U X) := by
  let I := identityMat d
  let L := idealKernel E I d U b
  have u_id : Γ ⊢[PRAAx] fullIdeal E I d := order_ideal ord
  have hL : Γ ⊢[PRAAx] fullIdeal E L d := kernel_full ord u_id iu hb
  have hbL : Γ ⊢[PRAAx] fullIdeal E (scaleMat (natCode b) L d d) d := dilation_full ord hL hb
  have hbI : Γ ⊢[PRAAx] fullIdeal E (scaleMat (natCode b) I d d) d := dilation_full ord u_id hb
  have hd : Γ ⊢[PRAAx] le one d := ord.andE₂.andE₂.andE₂.andE₂
  have hbase : Γ ⊢[PRAAx] integerBasis E d := ord.andE₂.andE₁
  have halg : Γ ⊢[PRAAx] isCommRatAlg E e d := ord.andE₁.andE₁
  have mxI : Γ ⊢[PRAAx] latticeMem I d X :=
    code_zero_of_product u_id.andE₁ u_id.andE₂.andE₁ hd ix ix (matEq_symm (matMul_id_left X d one))
  have hUX_bI : Γ ⊢[PRAAx] latticeMem (scaleMat (natCode b) I d d) d (algMul E d U X) :=
    (kernel_scale_iff ord u_id hb iu ix mxI).iffMp mx
  have iUX : Γ ⊢[PRAAx] integerRect (algMul E d U X) d one := integer_product hbase iu ix
  have hy_ex := product_of_code_zero hbI.andE₁ hbI.andE₂.andE₁ iUX hUX_bI
  let Y := RationalCosetCode.witness (scaleMat (natCode b) I d d) d (algMul E d U X) (zeroMat d one)
  have iY : Γ ⊢[PRAAx] integerRect Y d one := hy_ex.andE₁
  have hUX_eq : Γ ⊢[PRAAx] matEq (algMul E d U X) (scaleMat (natCode b) Y d one) d one :=
    ipra_chain matEq_trans [
      hy_ex.andE₂,
      scaleMat_mul_right (natCode b) I Y d d one,
      scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left Y d one)]
  have hZX_int : Γ ⊢[PRAAx] integerRect (algMul E d Z X) d one := integer_product hbase iz ix
  let W := matAdd Y (algMul E d Z X) d one
  have hW_int : Γ ⊢[PRAAx] integerRect W d one := integer_add iY hZX_int
  have hUY_scaled : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) (algMul E d U Y) d one)
      (scaleMat (natCode b) (scaleMat (natCode b) (matAdd Y (algMul E d Z X) d one) d one) d one)
      d one := by
    have h1 : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) (algMul E d U Y) d one)
        (algMul E d U (algMul E d U X)) d one :=
      ipra_chain matEq_trans [
        matEq_symm (scaleMat_mul_left (natCode b) (regRep E d U) Y d d one),
        matMul_congr_right (regRep E d U) d d one (matEq_symm hUX_eq)]
    have h2 : Γ ⊢[PRAAx] matEq (algMul E d U (algMul E d U X))
        (algMul E d (algMul E d U U) X) d one :=
      matEq_symm (algMul_assoc halg.andE₁ U U X)
    have h3 : Γ ⊢[PRAAx] matEq (algMul E d (algMul E d U U) X)
        (matAdd (scaleMat (natCode b) (algMul E d U X) d one)
          (scaleMat (natCode (b * b)) (algMul E d Z X) d one) d one) d one :=
      ipra_chain matEq_trans [
        matMul_congr_left X d d one (regRep_congr_matEq hquad),
        matMul_congr_left X d d one (regRep_add E d _ _),
        matMul_add_left _ _ X d d one,
        matAdd_congr_matEq
          (matEq_trans (matMul_congr_left X d d one (regRep_scale (natCode b) E d U))
            (scaleMat_mul_right (natCode b) (regRep E d U) X d d one))
          (matEq_trans (matMul_congr_left X d d one (regRep_scale (natCode (b * b)) E d Z))
            (scaleMat_mul_right (natCode (b * b)) (regRep E d Z) X d d one))]
    have h4a : Γ ⊢[PRAAx] matEq
        (scaleMat (natCode b) (algMul E d U X) d one)
        (scaleMat (natCode (b * b)) Y d one) d one :=
      matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hUX_eq)
        (nat_scale_mul b b Y d one)
    have h4b : Γ ⊢[PRAAx] matEq
        (matAdd (scaleMat (natCode b) (algMul E d U X) d one)
          (scaleMat (natCode (b * b)) (algMul E d Z X) d one) d one)
        (matAdd (scaleMat (natCode (b * b)) Y d one)
          (scaleMat (natCode (b * b)) (algMul E d Z X) d one) d one) d one :=
      matAdd_congr_matEq h4a (matEq_refl _ d one)
    have h4c : Γ ⊢[PRAAx] matEq
        (matAdd (scaleMat (natCode (b * b)) Y d one)
          (scaleMat (natCode (b * b)) (algMul E d Z X) d one) d one)
        (scaleMat (natCode (b * b)) (matAdd Y (algMul E d Z X) d one) d one) d one :=
      matEq_symm (RationalMatrixDistributivity.scaleMat_add (natCode (b * b)) Y (algMul E d Z X) d one)
    have h4d : Γ ⊢[PRAAx] matEq
        (scaleMat (natCode (b * b)) (matAdd Y (algMul E d Z X) d one) d one)
        (scaleMat (natCode b) (scaleMat (natCode b) (matAdd Y (algMul E d Z X) d one) d one) d one) d one :=
      matEq_symm (nat_scale_mul b b (matAdd Y (algMul E d Z X) d one) d one)
    exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matEq_trans h4b (matEq_trans h4c h4d))))
  have hUY_eq : Γ ⊢[PRAAx] matEq (algMul E d U Y)
      (scaleMat (natCode b) (matAdd Y (algMul E d Z X) d one) d one) d one :=
    cancel_scale hb hUY_scaled
  have hUY_bI : Γ ⊢[PRAAx] latticeMem (scaleMat (natCode b) I d d) d (algMul E d U Y) :=
    code_zero_of_product hbI.andE₁ hbI.andE₂.andE₁ hd (integer_product hbase iu iY) hW_int
      (matEq_trans hUY_eq
        (matEq_trans
          (scaleMat_congr_matEq (rationalEq_refl (natCode b)) (matEq_symm (matMul_id_left W d one)))
          (matEq_symm (scaleMat_mul_right (natCode b) I W d d one))))
  have myI : Γ ⊢[PRAAx] latticeMem I d Y :=
    code_zero_of_product u_id.andE₁ u_id.andE₂.andE₁ hd iY iY (matEq_symm (matMul_id_left Y d one))
  have myL : Γ ⊢[PRAAx] latticeMem L d Y :=
    (kernel_scale_iff ord u_id hb iu iY myI).iffMpr hUY_bI
  have hy_fac := product_of_code_zero hL.andE₁ hL.andE₂.andE₁ iY myL
  let Z_L := RationalCosetCode.witness L d Y (zeroMat d one)
  have hUX_bL : Γ ⊢[PRAAx] latticeMem (scaleMat (natCode b) L d d) d (algMul E d U X) :=
    code_zero_of_product hbL.andE₁ hbL.andE₂.andE₁ hd iUX hy_fac.andE₁
      (matEq_trans hUX_eq
        (matEq_trans
          (scaleMat_congr_matEq (rationalEq_refl (natCode b)) hy_fac.andE₂)
          (matEq_symm (scaleMat_mul_right (natCode b) L Z_L d d one))))
  exact hUX_bL

/-- If `U, Z` are integral in a maximal `OrderProgram` `p` and `U² = b·U + b²·Z` for `b ≥ 1`,
then `U / b` (`divideVector U p.d b`) is integral in `p` with `U = b · (U / b)`. -/
theorem maximal_divide_of_monic_quadratic {M : PRAModel} {x : M.V}
    {p : OrderProgram} {U Z b : PTm 1}
    (h : p.Maximal M x)
    (hb : le one b ∈ theory M x)
    (iu : integerRect U p.d one ∈ theory M x)
    (iz : integerRect Z p.d one ∈ theory M x)
    (hquad : matEq (algMul p.E p.d U U)
      (matAdd (scaleMat (natCode b) U p.d one)
        (scaleMat (natCode (b * b)) Z p.d one) p.d one) p.d one ∈ theory M x) :
    integerRect (divideVector U p.d b) p.d one ∈ theory M x ∧
      matEq U (scaleMat (natCode b) (divideVector U p.d b) p.d one) p.d one ∈ theory M x := by
  have hL : fullIdeal p.E (idealKernel p.E (identityMat p.d) p.d U b) p.d ∈ theory M x :=
    ipra_fact [ord := h.data, hb, iu] => kernel_full ord (order_ideal ord) iu hb
  have hstab : stabilizes p.E (idealKernel p.E (identityMat p.d) p.d U b) p.d U b ∈ theory M x := by
    ipra_derive [ord := h.data, hL, hb, iu, iz, hquad]
    unfold stabilizes columnsIn
    ipra_enter [hj] with [ord, hL, hb, iu, iz, hquad] using
      [subst_orderData, subst_fullIdeal, subst_integerRect, subst_latticeMem,
       subst_colOfMat, subst_scaleMat, subst_natCode, subst_multiplied,
       subst_idealKernel, subst_identityMat]
    let X := colOfMat (idealKernel (Syn.shift p.E) (identityMat (Syn.shift p.d)) (Syn.shift p.d) (Syn.shift U) (Syn.shift b))
      (var 0) (Syn.shift p.d)
    have ix : _ ⊢[PRAAx] integerRect X (Syn.shift p.d) one := integer_column hL.andE₁ hj
    have mx : _ ⊢[PRAAx] latticeMem
        (idealKernel (Syn.shift p.E) (identityMat (Syn.shift p.d)) (Syn.shift p.d) (Syn.shift U) (Syn.shift b))
        (Syn.shift p.d) X := ideal_column ord hL hj
    have hmem := divide_of_monic_quadratic_prf ord hb iu iz hquad ix mx
    exact (stabilizer_column ord hL iu hb hj).iffMpr hmem
  have hhit := h.test b hb hL iu hstab
  have hspec := ipra_fact [hb, iu, hhit] => divideVector_spec hb iu hhit
  exact ⟨ipra_fact [hspec] => hspec.andE₁, ipra_fact [hspec] => hspec.andE₂⟩

end MonicQuadraticClosure

-- ============================================================================
-- Section 2: Pure imaginary quadratic order `ℤ[√(-d)]`
-- ============================================================================

section PureQuadraticOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Companion matrix `[[0, -d], [1, 0]]` for `ω² + d = 0`. -/
def pureCompanion (d : PTm n) : PTm n :=
  square scalarZero (negative (natCode d)) scalarOne scalarZero

/-- Complex conjugation `diag(1, -1)` in the basis `[1, √(-d)]`. -/
def pureConj : PTm n :=
  square scalarOne scalarZero scalarZero (negative scalarOne)

/-- Conjugate companion matrix `[[0, d], [-1, 0]]`. -/
def pureConjugate (d : PTm n) : PTm n :=
  square scalarZero (natCode d) (negative scalarOne) scalarZero

/-- Basis table `[I₂, pureCompanion d]` for `ℤ[√(-d)]`. -/
def pureBasis (d : PTm n) : PTm n :=
  pair (identityMat two) (pureCompanion d)

/-- Trace metric `diag(2, 2d)` for `ℤ[√(-d)]`. -/
def pureMetric (d : PTm n) : PTm n :=
  square (natCode two) scalarZero scalarZero (natCode (two * d))

/-- Integral adjugate `diag(d, 1)` satisfying `pureMetric d * pureAdjugate d = (2d) · I₂`. -/
def pureAdjugate (d : PTm n) : PTm n :=
  square (natCode d) scalarZero scalarZero scalarOne

/-- Corner block `[[0, 1], [0, 0]]` giving Gram matrix `diag(0, 1)`. -/
def pureCorner : PTm n :=
  square scalarZero scalarOne scalarZero scalarZero

/-- Six-row dual frame built from four-square witnesses `x² + y² + z² + t² = d`. -/
def pureFrame (x y z t : PTm n) : PTm n :=
  vcatMat (vcatMat (leg x y) (leg z t) two two two) pureCorner (two + two) two two

/-- Parameterized `TraceOrder` for `ℤ[√(-d)]` with four-square witnesses `(x, y, z, t)`. -/
def pureQuadraticTables (d x y z t : PTm n) : TraceOrder n :=
  ⟨pureBasis d, stdCol two zero, pureConj, two, pureFrame x y z t, two + two + two, two * d⟩

/-- Canonical `TraceOrder` for `ℤ[√(-d)]` using `FourSquares.Wf`. -/
def pureQuadraticTraceOrder (d : PTm n) : TraceOrder n :=
  pureQuadraticTables d (Wf d 0) (Wf d 1) (Wf d 2) (Wf d 3)

/-- Canonical `OrderProgram` for `ℤ[√(-d)]` with entry bound `d`. -/
def pureQuadraticOrderProgram (d : PTm 1) : OrderProgram :=
  traceToOrderProgram (pureQuadraticTraceOrder d) d

ipra_subst pureCompanion [subst_square, subst_scalarZero, subst_scalarOne, subst_negative, subst_natCode]
ipra_subst pureConj [subst_square, subst_scalarZero, subst_scalarOne, subst_negative]
ipra_subst pureConjugate [subst_square, subst_scalarZero, subst_scalarOne, subst_negative, subst_natCode]
ipra_subst pureBasis [subst_pair, subst_identityMat, subst_pureCompanion]
ipra_subst pureMetric [subst_square, subst_natCode, subst_scalarZero]
ipra_subst pureAdjugate [subst_square, subst_natCode, subst_scalarZero, subst_scalarOne]
ipra_subst pureCorner [subst_square, subst_scalarZero, subst_scalarOne]

private theorem pure_companion_column (d : PTm n) :
    Γ ⊢[PRAAx] matEq (colOfMat (pureCompanion d) zero two) (stdCol two one) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  exact RationalTwoByTwo.columns
    ((at00 _ _ _ _).eqTrans (identityMat_off _ _ _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (identityMat_diag _ _ _ high high (.eqRefl _)).eqSymm)

private theorem pure_algebra (d : PTm n) :
    Γ ⊢[PRAAx] isCommRatAlg (pureBasis d) (stdCol two zero) two :=
  RationalTwoByTwo.companion_algebra (pure_companion_column d)

private theorem pure_power_basis (d : PTm n) :
    Γ ⊢[PRAAx] powerBasis (pureBasis d) two :=
  RationalTwoByTwo.powers (pure_companion_column d)

private theorem pure_basis_zero (d : PTm n) :
    Γ ⊢[PRAAx] entry (pureBasis d) zero ≐ identityMat two := first _ _

private theorem pure_basis_one (d : PTm n) :
    Γ ⊢[PRAAx] entry (pureBasis d) one ≐ pureCompanion d := second _ _

private theorem pure_involution :
    Γ ⊢[PRAAx] matEq (matMul (pureConj : PTm n) pureConj two two two)
      (identityMat (two : PTm n)) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans ?_ (of_entries
    ((at00 _ _ _ _).eqTrans (identityMat_diag _ _ _ low low (.eqRefl _)).eqSymm)
    ((at01 _ _ _ _).eqTrans (identityMat_off _ _ _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (identityMat_off _ _ _ high low (Order.ne_symm ne)).eqSymm)
    ((at11 _ _ _ _).eqTrans (identityMat_diag _ _ _ high high (.eqRefl _)).eqSymm))
  unfold pureConj
  apply product <;> unfold dot <;> ipra_natcode

private theorem pure_conjugate_companion (d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul pureConj (matMul (pureCompanion d) pureConj two two two) two two two)
      (pureConjugate d) two two := by
  let T := square scalarZero (natCode d) scalarOne scalarZero
  have mid : Γ ⊢[PRAAx] matEq (matMul (pureCompanion d) pureConj two two two) T two two := by
    unfold pureCompanion pureConj T
    apply product <;> unfold dot <;> ipra_natcode
  refine matEq_trans (matMul_congr_right _ _ _ _ mid) ?_
  unfold pureConj T pureConjugate
  apply product <;> unfold dot <;> ipra_natcode

private theorem pure_commute (d : PTm n) :
    Γ ⊢[PRAAx] RationalCyclicAction.commutes (pureCompanion d) (pureConjugate d) two := by
  have h1 : Γ ⊢[PRAAx] matEq (matMul (pureCompanion d) (pureConjugate d) two two two)
      (square (natCode d) scalarZero scalarZero (natCode d)) two two := by
    unfold pureCompanion pureConjugate; apply product <;> unfold dot <;> ipra_natcode
  have h2 : Γ ⊢[PRAAx] matEq (matMul (pureConjugate d) (pureCompanion d) two two two)
      (square (natCode d) scalarZero scalarZero (natCode d)) two two := by
    unfold pureConjugate pureCompanion; apply product <;> unfold dot <;> ipra_natcode
  exact matEq_trans h1 (matEq_symm h2)

private theorem pure_regular_zero (d : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (colOfMat pureConj zero two))
      (identityMat two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine RationalTwoByTwo.regular (pure_companion_column d)
    (RationalCyclicAction.commute_id _ _) (RationalTwoByTwo.columns ?_ ?_)
  · exact (identityMat_diag _ _ _ low low (.eqRefl _)).eqTrans (at00 _ _ _ _).eqSymm
  · exact (identityMat_off _ _ _ high low (Order.ne_symm ne)).eqTrans (at10 _ _ _ _).eqSymm

private theorem pure_regular_one (d : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (colOfMat pureConj one two))
      (pureConjugate d) two two := by
  refine RationalTwoByTwo.regular (pure_companion_column d) (pure_commute d)
    (RationalTwoByTwo.columns ?_ ?_)
  · exact (at00 _ _ _ _).eqTrans (at01 _ _ _ _).eqSymm
  · exact (at10 _ _ _ _).eqTrans (at11 _ _ _ _).eqSymm

theorem pureQuadratic_star (d : PTm n) :
    Γ ⊢[PRAAx] isStarAlg (pureBasis d) (stdCol two zero) pureConj two := by
  refine .andI (pure_algebra d) (.andI pure_involution ?_)
  unfold isStarAlgBasis
  ipra_enter [hi] using [subst_matEq, subst_matMul, subst_entry, subst_pureBasis, subst_pureConj,
    subst_regRep, subst_colOfMat]
  ipra_scope i sh _
  ipra_rcases bit_of_lt_two hi as l | r
  · ipra_rw [l, pure_basis_zero (sh d)] using
      [subst_matEq, subst_matMul, subst_entry, subst_regRep, subst_colOfMat]
    exact matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_left _ _ _))
      (matEq_trans pure_involution (matEq_symm (pure_regular_zero _)))
  · ipra_rw [r, pure_basis_one (sh d)] using
      [subst_matEq, subst_matMul, subst_entry, subst_regRep, subst_colOfMat]
    exact matEq_trans (pure_conjugate_companion _) (matEq_symm (pure_regular_one _))

private theorem pure_gram_at {i j A B : PTm n} (d : PTm n)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (a : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two (colOfMat pureConj i two)) A two two)
    (b : Γ ⊢[PRAAx] entry (pureBasis d) j ≐ B) :
    Γ ⊢[PRAAx] cell (basisTraceGram (pureBasis d) pureConj two) i j ≐
      matTrace (matMul A B two two two) two :=
  (RationalStarAlgebraTraceForm.basisTraceGram_at _ _ _ _ _ hi hj).eqTrans
    (matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ a)
      (matMul_congr_right _ _ _ _ (matEq_of_eq b))))

private theorem pure_trace_square (a b c d : PTm n) :
    Γ ⊢[PRAAx] matTrace (square a b c d) two ≐ add a d := by
  refine (RationalTwoByTwo.sum_two diagSumBody _).eqTrans ?_
  simp only [term, inst2_diagSumBody]
  exact add_congr (at00 _ _ _ _) (at11 _ _ _ _)

theorem pureQuadratic_trace_metric (d : PTm n) :
    Γ ⊢[PRAAx] matEq (basisTraceGram (pureBasis d) pureConj two) (pureMetric d) two two := by
  have g00 : Γ ⊢[PRAAx] cell (basisTraceGram (pureBasis d) pureConj two) zero zero ≐ natCode two := by
    have h : Γ ⊢[PRAAx] cell (basisTraceGram (pureBasis d) pureConj two) zero zero ≐
        matTrace (identityMat two) two :=
      (pure_gram_at d low low (pure_regular_zero d) (pure_basis_zero d)).eqTrans
        (matTrace_congr_matEq (matMul_id_left (identityMat two) two two))
    refine h.eqTrans ?_
    have hid : Γ ⊢[PRAAx] matEq (identityMat two) (square scalarOne scalarZero scalarZero scalarOne) two two := by
      have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
      exact of_entries
        ((identityMat_diag _ _ _ low low (.eqRefl _)).eqTrans (at00 _ _ _ _).eqSymm)
        ((identityMat_off _ _ _ low high ne).eqTrans (at01 _ _ _ _).eqSymm)
        ((identityMat_off _ _ _ high low (Order.ne_symm ne)).eqTrans (at10 _ _ _ _).eqSymm)
        ((identityMat_diag _ _ _ high high (.eqRefl _)).eqTrans (at11 _ _ _ _).eqSymm)
    exact (matTrace_congr_matEq hid).eqTrans ((pure_trace_square _ _ _ _).eqTrans (by ipra_natcode))
  have g01 : Γ ⊢[PRAAx] cell (basisTraceGram (pureBasis d) pureConj two) zero one ≐ scalarZero :=
    (pure_gram_at d low high (pure_regular_zero d) (pure_basis_one d)).eqTrans
      ((matTrace_congr_matEq (matMul_id_left (pureCompanion d) two two)).eqTrans
        ((pure_trace_square _ _ _ _).eqTrans (by ipra_natcode)))
  have g10 : Γ ⊢[PRAAx] cell (basisTraceGram (pureBasis d) pureConj two) one zero ≐ scalarZero :=
    (pure_gram_at d high low (pure_regular_one d) (pure_basis_zero d)).eqTrans
      ((matTrace_congr_matEq (matMul_id_right (pureConjugate d) two two)).eqTrans
        ((pure_trace_square _ _ _ _).eqTrans (by ipra_natcode)))
  have g11 : Γ ⊢[PRAAx] cell (basisTraceGram (pureBasis d) pureConj two) one one ≐ natCode (two * d) := by
    have hnorm : Γ ⊢[PRAAx] matEq (matMul (pureConjugate d) (pureCompanion d) two two two)
        (square (natCode d) scalarZero scalarZero (natCode d)) two two := by
      unfold pureConjugate pureCompanion; apply product <;> unfold dot <;> ipra_natcode
    exact (pure_gram_at d high high (pure_regular_one d) (pure_basis_one d)).eqTrans
      ((matTrace_congr_matEq hnorm).eqTrans
        ((pure_trace_square _ _ _ _).eqTrans (NaturalCodeTactic.double d)))
  exact of_entries (g00.eqTrans (at00 _ _ _ _).eqSymm) (g01.eqTrans (at01 _ _ _ _).eqSymm)
    (g10.eqTrans (at10 _ _ _ _).eqSymm) (g11.eqTrans (at11 _ _ _ _).eqSymm)

private theorem pure_integral_entry (t : PTm n) : Γ ⊢[PRAAx] denominatorOf (natCode t) ≐ one :=
  RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat t)

private theorem pure_integer_basis (d : PTm n) : Γ ⊢[PRAAx] integerBasis (pureBasis d) two :=
  integer_generators (integer_square (pure_integral_entry zero)
    (integer_negative (pure_integral_entry d)) (pure_integral_entry one) (pure_integral_entry zero))

private theorem pure_integer_conj : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integerMatrix (pureConj : PTm n) two :=
  integer_square (pure_integral_entry one) (pure_integral_entry zero)
    (pure_integral_entry zero) (integer_negative (pure_integral_entry one))

private theorem pure_times_adjugate (d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (pureMetric d) (pureAdjugate d) two two two)
      (border (two * d) two) two two := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans ?_ (of_entries
    ((at00 _ _ _ _).eqTrans (border_diag_at _ low).eqSymm)
    ((at01 _ _ _ _).eqTrans (border_off _ low high ne).eqSymm)
    ((at10 _ _ _ _).eqTrans (border_off _ high low (Order.ne_symm ne)).eqSymm)
    ((at11 _ _ _ _).eqTrans (border_diag_at _ high).eqSymm))
  unfold pureMetric pureAdjugate
  apply product <;> unfold dot <;> ipra_natcode

private theorem pure_frame_gram {d x y z t : PTm n}
    (repr : Γ ⊢[PRAAx] x * x + y * y + (z * z + t * t) ≐ d) :
    let r := two + two + two
    Γ ⊢[PRAAx] matEq (metricGram (identityMat r) (pureFrame x y z t) r two)
      (pureAdjugate d) two two := by
  intro r
  have corner_g : Γ ⊢[PRAAx] matEq (RationalTwoByTwo.gram (pureCorner : PTm n) two two)
      (square scalarZero scalarZero scalarZero scalarOne) two two := by
    unfold pureCorner; apply gram_square <;> unfold dot <;> ipra_natcode
  have lengths : Γ ⊢[PRAAx] matEq
      (RationalTwoByTwo.gram (vcatMat (leg x y) (leg z t) two two two) (two + two) two)
      (RationalQuadratic.firstOnly (x * x + y * y + (z * z + t * t))) two two := by
    refine matEq_trans (stack (leg_gram x y) (leg_gram z t)) ?_
    unfold RationalQuadratic.firstOnly
    apply sum_square <;> ipra_natcode
  refine matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))
    (matEq_trans (stack lengths corner_g) ?_)
  unfold RationalQuadratic.firstOnly pureAdjugate
  apply sum_square
  · exact Prf.eqTrans (by ipra_natcode) (natCode_congr repr)
  · ipra_natcode
  · ipra_natcode
  · ipra_natcode

private theorem pure_capped {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] diagLe (pureAdjugate d) (border (two * d) two) two := by
  have hd_le : Γ ⊢[PRAAx] le d (two * d) :=
    le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d Common.one_le_two)
  have h1_le : Γ ⊢[PRAAx] le one (two * d) := le_trans hd hd_le
  unfold diagLe
  ipra_enter [hi] with [hd_le, h1_le] using [subst_rationalLE, subst_cell, subst_pureAdjugate, subst_border]
  ipra_rcases bit_of_lt_two hi as l | r with [hd_le, h1_le]
  · ipra_rw [l] using [subst_rationalLE, subst_cell]
    exact rationalLE_congr (at00 _ _ _ _).eqSymm (border_diag_at _ low).eqSymm (natCode_order _ _ hd_le)
  · ipra_rw [r] using [subst_rationalLE, subst_cell]
    exact rationalLE_congr (at11 _ _ _ _).eqSymm (border_diag_at _ high).eqSymm (natCode_order _ _ h1_le)

theorem pureQuadratic_valid {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] (pureQuadraticTraceOrder d).valid := by
  have h2d : Γ ⊢[PRAAx] le two (two * d) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hd)
  have hrepr : Γ ⊢[PRAAx] Wf d 0 * Wf d 0 + Wf d 1 * Wf d 1 + (Wf d 2 * Wf d 2 + Wf d 3 * Wf d 3) ≐ d :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ _).eqTrans (four_squares d)
  have pairing := pure_frame_gram hrepr
  have cert : Γ ⊢[PRAAx] dualWitness (pureMetric d) (pureFrame (Wf d 0) (Wf d 1) (Wf d 2) (Wf d 3))
      two (two + two + two) (two * d) :=
    .andI (le_trans Common.one_le_two h2d)
      (.andI (matEq_trans (matMul_congr_right _ _ _ _ pairing) (pure_times_adjugate d))
        (diagLe_congr (matEq_symm pairing) (matEq_refl _ _ _) (pure_capped hd)))
  have cert' := dual_congr (matEq_symm (pureQuadratic_trace_metric d)) cert
  exact .andI Common.one_le_two (.andI (pureQuadratic_star d) (.andI (pure_integer_basis d)
    (.andI pure_integer_conj (.andI (power_top (pure_power_basis d) Common.one_le_two) cert'))))

private theorem matEq_two_two {A B : PTm n}
    (h00 : Γ ⊢[PRAAx] rationalEq (cell A zero zero) (cell B zero zero))
    (h01 : Γ ⊢[PRAAx] rationalEq (cell A zero one) (cell B zero one))
    (h10 : Γ ⊢[PRAAx] rationalEq (cell A one zero) (cell B one zero))
    (h11 : Γ ⊢[PRAAx] rationalEq (cell A one one) (cell B one one)) :
    Γ ⊢[PRAAx] matEq A B two two := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] with [h00, h01, h10, h11] using [subst_cell, subst_rationalEq]
  ipra_rcases bit_of_lt_two hi as i0 | i1 with [h00, h01, h10, h11]
  · ipra_rcases bit_of_lt_two hj as j0 | j1 with [h00, h01]
    · ipra_rw [i0.wk, j0] using [subst_rationalEq, subst_cell]; exact h00
    · ipra_rw [i0.wk, j1] using [subst_rationalEq, subst_cell]; exact h01
  · ipra_rcases bit_of_lt_two hj as j0 | j1 with [h10, h11]
    · ipra_rw [i1.wk, j0] using [subst_rationalEq, subst_cell]; exact h10
    · ipra_rw [i1.wk, j1] using [subst_rationalEq, subst_cell]; exact h11

private theorem pure_fixed_second {v : PTm n}
    (fix : Γ ⊢[PRAAx] matEq (matMul (pureConj : PTm n) v two two one) v two one) :
    Γ ⊢[PRAAx] rationalEq (cell v one zero) scalarZero := by
  have hz : Γ ⊢[PRAAx] lt (zero : PTm n) one := le_refl one
  let P₁ : PTm n := square scalarZero scalarZero scalarZero scalarOne
  have hsub : Γ ⊢[PRAAx] matEq (matSub (identityMat two) (pureConj : PTm n) two two)
      (matAdd P₁ P₁ two two) two two := by
    apply matEq_two_two
    · exact rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two two zero zero low low))
        (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
          (rationalEq_of_eq (identityMat_diag two zero zero low low (.eqRefl _)))
          (rationalEq_of_eq (at00 _ _ _ _)))
        (rationalEq_trans (rationalEq_of_eq (by unfold RationalDivision.subtract; ipra_natcode :
            Γ ⊢[PRAAx] RationalDivision.subtract scalarOne scalarOne ≐ add scalarZero scalarZero))
        (rationalEq_trans (rationalEq_symm (rationalEq_add_congr
          (rationalEq_of_eq (at00 _ _ _ _)) (rationalEq_of_eq (at00 _ _ _ _))))
        (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ two two zero zero low low).eqSymm))))
    · exact rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two two zero one low high))
        (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
          (rationalEq_of_eq (identityMat_off two zero one low high (Common.ne_of_lt hz)))
          (rationalEq_of_eq (at01 _ _ _ _)))
        (rationalEq_trans (rationalEq_of_eq (by unfold RationalDivision.subtract; ipra_natcode :
            Γ ⊢[PRAAx] RationalDivision.subtract scalarZero scalarZero ≐ add scalarZero scalarZero))
        (rationalEq_trans (rationalEq_symm (rationalEq_add_congr
          (rationalEq_of_eq (at01 _ _ _ _)) (rationalEq_of_eq (at01 _ _ _ _))))
        (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ two two zero one low high).eqSymm))))
    · exact rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two two one zero high low))
        (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
          (rationalEq_of_eq (identityMat_off two one zero high low (Order.ne_symm (Common.ne_of_lt hz))))
          (rationalEq_of_eq (at10 _ _ _ _)))
        (rationalEq_trans (rationalEq_of_eq (by unfold RationalDivision.subtract; ipra_natcode :
            Γ ⊢[PRAAx] RationalDivision.subtract scalarZero scalarZero ≐ add scalarZero scalarZero))
        (rationalEq_trans (rationalEq_symm (rationalEq_add_congr
          (rationalEq_of_eq (at10 _ _ _ _)) (rationalEq_of_eq (at10 _ _ _ _))))
        (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ two two one zero high low).eqSymm))))
    · exact rationalEq_trans (rationalEq_of_eq (matSub_at _ _ two two one one high high))
        (rationalEq_trans (RationalDivision.rationalEq_subtract_congr
          (rationalEq_of_eq (identityMat_diag two one one high high (.eqRefl _)))
          (rationalEq_of_eq (at11 _ _ _ _)))
        (rationalEq_trans (rationalEq_of_eq (by unfold RationalDivision.subtract; ipra_natcode :
            Γ ⊢[PRAAx] RationalDivision.subtract scalarOne (negative scalarOne) ≐ add scalarOne scalarOne))
        (rationalEq_trans (rationalEq_symm (rationalEq_add_congr
          (rationalEq_of_eq (at11 _ _ _ _)) (rationalEq_of_eq (at11 _ _ _ _))))
        (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ two two one one high high).eqSymm))))
  have htwo_add (A : PTm n) (M N : PTm n) :
      Γ ⊢[PRAAx] matEq (scaleMat (natCode two) A M N) (matAdd A A M N) M N :=
    ipra_chain matEq_trans [
      nat_scale_congr A M N (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one),
      matEq_symm (nat_scale_add one one A M N),
      matAdd_congr_matEq (scaleMat_one A M N) (scaleMat_one A M N)]
  have hzero_2 : Γ ⊢[PRAAx] matEq (scaleMat (natCode two) (matMul P₁ v two two one) two one)
      (scaleMat (natCode two) (zeroMat two one) two one) two one :=
    ipra_chain matEq_trans [
      htwo_add (matMul P₁ v two two one) two one,
      matEq_symm (matMul_add_left P₁ P₁ v two two one),
      matMul_congr_left v two two one (matEq_symm hsub),
      RationalMatrixTraceAndProjectors.matMul_sub_left (identityMat two) pureConj v two two one,
      matSub_congr_matEq (matMul_id_left v two one) fix,
      RationalMatrixTraceAndProjectors.matSub_self v two one,
      matEq_symm (RationalBlockTriangular.matAdd_zero_right (zeroMat two one) two one),
      matEq_symm (htwo_add (zeroMat two one) two one)]
  have hP1v := cancel_scale Common.one_le_two hzero_2
  have hprod : Γ ⊢[PRAAx] cell (matMul P₁ v two two one) one zero ≐
      add (multiply scalarZero (cell v zero zero)) (multiply scalarOne (cell v one zero)) :=
    (RationalTwoByTwo.product_at P₁ v high hz).eqTrans
      (dot_congr (at10 _ _ _ _) (at11 _ _ _ _) (.eqRefl _) (.eqRefl _))
  have hsimp : Γ ⊢[PRAAx] rationalEq
      (add (multiply scalarZero (cell v zero zero)) (multiply scalarOne (cell v one zero)))
      (cell v one zero) :=
    rationalEq_trans (rationalEq_add_congr
      (rationalEq_of_eq (RationalDivision.multiply_zero_left _))
      (rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_left (cell v one zero)))
        (RationalDivision.rationalEq_recode (cell v one zero))))
      (rationalEq_add_zero_left _)
  exact rationalEq_trans (rationalEq_symm hsimp)
    (rationalEq_trans (rationalEq_of_eq hprod.eqSymm)
      (rationalEq_trans (matEq_at hP1v high hz)
        (rationalEq_of_eq (RationalBlockTriangular.zeroMat_at two one one zero high hz))))

theorem pureQuadratic_field {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] RationalBlockAlgebraDeterminant.isRatField (pureBasis d) (stdCol two zero) two := by
  have ok := pureQuadratic_valid hd
  unfold TraceOrder.valid boundedOrder at ok
  ipra_rcases ok as ⟨_, s, _, _, _, w⟩
  have piv : Γ ⊢[PRAAx] RationalSymmetricFactorization.positivePivots
      (basisTraceGram (pureBasis d) pureConj two) two :=
    (dual_bounds (basisTraceGram_symmetric _ _ _ _ s) w).andE₁
  have conn : Γ ⊢[PRAAx] connected (pureBasis d) (stdCol two zero) two := by
    unfold connected
    ipra_enter [reg, idem] with [piv] using
      [subst_inRegAlg, subst_stdCol, subst_pureBasis, subst_idempotent, subst_trivialIdempotent,
       RationalSymmetricFactorization.subst_positivePivots, subst_basisTraceGram, subst_pureConj]
    ipra_scope _ sh _
    have fix := fixed_coordinates (pureQuadratic_star (sh d)) piv reg idem
    exact scalar_coordinates (pure_algebra (sh d)).andE₁ reg idem
      (first_line (pure_fixed_second fix))
  exact RationalImageProjector.field (pureQuadratic_star d) piv conn

private theorem pure_nat_bound {a H : PTm n} (h : Γ ⊢[PRAAx] le a H) :
    Γ ⊢[PRAAx] bounded (embed (natCode a)) H one :=
  (bounded_fraction_iff H (le_refl one) (le_refl one) (natCode_represents a)).iffMpr
    (mul_le_mul_right one (le_congr (zabs_ofNat a).eqSymm (.eqRefl _) h))

theorem pureQuadratic_entries {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] boundedEntries (pureBasis d) two two d := by
  have negd : Γ ⊢[PRAAx] bounded (embed (negative (natCode d))) d one :=
    bound_congr (embed_negative _).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ (le_refl one) (pure_nat_bound (le_refl d)))
  exact pair_entries (identity_entries two hd)
    (square_entries (pure_nat_bound (zero_le d)) negd (pure_nat_bound hd) (pure_nat_bound (zero_le d)))

theorem pureQuadratic_orderData {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] orderData (pureBasis d) (stdCol two zero) two d :=
  .andI (pureQuadratic_field hd)
    (.andI (pure_integer_basis d)
      (.andI (RationalNegacyclic.integer_standard low)
        (.andI (pureQuadratic_entries hd) Common.one_le_two)))

end PureQuadraticOrder

-- ============================================================================
-- Section 3: Mod-4 `NormTag` on `(pureQuadraticOrderProgram d).enlarged` (d = 4c+1)
-- ============================================================================

section PureQuadraticModFour

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pos_two_pq : Γ ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) :=
  Common.pos_of_one_le Common.one_le_two

private theorem pos_four_pq : Γ ⊢[PRAAx] (two * two : PTm n) ≐ succ (pred (two * two)) :=
  Common.pos_of_one_le (by ipra_le! : Γ ⊢[PRAAx] le one (two * two))

private theorem lt_two_four_pq : Γ ⊢[PRAAx] lt (two : PTm n) (two * two) :=
  le_congr (.eqRefl (succ two)) (by ipra_ring : Γ ⊢[PRAAx] succ two + one ≐ two * two)
    (le_add_right (succ two) one)

private theorem rem_four_one_pq : Γ ⊢[PRAAx] rem (one : PTm n) (two * two) ≐ one :=
  (Division.div_mod_of_lt pos_four_pq (by ipra_le! : Γ ⊢[PRAAx] lt one (two * two))).andE₂

private theorem rem_two_cases_pq (u : PTm n) :
    Γ ⊢[PRAAx] (rem u two ≐ zero) ⋎ (rem u two ≐ one) := by
  have hlt : Γ ⊢[PRAAx] lt (rem u two) two := (div_mod_at (x := u) pos_two_pq).andE₂
  ipra_rcases zero_or_succ (rem u two) as hz | hs with [hlt]
  · exact .orI₁ hz
  · ipra_rcases zero_or_succ (pred (rem u two)) as hp0 | hp1 with [hlt, hs]
    · exact .orI₂ (hs.eqTrans (congrSucc hp0))
    · have h2 : _ ⊢[PRAAx] le two (rem u two) :=
        le_congr (.eqRefl two)
          ((by ipra_ring : _ ⊢[PRAAx] two + pred (pred (rem u two)) ≐
            succ (succ (pred (pred (rem u two))))).eqTrans
            ((congrSucc hp1.eqSymm).eqTrans hs.eqSymm))
          (le_add_right two (pred (pred (rem u two))))
      exact .botE _ (lt_irrefl two Fm.bot (lt_of_le_of_lt h2 hlt))

private theorem rem_four_d_eq_one {c d : PTm n} (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] rem d (two * two) ≐ one :=
  (rem_of_eq (disc.eqTrans (add_comm _ one))).eqTrans
    ((Division.rem_add_mul one (two * two) c).eqTrans rem_four_one_pq)

private theorem rem_sq_d_eq_rem_sq {c d a b : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one) :
    Γ ⊢[PRAAx] rem (a * a + d * (b * b)) (two * two) ≐ rem (a * a + b * b) (two * two) := by
  have h : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ (a * a + b * b) + (two * two) * (c * (b * b)) :=
    (congrAdd (.eqRefl (a * a)) (congrMul disc (.eqRefl (b * b)))).eqTrans (by ipra_ring)
  exact (rem_of_eq h).eqTrans (Division.rem_add_mul (a * a + b * b) (two * two) (c * (b * b)))

private theorem rem_sq_four_even_pq {a : PTm n} (ha : Γ ⊢[PRAAx] rem a two ≐ zero) :
    Γ ⊢[PRAAx] rem (a * a) (two * two) ≐ zero := by
  have hf : Γ ⊢[PRAAx] a ≐ two * quo a two :=
    (div_mod_at (x := a) pos_two_pq).andE₁.eqTrans ((congrAdd (.eqRefl _) ha).eqTrans (add_zero _))
  have heq : Γ ⊢[PRAAx] a * a ≐ zero + (two * two) * (quo a two * quo a two) :=
    (congrMul hf hf).eqTrans (by ipra_ring)
  exact (rem_of_eq heq).eqTrans ((Division.rem_add_mul zero (two * two) _).eqTrans (rem_zero _))

private theorem rem_sq_four_odd_pq {a : PTm n} (ha : Γ ⊢[PRAAx] rem a two ≐ one) :
    Γ ⊢[PRAAx] rem (a * a) (two * two) ≐ one := by
  have hd : Γ ⊢[PRAAx] a ≐ two * quo a two + one :=
    (div_mod_at (x := a) pos_two_pq).andE₁.eqTrans (congrAdd (.eqRefl _) ha)
  have heq : Γ ⊢[PRAAx] a * a ≐ one + (two * two) * (quo a two * quo a two + quo a two) :=
    (congrMul hd hd).eqTrans (by ipra_ring)
  exact (rem_of_eq heq).eqTrans ((Division.rem_add_mul one (two * two) _).eqTrans rem_four_one_pq)

private theorem dvd_two_both_of_dvd_four_sum_sq {a b : PTm n}
    (h : Γ ⊢[PRAAx] dvd (two * two) (a * a + b * b)) :
    Γ ⊢[PRAAx] dvd two a ⋏ dvd two b := by
  have h10 : Γ ⊢[PRAAx] neg (rem (one : PTm n) (two * two) ≐ zero) :=
    .impI (one_ne_zero _ (rem_four_one_pq.wk.eqSymm.eqTrans Prf.hyp0))
  have h2_rem : Γ ⊢[PRAAx] rem (two : PTm n) (two * two) ≐ two :=
    (Division.div_mod_of_lt pos_four_pq lt_two_four_pq).andE₂
  have h20 : Γ ⊢[PRAAx] neg (rem (two : PTm n) (two * two) ≐ zero) :=
    .impI (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le one)
      (lt_congr (.eqRefl one) (h2_rem.wk.eqSymm.eqTrans Prf.hyp0) (le_refl two))))
  ipra_rcases rem_two_cases_pq a as ha0 | ha1 with [h, h10, h20]
  · ipra_rcases rem_two_cases_pq b as hb0 | hb1 with [h, h10, ha0]
    · exact .andI ha0 hb0
    · have hs := (Division.rem_add_congr_all
        ((rem_sq_four_even_pq ha0).eqTrans (rem_zero _).eqSymm)
        ((rem_sq_four_odd_pq hb1).eqTrans rem_four_one_pq.eqSymm)).eqTrans
        ((rem_of_eq (zero_add one)).eqTrans rem_four_one_pq)
      exact one_ne_zero _ (hs.eqSymm.eqTrans h)
  · ipra_rcases rem_two_cases_pq b as hb0 | hb1 with [h, h10, h20, ha1]
    · have hs := (Division.rem_add_congr_all
        ((rem_sq_four_odd_pq ha1).eqTrans rem_four_one_pq.eqSymm)
        ((rem_sq_four_even_pq hb0).eqTrans (rem_zero _).eqSymm)).eqTrans
        ((rem_of_eq (add_zero one)).eqTrans rem_four_one_pq)
      exact one_ne_zero _ (hs.eqSymm.eqTrans h)
    · have h2r : ((rem b two ≐ one) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx] rem (one + one) (two * two) ≐ rem two (two * two) :=
        rem_of_eq (by ipra_ring : ((rem b two ≐ one) :: (rem a two ≐ one) :: Γ) ⊢[PRAAx] one + one ≐ two)
      have hs := (Division.rem_add_congr_all
        ((rem_sq_four_odd_pq ha1).eqTrans rem_four_one_pq.eqSymm)
        ((rem_sq_four_odd_pq hb1).eqTrans rem_four_one_pq.eqSymm)).eqTrans h2r
      exact .botE _ (h20.impE (hs.eqSymm.eqTrans h))

private theorem strip_two_pow_sum_sq_d (e : PTm n) {c d K₀ a b u : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one)
    (heq : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ (pw two e * K₀) * (pw two e * K₀) * u) :
    Γ ⊢[PRAAx] dvd (pw two e) a ⋏ dvd (pw two e) b := by
  ipra_qfind_upto e with (dvd (pw two (var 0)) (Syn.shift a) ⋏ dvd (pw two (var 0)) (Syn.shift b))
  · exact .andI
      ((congrAp2 remF (.eqRefl a) (pw_zero two)).eqTrans (Division.rem_by_one a))
      ((congrAp2 remF (.eqRefl b) (pw_zero two)).eqTrans (Division.rem_by_one b))
  · let Δ := lt (var 0) (Syn.shift e) ::
      (dvd (pw two (var 0)) (Syn.shift a) ⋏ dvd (pw two (var 0)) (Syn.shift b)) ::
      Γ.map Fm.shift
    let i : PTm (n + 1) := var 0
    let a' := Syn.shift a
    let b' := Syn.shift b
    let c' := Syn.shift c
    let d' := Syn.shift d
    let e' := Syn.shift e
    let K' := Syn.shift K₀
    let u' := Syn.shift u
    have hlt : Δ ⊢[PRAAx] lt i e' := Prf.hyp0
    have hdab : Δ ⊢[PRAAx] dvd (pw two i) a' ⋏ dvd (pw two i) b' := Prf.hyp1
    have hda : Δ ⊢[PRAAx] a' ≐ pw two i * quo a' (pw two i) :=
      (div_mod_at (x := a') (Common.pos_of_one_le (pw_one_le Common.one_le_two i))).andE₁.eqTrans
        ((congrAdd (.eqRefl _) hdab.andE₁).eqTrans (add_zero _))
    have hdb : Δ ⊢[PRAAx] b' ≐ pw two i * quo b' (pw two i) :=
      (div_mod_at (x := b') (Common.pos_of_one_le (pw_one_le Common.one_le_two i))).andE₁.eqTrans
        ((congrAdd (.eqRefl _) hdab.andE₂).eqTrans (add_zero _))
    let k := monus e' (succ i)
    have hsum : Δ ⊢[PRAAx] e' ≐ succ i + k := eq_add_of_le hlt
    have hpe : Δ ⊢[PRAAx] pw two e' ≐ pw two i * (two * pw two k) := by
      have h1 : Δ ⊢[PRAAx] pw two e' ≐ pw two (succ i) * pw two k := by
        ipra_rw [hsum] using [pw, subst_ap2]
        exact pw_add two (succ i) k
      exact h1.eqTrans ((congrMul (pw_succ two i) (.eqRefl _)).eqTrans (by ipra_ring))
    have disc' : Δ ⊢[PRAAx] d' ≐ two * two * c' + one := by
      have hs : Δ ⊢[PRAAx] (d ≐ two * two * c + one).shift := disc.shift.wk.wk
      simpa [Fm.shift, Syn.shift, c', d', PTm.subst_add, PTm.subst_mul,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs
    have heq' : Δ ⊢[PRAAx] a' * a' + d' * (b' * b') ≐ (pw two e' * K') * (pw two e' * K') * u' := by
      have hs : Δ ⊢[PRAAx] (a * a + d * (b * b) ≐ (pw two e * K₀) * (pw two e * K₀) * u).shift :=
        heq.shift.wk.wk
      simpa [Fm.shift, Syn.shift, a', b', d', e', K', u', subst_ap2, PTm.subst_add, PTm.subst_mul,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs
    have hpos : Δ ⊢[PRAAx] pw two i * pw two i ≐ succ (pred (pw two i * pw two i)) :=
      Common.pos_of_one_le (Common.one_le_mul _ _ (pw_one_le Common.one_le_two i) (pw_one_le Common.one_le_two i))
    let q_a := quo a' (pw two i)
    let q_b := quo b' (pw two i)
    let m := pw two k * K'
    have hmul : Δ ⊢[PRAAx] (pw two i * pw two i) * (q_a * q_a + d' * (q_b * q_b)) ≐
        (pw two i * pw two i) * ((two * two) * (m * m * u')) := by
      have lhs := (by ipra_ring : Δ ⊢[PRAAx] (pw two i * pw two i) * (q_a * q_a + d' * (q_b * q_b)) ≐
        (pw two i * q_a) * (pw two i * q_a) + d' * ((pw two i * q_b) * (pw two i * q_b))).eqTrans
        (congrAdd (congrMul hda.eqSymm hda.eqSymm)
          (congrMul (.eqRefl _) (congrMul hdb.eqSymm hdb.eqSymm)))
      have rhs : Δ ⊢[PRAAx] (pw two e' * K') * (pw two e' * K') * u' ≐
          (pw two i * pw two i) * ((two * two) * (m * m * u')) :=
        (congrMul (congrMul (congrMul hpe (.eqRefl K'))
          (congrMul hpe (.eqRefl K'))) (.eqRefl u')).eqTrans (by dsimp only [m]; ipra_ring)
      exact lhs.eqTrans (heq'.eqTrans rhs)
    have hred : Δ ⊢[PRAAx] q_a * q_a + d' * (q_b * q_b) ≐ (two * two) * (m * m * u') :=
      Common.mul_cancel_eq hpos hmul
    have h4sum : Δ ⊢[PRAAx] dvd (two * two) (q_a * q_a + q_b * q_b) :=
      (rem_sq_d_eq_rem_sq disc').eqSymm.eqTrans
        ((rem_of_eq (hred.eqTrans (zero_add _).eqSymm)).eqTrans
          ((Division.rem_add_mul zero (two * two) _).eqTrans (rem_zero _)))
    have h2ab := dvd_two_both_of_dvd_four_sum_sq h4sum
    have ha_next : Δ ⊢[PRAAx] a' ≐ zero + pw two (succ i) * quo q_a two :=
      hda.eqTrans ((congrMul (.eqRefl _) ((div_mod_at (x := q_a) pos_two_pq).andE₁.eqTrans
        ((congrAdd (.eqRefl _) h2ab.andE₁).eqTrans (add_zero _)))).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] _ ≐ (pw two i * two) * quo q_a two).eqTrans
          ((congrMul (pw_succ two i).eqSymm (.eqRefl _)).eqTrans (zero_add _).eqSymm)))
    have hb_next : Δ ⊢[PRAAx] b' ≐ zero + pw two (succ i) * quo q_b two :=
      hdb.eqTrans ((congrMul (.eqRefl _) ((div_mod_at (x := q_b) pos_two_pq).andE₁.eqTrans
        ((congrAdd (.eqRefl _) h2ab.andE₂).eqTrans (add_zero _)))).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] _ ≐ (pw two i * two) * quo q_b two).eqTrans
          ((congrMul (pw_succ two i).eqSymm (.eqRefl _)).eqTrans (zero_add _).eqSymm)))
    exact .andI
      ((rem_of_eq ha_next).eqTrans ((Division.rem_add_mul zero _ _).eqTrans (rem_zero _)))
      ((rem_of_eq hb_next).eqTrans ((Division.rem_add_mul zero _ _).eqTrans (rem_zero _)))

theorem sum_sq_d_mod_four_of_scaled {c d K a b u : PTm n}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one)
    (hK_pos : Γ ⊢[PRAAx] le one K)
    (hu : Γ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (heq : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ K * K * u) :
    Γ ⊢[PRAAx] rem u (two * two) ≐ rem one (two * two) := by
  let e := val two K
  let K₀ := quo K (pw two e)
  have hK_fac : Γ ⊢[PRAAx] K ≐ pw two e * K₀ :=
    (div_mod_at (x := K) (Common.pos_of_one_le (pw_one_le Common.one_le_two e))).andE₁.eqTrans
      ((congrAdd (.eqRefl _) (val_dvd (p := two) (m := K))).eqTrans (add_zero _))
  have hK_succ : Γ ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK_pos
  have hnd : Γ ⊢[PRAAx] neg (dvd (pw two (succ e)) K) := val_not_dvd (p := two) (m := K) (le_refl two) hK_succ
  have hK₀_odd : Γ ⊢[PRAAx] rem K₀ two ≐ one := by
    ipra_rcases rem_two_cases_pq K₀ as h0 | h1 with [hK_fac, hnd]
    · have hf0 : _ ⊢[PRAAx] K₀ ≐ two * quo K₀ two :=
        (div_mod_at (x := K₀) pos_two_pq).andE₁.eqTrans ((congrAdd (.eqRefl _) h0).eqTrans (add_zero _))
      have hK_div : _ ⊢[PRAAx] K ≐ zero + pw two (succ e) * quo K₀ two :=
        hK_fac.eqTrans ((congrMul (.eqRefl _) hf0).eqTrans
          ((by ipra_ring : _ ⊢[PRAAx] _ ≐ (pw two e * two) * quo K₀ two).eqTrans
            ((congrMul (pw_succ two e).eqSymm (.eqRefl _)).eqTrans (zero_add _).eqSymm)))
      exact .botE _ (hnd.impE
        ((rem_of_eq hK_div).eqTrans ((Division.rem_add_mul zero _ _).eqTrans (rem_zero _))))
    · exact h1
  have hu_odd : Γ ⊢[PRAAx] rem u two ≐ one := by
    ipra_rcases rem_two_cases_pq u as h0 | h1 with [hu]
    · have h24 : ((rem u two ≐ zero) :: Γ) ⊢[PRAAx] dvd two (two * two) :=
        (rem_of_eq (zero_add (two * two)).eqSymm).eqTrans ((Division.rem_add_mul zero two two).eqTrans (rem_zero _))
      have h2g : ((rem u two ≐ zero) :: Γ) ⊢[PRAAx] dvd two (gcd (two * two) u) := gcd_greatest_of_dvd h24 h0
      have h21 : ((rem u two ≐ zero) :: Γ) ⊢[PRAAx] dvd two one := (congrAp2 remF hu (.eqRefl two)).eqSymm.eqTrans h2g
      have h1r : ((rem u two ≐ zero) :: Γ) ⊢[PRAAx] rem one two ≐ one :=
        (Division.div_mod_of_lt pos_two_pq (le_refl two)).andE₂
      exact .botE _ (one_ne_zero _ (h1r.eqSymm.eqTrans h21))
    · exact h1
  have heq' : Γ ⊢[PRAAx] a * a + d * (b * b) ≐ (pw two e * K₀) * (pw two e * K₀) * u :=
    heq.eqTrans (congrMul (congrMul hK_fac hK_fac) (.eqRefl u))
  have hd := strip_two_pow_sum_sq_d e disc heq'
  let a₀ := quo a (pw two e)
  let b₀ := quo b (pw two e)
  have ha_fac : Γ ⊢[PRAAx] a ≐ pw two e * a₀ :=
    (div_mod_at (x := a) (Common.pos_of_one_le (pw_one_le Common.one_le_two e))).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hd.andE₁).eqTrans (add_zero _))
  have hb_fac : Γ ⊢[PRAAx] b ≐ pw two e * b₀ :=
    (div_mod_at (x := b) (Common.pos_of_one_le (pw_one_le Common.one_le_two e))).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hd.andE₂).eqTrans (add_zero _))
  have hpos_pe : Γ ⊢[PRAAx] pw two e * pw two e ≐ succ (pred (pw two e * pw two e)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ (pw_one_le Common.one_le_two e) (pw_one_le Common.one_le_two e))
  have hmul : Γ ⊢[PRAAx] (pw two e * pw two e) * (a₀ * a₀ + d * (b₀ * b₀)) ≐
      (pw two e * pw two e) * (K₀ * K₀ * u) :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (pw two e * a₀) * (pw two e * a₀) +
      d * ((pw two e * b₀) * (pw two e * b₀))).eqTrans
      ((congrAdd (congrMul ha_fac.eqSymm ha_fac.eqSymm)
        (congrMul (.eqRefl _) (congrMul hb_fac.eqSymm hb_fac.eqSymm))).eqTrans
        (heq'.eqTrans (by ipra_ring)))
  have hred : Γ ⊢[PRAAx] a₀ * a₀ + d * (b₀ * b₀) ≐ K₀ * K₀ * u := Common.mul_cancel_eq hpos_pe hmul
  have hK2 : Γ ⊢[PRAAx] rem (K₀ * K₀) (two * two) ≐ rem one (two * two) :=
    (rem_sq_four_odd_pq hK₀_odd).eqTrans rem_four_one_pq.eqSymm
  have hmod : Γ ⊢[PRAAx] rem (a₀ * a₀ + b₀ * b₀) (two * two) ≐ rem u (two * two) :=
    ((rem_sq_d_eq_rem_sq disc).eqSymm.eqTrans (rem_of_eq hred)).eqTrans
      ((Division.rem_mul_congr_all hK2 (.eqRefl _)).eqTrans (rem_of_eq (one_mul u)))
  have h2u : Γ ⊢[PRAAx] rem (rem u (two * two)) two ≐ one :=
    (rem_rem_of_dvd (x := u) (d := two) (M := two * two)
      ((rem_of_eq (zero_add (two * two)).eqSymm).eqTrans
        ((Division.rem_add_mul zero two two).eqTrans (rem_zero _)))).eqTrans hu_odd
  have h0_bad : Γ ⊢[PRAAx] neg (rem u (two * two) ≐ zero) :=
    .impI (one_ne_zero _ (h2u.wk.eqSymm.eqTrans ((congrAp2 remF Prf.hyp0 (.eqRefl two)).eqTrans (rem_zero two))))
  have h2_bad : Γ ⊢[PRAAx] neg (rem u (two * two) ≐ two) :=
    .impI (one_ne_zero _ (h2u.wk.eqSymm.eqTrans ((congrAp2 remF Prf.hyp0 (.eqRefl two)).eqTrans
      ((rem_of_eq ((zero_add two).eqSymm.eqTrans (congrAdd (.eqRefl zero) (Common.mul_one_right two).eqSymm))).eqTrans
        ((Division.rem_add_mul zero two one).eqTrans (rem_zero two))))))
  ipra_rcases rem_two_cases_pq a₀ as ha0 | ha1 with [hmod, h0_bad, h2_bad]
  · ipra_rcases rem_two_cases_pq b₀ as hb0 | hb1 with [hmod, h0_bad, ha0]
    · have hs := (Division.rem_add_congr_all
        ((rem_sq_four_even_pq ha0).eqTrans (rem_zero _).eqSymm)
        ((rem_sq_four_even_pq hb0).eqTrans (rem_zero _).eqSymm)).eqTrans
        ((rem_of_eq (zero_add zero)).eqTrans (rem_zero _))
      exact .botE _ (h0_bad.impE (hmod.eqSymm.eqTrans hs))
    · exact (hmod.eqSymm.eqTrans ((Division.rem_add_congr_all
        ((rem_sq_four_even_pq ha0).eqTrans (rem_zero _).eqSymm)
        ((rem_sq_four_odd_pq hb1).eqTrans rem_four_one_pq.eqSymm)).eqTrans
        ((rem_of_eq (zero_add one)).eqTrans rem_four_one_pq))).eqTrans
        rem_four_one_pq.eqSymm
  · ipra_rcases rem_two_cases_pq b₀ as hb0 | hb1 with [hmod, h2_bad, ha1]
    · exact (hmod.eqSymm.eqTrans ((Division.rem_add_congr_all
        ((rem_sq_four_odd_pq ha1).eqTrans rem_four_one_pq.eqSymm)
        ((rem_sq_four_even_pq hb0).eqTrans (rem_zero _).eqSymm)).eqTrans
        ((rem_of_eq (add_zero one)).eqTrans rem_four_one_pq))).eqTrans
        rem_four_one_pq.eqSymm
    · have hs := (Division.rem_add_congr_all
        ((rem_sq_four_odd_pq ha1).eqTrans rem_four_one_pq.eqSymm)
        ((rem_sq_four_odd_pq hb1).eqTrans rem_four_one_pq.eqSymm)).eqTrans
        ((rem_of_eq (by ipra_ring : _ ⊢[PRAAx] one + one ≐ two)).eqTrans
          (Division.div_mod_of_lt pos_four_pq lt_two_four_pq).andE₂)
      exact .botE _ (h2_bad.impE (hmod.eqSymm.eqTrans hs))

private theorem pureQuadratic_conj_e0 :
    Γ ⊢[PRAAx] matEq (algStar pureConj two (stdCol two zero)) (stdCol two zero) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans (RationalStarAlgebraTraceForm.matMul_stdCol pureConj two two zero low) ?_
  exact column_eq
    (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans
      ((at00 _ _ _ _).eqTrans (stdCol_diag two zero zero low low (.eqRefl _)).eqSymm)))
    (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans
      ((at10 _ _ _ _).eqTrans (stdCol_off two zero one high low (Order.ne_symm ne)).eqSymm)))

private theorem pureQuadratic_conj_e1 :
    Γ ⊢[PRAAx] matEq (algStar pureConj two (stdCol two one))
      (matNeg (stdCol two one) two one) two one := by
  have ne : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  refine matEq_trans (RationalStarAlgebraTraceForm.matMul_stdCol pureConj two two one high) ?_
  exact column_eq
    (rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans (at01 _ _ _ _)))
      (rationalEq_trans (rationalEq_of_eq (by ipra_natcode : Γ ⊢[PRAAx] scalarZero ≐ negative scalarZero))
        (rationalEq_of_eq ((negative_congr
          (stdCol_off two one zero low high ne)).eqSymm.eqTrans
          (RationalBlockTriangular.matNeg_at _ two one zero zero low (le_refl one)).eqSymm))))
    (rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans (at11 _ _ _ _)))
      (rationalEq_of_eq ((negative_congr
        (stdCol_diag two one one high high (.eqRefl _))).eqSymm.eqTrans
        (RationalBlockTriangular.matNeg_at _ two one one zero high (le_refl one)).eqSymm)))

private theorem sq_eq_cancel_pq {a b : PTm n} (h : Γ ⊢[PRAAx] a * a ≐ b * b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have lt_sq_of_lt {x y : PTm n} {Δ : List (Fm PTm n)} (hlt : Δ ⊢[PRAAx] lt x y) :
      Δ ⊢[PRAAx] lt (x * x) (y * y) := by
    have hy : Δ ⊢[PRAAx] le one y := lt_of_le_of_lt (zero_le x) hlt
    have hs1 : Δ ⊢[PRAAx] le (x * x + one) (x * x + y) := add_le_add_left (x * x) hy
    have hs2 : Δ ⊢[PRAAx] le (x * x + y) (x * y + y) :=
      add_le_add_right y (mul_le_mul_left x (le_of_lt hlt))
    have hs3 : Δ ⊢[PRAAx] le (x * y + y) (y * y) :=
      le_congr (by ipra_ring : Δ ⊢[PRAAx] succ x * y ≐ x * y + y) (.eqRefl _)
        (mul_le_mul_right y hlt)
    exact le_congr (succ_eq_add_one (x * x)).eqSymm (.eqRefl _) (le_trans hs1 (le_trans hs2 hs3))
  ipra_rcases lt_or_le a b as hab | hba with [h]
  · exact .botE _ (lt_irrefl _ Fm.bot (lt_congr (.eqRefl _) h.eqSymm (lt_sq_of_lt hab)))
  · ipra_rcases lt_or_le b a as hlt | hab with [h, hba]
    · exact .botE _ (lt_irrefl _ Fm.bot (lt_congr (.eqRefl _) h (lt_sq_of_lt hlt)))
    · exact le_antisymm hab hba

private theorem norm_algStar_eq_pq {E e C d Y : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E e C d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (iC : Γ ⊢[PRAAx] integerRect C d d)
    (iY : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] norm E d (algStar C d Y) ≐ norm E d Y := by
  have iYs := integer_mul iC iY
  exact natCode_inj (rationalEq_trans
    (rationalEq_symm (absolute_weight (integer_regular base iYs)))
    (rationalEq_trans (RationalAbsoluteProduct.abs_congr
      (algNorm_star E e C d Y hS))
      (absolute_weight (integer_regular base iY))))

/-- Norm formula in `ℤ[√(-d)]`: `norm (pureBasis d) two Y = |a|² + d · |b|²`. -/
theorem pureQuadratic_norm_eq {d Y : PTm n} (iY : Γ ⊢[PRAAx] integerRect Y two one) :
    let z₀ := numeratorOf (cell Y zero zero)
    let z₁ := numeratorOf (cell Y one zero)
    Γ ⊢[PRAAx] norm (pureBasis d) two Y ≐ zabs z₀ * zabs z₀ + d * (zabs z₁ * zabs z₁) := by
  intro z₀ z₁
  let e₀ : PTm n := stdCol two zero
  let e₁ : PTm n := stdCol two one
  let A : PTm n := normalize z₀ one
  let B : PTm n := normalize z₁ one
  have hS : Γ ⊢[PRAAx] isStarAlg (pureBasis d) e₀ pureConj two := pureQuadratic_star d
  have halg : Γ ⊢[PRAAx] isRatAlg (pureBasis d) e₀ two := hS.andE₁.andE₁
  have hbase : Γ ⊢[PRAAx] integerBasis (pureBasis d) two := pure_integer_basis d
  have ie : Γ ⊢[PRAAx] integerRect e₀ two one := RationalNegacyclic.integer_standard low
  have iC : Γ ⊢[PRAAx] integerRect pureConj two two := pure_integer_conj
  have h01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt (le_refl one)
  have h10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm h01
  have hY_decomp : Γ ⊢[PRAAx] matEq Y (matAdd (scaleMat A e₀ two one) (scaleMat B e₁ two one) two one) two one := by
    have hmul_one_r (x : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply x scalarOne) x :=
      rationalEq_trans (rationalEq_of_eq (RationalDivision.multiply_one_right x))
        (RationalDivision.rationalEq_recode x)
    have hv0 : Γ ⊢[PRAAx] rationalEq (cell Y zero zero) A :=
      rationalEq_trans (signed_value (integer_at iY low (le_refl one)))
        (rationalEq_of_eq (normalize_one z₀).eqSymm)
    have hv1 : Γ ⊢[PRAAx] rationalEq (cell Y one zero) B :=
      rationalEq_trans (signed_value (integer_at iY high (le_refl one)))
        (rationalEq_of_eq (normalize_one z₁).eqSymm)
    refine column_eq ?_ ?_
    · exact rationalEq_trans hv0 (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ two one zero zero low (le_refl one)))
        (rationalEq_trans (rationalEq_add_congr
          (rationalEq_trans (rationalEq_of_eq ((scaleMat_at A e₀ two one zero zero low (le_refl one)).eqTrans
            (multiply_congr (.eqRefl _) (stdCol_diag two zero zero low low (.eqRefl _)))))
            (hmul_one_r A))
          (rationalEq_of_eq ((scaleMat_at B e₁ two one zero zero low (le_refl one)).eqTrans
            ((multiply_congr (.eqRefl _) (stdCol_off two one zero low high h01)).eqTrans
              (RationalDivision.multiply_zero_right _)))))
          (rationalEq_add_zero_right _))))
    · exact rationalEq_trans hv1 (rationalEq_symm (rationalEq_trans
        (rationalEq_of_eq (RationalBlockTriangular.matAdd_at _ _ two one one zero high (le_refl one)))
        (rationalEq_trans (rationalEq_add_congr
          (rationalEq_of_eq ((scaleMat_at A e₀ two one one zero high (le_refl one)).eqTrans
            ((multiply_congr (.eqRefl _) (stdCol_off two zero one high low h10)).eqTrans
              (RationalDivision.multiply_zero_right _))))
          (rationalEq_trans (rationalEq_of_eq ((scaleMat_at B e₁ two one one zero high (le_refl one)).eqTrans
            (multiply_congr (.eqRefl _) (stdCol_diag two one one high high (.eqRefl _)))))
            (hmul_one_r B)))
          (rationalEq_add_zero_left _))))
  have hYs_decomp : Γ ⊢[PRAAx] matEq (algStar pureConj two Y)
      (matSub (scaleMat A e₀ two one) (scaleMat B e₁ two one) two one) two one :=
    ipra_chain matEq_trans [
      matMul_congr_right pureConj two two one hY_decomp,
      matMul_add_right pureConj _ _ two two one,
      matAdd_congr_matEq
        (matEq_trans (scaleMat_mul_left A pureConj e₀ two two one)
          (scaleMat_congr_matEq (rationalEq_refl A) pureQuadratic_conj_e0))
        (matEq_trans (scaleMat_mul_left B pureConj e₁ two two one)
          (scaleMat_congr_matEq (rationalEq_refl B) pureQuadratic_conj_e1)),
      matAdd_congr_matEq (matEq_refl _ two one) (RationalMatrixDistributivity.scaleMat_neg B e₁ two one)]
  have he1_sq : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two e₁ e₁)
      (matNeg (scaleMat (natCode d) e₀ two one) two one) two one := by
    have hr : Γ ⊢[PRAAx] matEq (regRep (pureBasis d) two e₁) (entry (pureBasis d) one) two two :=
      regRep_stdCol (pureBasis d) two one high
    have hmul : Γ ⊢[PRAAx] matEq (matMul (pureCompanion d) e₁ two two one)
        (matNeg (scaleMat (natCode d) e₀ two one) two one) two one := by
      refine matEq_trans (RationalStarAlgebraTraceForm.matMul_stdCol (pureCompanion d) two two one high) ?_
      refine column_eq ?_ ?_
      · exact rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ low).eqTrans (at01 _ _ _ _)))
          (rationalEq_of_eq ((negative_congr
            ((scaleMat_at (natCode d) e₀ two one zero zero low (le_refl one)).eqTrans
              ((multiply_congr (.eqRefl _) (stdCol_diag two zero zero low low (.eqRefl _))).eqTrans
                (by ipra_natcode : Γ ⊢[PRAAx] multiply (natCode d) scalarOne ≐ natCode d)))).eqSymm.eqTrans
            (RationalBlockTriangular.matNeg_at _ two one zero zero low (le_refl one)).eqSymm))
      · exact rationalEq_trans (rationalEq_of_eq ((colOfMat_at _ _ _ _ high).eqTrans (at11 _ _ _ _)))
          (rationalEq_of_eq ((by ipra_natcode : Γ ⊢[PRAAx] scalarZero ≐ negative scalarZero).eqTrans
            ((negative_congr
              ((scaleMat_at (natCode d) e₀ two one one zero high (le_refl one)).eqTrans
                ((multiply_congr (.eqRefl _) (stdCol_off two zero one high low h10)).eqTrans
                  (RationalDivision.multiply_zero_right _)))).eqSymm.eqTrans
              (RationalBlockTriangular.matNeg_at _ two one one zero high (le_refl one)).eqSymm)))
    exact ipra_chain matEq_trans [
      matMul_congr_left e₁ two two one hr,
      matMul_congr_left e₁ two two one (matEq_of_eq (pure_basis_one d)),
      hmul]
  have hprod : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two Y (algStar pureConj two Y))
      (scaleMat (natCode (zabs z₀ * zabs z₀ + d * (zabs z₁ * zabs z₁))) e₀ two one) two one := by
    have hmul_e0 (X : PTm n) : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two e₀ X) X two one :=
      matEq_trans (matMul_congr_left X two two one halg.andE₂.andE₁) (matMul_id_left X two one)
    have hmul_e0_r : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two e₁ e₀) e₁ two one :=
      matEq_trans (algMul_comm hS.andE₁ e₁ e₀) (hmul_e0 e₁)
    have hexp : Γ ⊢[PRAAx] matEq
        (algMul (pureBasis d) two (matAdd (scaleMat A e₀ two one) (scaleMat B e₁ two one) two one)
          (matSub (scaleMat A e₀ two one) (scaleMat B e₁ two one) two one))
        (matAdd (scaleMat (multiply A A) e₀ two one)
          (scaleMat (multiply (natCode d) (multiply B B)) e₀ two one) two one) two one := by
      have haa : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (scaleMat A e₀ two one) (scaleMat A e₀ two one))
          (scaleMat (multiply A A) e₀ two one) two one :=
        ipra_chain matEq_trans [
          matMul_congr_left _ two two one (regRep_scale A (pureBasis d) two e₀),
          scaleMat_mul_right A (regRep _ _ e₀) _ two two one,
          scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left A (regRep _ _ e₀) e₀ two two one),
          RationalLocalInversion.scaleMat_scaleMat A A _ two one,
          scaleMat_congr_matEq (rationalEq_refl _) (hmul_e0 e₀)]
      have hbb : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (scaleMat B e₁ two one) (scaleMat B e₁ two one))
          (matNeg (scaleMat (multiply (natCode d) (multiply B B)) e₀ two one) two one) two one :=
        ipra_chain matEq_trans [
          matMul_congr_left _ two two one (regRep_scale B (pureBasis d) two e₁),
          scaleMat_mul_right B (regRep _ _ e₁) _ two two one,
          scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left B (regRep _ _ e₁) e₁ two two one),
          RationalLocalInversion.scaleMat_scaleMat B B _ two one,
          scaleMat_congr_matEq (rationalEq_refl _) he1_sq,
          RationalMatrixDistributivity.scaleMat_neg (multiply B B) _ two one,
          matNeg_congr_matEq (RationalLocalInversion.scaleMat_scaleMat (multiply B B) (natCode d) e₀ two one),
          matNeg_congr_matEq (scaleMat_congr_matEq
            (rationalEq_of_eq (RationalAlgebra.multiply_commutative (multiply B B) (natCode d)))
            (matEq_refl e₀ two one))]
      have hab : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (scaleMat A e₀ two one) (scaleMat B e₁ two one))
          (scaleMat (multiply A B) e₁ two one) two one :=
        ipra_chain matEq_trans [
          matMul_congr_left _ two two one (regRep_scale A (pureBasis d) two e₀),
          scaleMat_mul_right A (regRep _ _ e₀) _ two two one,
          scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left B (regRep _ _ e₀) e₁ two two one),
          RationalLocalInversion.scaleMat_scaleMat A B _ two one,
          scaleMat_congr_matEq (rationalEq_refl _) (hmul_e0 e₁)]
      have hba : Γ ⊢[PRAAx] matEq (algMul (pureBasis d) two (scaleMat B e₁ two one) (scaleMat A e₀ two one))
          (scaleMat (multiply A B) e₁ two one) two one :=
        ipra_chain matEq_trans [
          matMul_congr_left _ two two one (regRep_scale B (pureBasis d) two e₁),
          scaleMat_mul_right B (regRep _ _ e₁) _ two two one,
          scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left A (regRep _ _ e₁) e₀ two two one),
          RationalLocalInversion.scaleMat_scaleMat B A _ two one,
          scaleMat_congr_matEq (rationalEq_of_eq (RationalAlgebra.multiply_commutative B A)) hmul_e0_r]
      have hcancel_mid (X Y Z : PTm n) :
          Γ ⊢[PRAAx] matEq (matAdd (matSub X Y two one) (matSub Y (matNeg Z two one) two one) two one)
            (matAdd X Z two one) two one :=
        ipra_chain matEq_trans [
          matAdd_congr_matEq (matEq_refl _ two one)
            (matAdd_congr_matEq (matEq_refl Y two one) (matNeg_neg Z two one)),
          RationalBlockTriangular.matAdd_assoc X (matNeg Y two one) (matAdd Y Z two one) two one,
          matAdd_congr_matEq (matEq_refl X two one)
            (matEq_trans
              (matEq_symm (RationalBlockTriangular.matAdd_assoc (matNeg Y two one) Y Z two one))
              (matEq_trans
                (matAdd_congr_matEq
                  (matEq_trans (RationalBlockTriangular.matAdd_comm (matNeg Y two one) Y two one)
                    (RationalBlockTriangular.matAdd_neg_cancel Y two one))
                  (matEq_refl Z two one))
                (RationalBlockTriangular.matAdd_zero_left Z two one)))]
      exact ipra_chain matEq_trans [
        matMul_congr_left _ two two one (regRep_add (pureBasis d) two _ _),
        matMul_add_left _ _ _ two two one,
        matAdd_congr_matEq
          (matEq_trans (RationalMatrixTraceAndProjectors.matMul_sub_right _ _ _ two two one)
            (matSub_congr_matEq haa hab))
          (matEq_trans (RationalMatrixTraceAndProjectors.matMul_sub_right _ _ _ two two one)
            (matSub_congr_matEq hba hbb)),
        hcancel_mid _ _ _]
    have hs0 : Γ ⊢[PRAAx] multiply A A ≐ natCode (zabs z₀ * zabs z₀) :=
      RationalSignedInteger.signed_square z₀
    have hs1 : Γ ⊢[PRAAx] multiply (natCode d) (multiply B B) ≐
        natCode (d * (zabs z₁ * zabs z₁)) :=
      (multiply_congr (.eqRefl (natCode d)) (RationalSignedInteger.signed_square z₁)).eqTrans
        (RationalSignedInteger.natCode_multiply d (zabs z₁ * zabs z₁))
    exact ipra_chain matEq_trans [
      matMul_congr_left _ two two one (regRep_congr_matEq hY_decomp),
      matMul_congr_right _ two two one hYs_decomp,
      hexp,
      matAdd_congr_matEq
        (scaleMat_congr_matEq (rationalEq_of_eq hs0) (matEq_refl e₀ two one))
        (scaleMat_congr_matEq (rationalEq_of_eq hs1) (matEq_refl e₀ two one)),
      nat_scale_add (zabs z₀ * zabs z₀) (d * (zabs z₁ * zabs z₁)) e₀ two one]
  have iYs : Γ ⊢[PRAAx] integerRect (algStar pureConj two Y) two one := integer_mul iC iY
  have h1 : Γ ⊢[PRAAx] norm (pureBasis d) two Y * norm (pureBasis d) two Y ≐
      norm (pureBasis d) two (algMul (pureBasis d) two Y (algStar pureConj two Y)) :=
    (congrMul (.eqRefl _) (norm_algStar_eq_pq hS hbase iC iY).eqSymm).eqTrans
      (norm_product halg hbase iY iYs)
  have h2 : Γ ⊢[PRAAx] norm (pureBasis d) two (algMul (pureBasis d) two Y (algStar pureConj two Y)) ≐
      (zabs z₀ * zabs z₀ + d * (zabs z₁ * zabs z₁)) * (zabs z₀ * zabs z₀ + d * (zabs z₁ * zabs z₁)) :=
    ((norm_congr (pureBasis d) hprod).eqTrans (norm_dilation _ hbase ie)).eqTrans
      ((congrMul (pw_two_pq _) (norm_unit halg hbase ie)).eqTrans (Common.mul_one_right _))
  exact sq_eq_cancel_pq (h1.eqTrans h2)
where
  pw_two_pq (x : PTm n) : Γ ⊢[PRAAx] pw x two ≐ x * x :=
    (pw_succ x one).eqTrans (congrMul
      ((pw_succ x zero).eqTrans ((congrMul (pw_zero x) (.eqRefl x)).eqTrans (one_mul x)))
      (.eqRefl x))

private theorem pw_two_pq' (x : PTm n) : Γ ⊢[PRAAx] pw x two ≐ x * x :=
  (pw_succ x one).eqTrans (congrMul
    ((pw_succ x zero).eqTrans ((congrMul (pw_zero x) (.eqRefl x)).eqTrans (one_mul x)))
    (.eqRefl x))

private theorem inst2_modFourTag_pq (u v : PTm n) : inst2 modFourTag u v = rem u (two * two) := by
  simp [inst2, modFourTag]

private theorem pureQuadratic_enlarged_principal_prf {c d u X : PTm 1} {Γ : List (Fm PTm 1)}
    (disc : Γ ⊢[PRAAx] d ≐ two * two * c + one)
    (hcop : Γ ⊢[PRAAx] gcd (two * two) u ≐ one)
    (iX : Γ ⊢[PRAAx] integerRect X two one)
    (hnorm : Γ ⊢[PRAAx] u ≐ norm (pureQuadraticOrderProgram d).enlarged.E two X) :
    Γ ⊢[PRAAx] rem u (two * two) ≐ rem one (two * two) := by
  let q := pureQuadraticOrderProgram d
  have hd : Γ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) ((add_comm one _).eqTrans disc.eqSymm) (le_add_right one (two * two * c))
  have hord : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D := pureQuadratic_orderData hd
  have hb := OrderProgram.basis_data (p := q) hord
  let Y := matMul q.basis X q.d q.d one
  have iY : Γ ⊢[PRAAx] integerRect Y two one := integer_mul hb.andE₁ iX
  have hbn : Γ ⊢[PRAAx] norm q.E two Y ≐ pw q.denom two * u :=
    (OrderProgram.basis_norm (p := q) X hord iX).eqTrans (congrMul (.eqRefl _) hnorm.eqSymm)
  have hsum := pureQuadratic_norm_eq (d := d) iY
  have heq : Γ ⊢[PRAAx] zabs (numeratorOf (cell Y zero zero)) * zabs (numeratorOf (cell Y zero zero)) +
      d * (zabs (numeratorOf (cell Y one zero)) * zabs (numeratorOf (cell Y one zero))) ≐
      q.denom * q.denom * u :=
    hsum.eqSymm.eqTrans (hbn.eqTrans (congrMul (pw_two_pq' q.denom) (.eqRefl u)))
  exact sum_sq_d_mod_four_of_scaled disc (classDenominator_pos q.d q.D) hcop heq

/-- `modFourTag` (`u ↦ rem u 4`) is a `NormTag` on `(pureQuadraticOrderProgram d).enlarged`
whenever `d = 4c + 1`. -/
theorem pureQuadratic_enlarged_modFour_normTag (M : PRAModel) (x : M.V) {c d : PTm 1}
    (disc : (d ≐ two * two * c + one) ∈ theory M x) :
    NormTag M x (pureQuadraticOrderProgram d).enlarged.E two (two * two) modFourTag where
  principal := fun {u} hcop ⟨X, iX, hnorm⟩ => by
    rw [inst2_modFourTag_pq, inst2_modFourTag_pq]
    ipra_derive [disc, hcop, iX, hnorm]
    exact pureQuadratic_enlarged_principal_prf disc hcop iX hnorm
  mul_iff := fun {u v w} _ _ hw => by
    rw [inst2_modFourTag_pq, inst2_modFourTag_pq, inst2_modFourTag_pq, inst2_modFourTag_pq]
    constructor
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mp h
    · intro h; ipra_derive [hw, h]; exact (modFourTag_mul_iff hw).mpr h

end PureQuadraticModFour

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
