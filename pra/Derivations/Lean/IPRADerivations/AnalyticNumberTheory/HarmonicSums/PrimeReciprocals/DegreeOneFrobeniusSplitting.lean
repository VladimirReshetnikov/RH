import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConductorField
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticCertificate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorUnit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBinaryOrbit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCyclotomicSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorImaginary
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerPower
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DegreeOneKernelResidue
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderDivides
import IPRADerivations.Core.EuclidLemma
import IPRADerivations.DiophantineNumberTheory.ReciprocityClasses
import IPRADerivations.Foundations.ChineseRemainder

/-! # Unconditional Frobenius splitting on degree-1 prime kernels of cyclotomic and quadratic orders

Builds on `DegreeOneKernelResidue` to discharge the Frobenius hypotheses
`(rem m q ≐ rem one q)` and `(rb d m ≐ one)` purely inside iPRA:

1. **Section 1 (Prime-power order criterion & `overKernelEval` power/orbit laws)**:
   `dvd_prime_pow_pred_of_lt`, `rem_eq_one_of_prime_pow_order`,
   `rem_mul_coprime_congr_one`, `overKernelEval`,
   `overKernelEval_power`, `rem_count_zero_of_over_orbit_zero`.
2. **Section 2 (`PrimePowWitness`, `NegSquareWitness`, and tensor stability)**:
   Existential `: Prop` witnesses with Kronecker tensor stability (`tensorLeft`,
   `tensorRight`) and degree-1 kernel splitting theorems
   (`rem_eq_one_of_primePowWitness`, `rb_one_of_negSquare_pair`,
   `rb_flip_one_of_enlarged_square`).
3. **Section 3 (Binary, cyclotomic, and quadratic witnesses)**:
   `PrimePowWitness.{binary,cyclotomic}`, `NegSquareWitness.{binary,quadratic}`.
4. **Section 4 (Conductor Frobenius discharge)**:
   `LiftPrimePow`, `conductor_exists_frobSplitOrder`,
   `frob_quadratic_of_binary_and_disc`.

Zero `GRH/` and zero `Riemann/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matNeg zeroMat matAdd_congr_matEq matAdd_zero_left matAdd_comm
   matMul_zero_right matMul_zero_left matNeg_congr_matEq matAdd_neg_cancel zeroMat_at
   subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode
  (code latticeMem code_eq_of_difference subst_code subst_latticeCoords)
open LeanProofs.IPRA.Analysis.RationalCoupled (algMul_comm)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (power subst_power power_zero power_succ power_mul power_of_matEq power_matKron
   orbitSum subst_orbitSum orbit_zero orbit_succ)
open LeanProofs.IPRA.Analysis.RationalDivision
  (rationalEq_refl rationalEq_of_eq multiply_zero_left multiply_zero_right)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (weight)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect subst_integerRect integer_add integer_neg integer_zero integer_regular
   integer_power integer_mul)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKernelProduct (cancel_left)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron subst_matKron matKron_at matMul_matKron matKron_id matKron_congr_matEq
   matKron_add_left matKron_add_right matKron_scale_left matKron_scale_right)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq subst_matEq matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul subst_matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matNeg_neg matMul_neg_left)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq scaleMat_one)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matSub matSub_self matSub_congr_matEq matAdd_cancel_right matMul_sub_right scaleMat_sub)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr nat_scale_mul)
open LeanProofs.IPRA.Analysis.RationalMetricGraph
  (TraceOrder simpleTensor tensor_action simple_vector integer_tensor)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData RowGenerator)
open LeanProofs.IPRA.Analysis.RationalSelectedTests (algMul_assoc algMul_left_comm)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul algCoords subst_algCoords isRatAlg isRatAlg_leftUnit
   regRep regRep_scale regRep_congr_matEq regRep_neg regRep_stdCol stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Order
  (ord order_dvd_of_pow order_dvd_totient pw_one_base)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (pow_of_order_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity (sign_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (rb_of_sign_zero)
open LeanProofs.IPRA.DiophantineNumberTheory.ReciprocityClasses (reciprocity_one_left)
open LeanProofs.IPRA.Division
  (div_mod_of_lt rem_add_mul rem_add_congr_all rem_mul_congr_all rem_idempotent rem_rem_of_factor)
open LeanProofs.IPRA.Foundations.BoundedInverse (subst_boundedPreimage)
open LeanProofs.IPRA.Foundations.ChineseRemainder (crt_unique_all)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (term_induction)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Matrix helpers, prime-power order criterion, and `overKernelEval`
-- ============================================================================

section HelpersAndOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nat_scale_zero_fs (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode zero) A M N) (zeroMat M N) M N :=
  matAdd_cancel_right (ipra_chain matEq_trans [
    nat_scale_add zero zero A M N,
    nat_scale_congr A M N (zero_add zero),
    matEq_symm (matAdd_zero_left (scaleMat (natCode zero) A M N) M N)])

private theorem code_congr_matEq_fs {A d X Y : PTm n}
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] code A d X ≐ code A d Y :=
  code_eq_of_difference ia nz hd ix iy (integer_zero d one)
    (ipra_chain matEq_trans [
      matSub_congr_matEq h (matEq_refl Y d one),
      matSub_self Y d one,
      matEq_symm (matMul_zero_right d d one A)])

private theorem algMul_leftUnit_fs {F u d X : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg F u d) :
    Γ ⊢[PRAAx] matEq (algMul F d u X) X d one :=
  matEq_trans (matMul_congr_left X d d one (isRatAlg_leftUnit hAlg)) (matMul_id_left X d one)

private theorem algMul_natScalar_left_fs {F u d a X : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg F u d) :
    Γ ⊢[PRAAx] matEq (algMul F d (scaleMat (natCode a) u d one) X)
      (scaleMat (natCode a) X d one) d one :=
  ipra_chain matEq_trans [
    matMul_congr_left X d d one (regRep_scale (natCode a) F d u),
    scaleMat_mul_right (natCode a) (regRep F d u) X d d one,
    scaleMat_congr_matEq (rationalEq_refl _) (algMul_leftUnit_fs hAlg)]

private theorem algMul_scale_left_fs {F d s A B : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d (scaleMat s A d one) B)
      (scaleMat s (algMul F d A B) d one) d one :=
  matEq_trans (matMul_congr_left B d d one (regRep_scale s F d A))
    (scaleMat_mul_right s (regRep F d A) B d d one)

private theorem algMul_sub_right_fs {F d A B C : PTm n} :
    Γ ⊢[PRAAx] matEq (algMul F d A (matSub B C d one))
      (matSub (algMul F d A B) (algMul F d A C) d one) d one :=
  matMul_sub_right (regRep F d A) B C d d one

private theorem matEq_matNeg_of_add_zero {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matAdd A B M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] matEq A (matNeg B M N) M N :=
  matAdd_cancel_right (ipra_chain matEq_trans [
    h,
    matEq_symm (matAdd_neg_cancel B M N),
    matAdd_comm B (matNeg B M N) M N])

private theorem integer_orbitSum (r : PTm n) {L d : PTm n}
    (iL : Γ ⊢[PRAAx] integerRect L d d) :
    Γ ⊢[PRAAx] integerRect (orbitSum L d r) d d := by
  ipra_binduct r using [subst_integerRect, subst_orbitSum]
  · ipra_rw [orbit_zero] using [subst_integerRect]
    exact integer_zero _ _
  · ipra_step [ih] with [iL] using [subst_integerRect, subst_orbitSum]
    ipra_rw [orbit_succ] using [subst_integerRect]
    exact integer_add ih (integer_power _ iL)

private theorem power_id_fs (k m : PTm n) :
    Γ ⊢[PRAAx] matEq (power (identityMat m) m k) (identityMat m) m m := by
  ipra_binduct k using [subst_matEq, subst_power, subst_identityMat]
  · ipra_rw [power_zero] using [subst_matEq]
    exact matEq_refl _ _ _
  · ipra_step [ih] using [subst_matEq, subst_power, subst_identityMat]
    ipra_rw [power_succ] using [subst_matEq]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (matMul_id_left _ _ _)

private theorem orbitSum_of_matEq_fs (r : PTm n) {A B m : PTm n}
    (h : Γ ⊢[PRAAx] matEq A B m m) :
    Γ ⊢[PRAAx] matEq (orbitSum A m r) (orbitSum B m r) m m := by
  ipra_binduct r using [subst_matEq, subst_orbitSum]
  · ipra_rw* [orbit_zero] using [subst_matEq]
    exact matEq_refl _ _ _
  · ipra_step [ih] with [h] using [subst_matEq, subst_orbitSum]
    ipra_rw* [orbit_succ] using [subst_matEq]
    exact matAdd_congr_matEq ih (power_of_matEq _ h)

private theorem matKron_zero_left_fs (B m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron (zeroMat m₁ n₁) B m₁ n₁ m₂ n₂)
      (zeroMat (m₁ * m₂) (n₁ * n₂)) (m₁ * m₂) (n₁ * n₂) := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [GaussianPolynomialDeterminantTerms.subst_cell,
    RationalArgmin.subst_rationalEq, subst_matKron, subst_zeroMat]
  ipra_scope [i, j] sh _
  refine rationalEq_of_eq ((matKron_at _ _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  exact (RationalAlgebra.multiply_congr
      (zeroMat_at _ _ _ _ (RationalKroneckerProduct.kron_quo_lt hi)
        (RationalKroneckerProduct.kron_quo_lt hj)) (.eqRefl _)).eqTrans
    ((multiply_zero_left _).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)

private theorem matKron_zero_right_fs (A m₁ n₁ m₂ n₂ : PTm n) :
    Γ ⊢[PRAAx] matEq (matKron A (zeroMat m₂ n₂) m₁ n₁ m₂ n₂)
      (zeroMat (m₁ * m₂) (n₁ * n₂)) (m₁ * m₂) (n₁ * n₂) := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [GaussianPolynomialDeterminantTerms.subst_cell,
    RationalArgmin.subst_rationalEq, subst_matKron, subst_zeroMat]
  ipra_scope [i, j] sh _
  refine rationalEq_of_eq ((matKron_at _ _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  exact (RationalAlgebra.multiply_congr (.eqRefl _)
      (zeroMat_at _ _ _ _
        (div_mod_at (RationalKroneckerProduct.lt_factor_right hi)).andE₂
        (div_mod_at (RationalKroneckerProduct.lt_factor_right hj)).andE₂)).eqTrans
    ((multiply_zero_right _).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)

private theorem orbitSum_matKron_left (U m k r : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum (matKron U (identityMat k) m m k k) (m * k) r)
      (matKron (orbitSum U m r) (identityMat k) m m k k) (m * k) (m * k) := by
  ipra_binduct r using [subst_matEq, subst_orbitSum, subst_matKron, subst_identityMat]
  · ipra_rw* [orbit_zero] using [subst_matEq, subst_matKron]
    exact matEq_symm (matKron_zero_left_fs _ _ _ _ _)
  · ipra_step [ih] using [subst_matEq, subst_orbitSum, subst_matKron, subst_identityMat]
    ipra_rw* [orbit_succ] using [subst_matEq, subst_matKron]
    ipra_scope i sh Δ
    have hpow : Δ ⊢[PRAAx] matEq
        (power (matKron (sh U) (identityMat (sh k)) (sh m) (sh m) (sh k) (sh k)) (sh m * sh k) i)
        (matKron (power (sh U) (sh m) i) (identityMat (sh k)) (sh m) (sh m) (sh k) (sh k))
        (sh m * sh k) (sh m * sh k) :=
      matEq_trans (power_matKron (sh U) (identityMat (sh k)) (sh m) (sh k) i)
        (matKron_congr_matEq (matEq_refl _ _ _) (power_id_fs i (sh k)))
    exact matEq_trans (matAdd_congr_matEq ih hpow) (matEq_symm (matKron_add_left _ _ _ _ _ _ _))

private theorem orbitSum_matKron_right (V m k r : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum (matKron (identityMat m) V m m k k) (m * k) r)
      (matKron (identityMat m) (orbitSum V k r) m m k k) (m * k) (m * k) := by
  ipra_binduct r using [subst_matEq, subst_orbitSum, subst_matKron, subst_identityMat]
  · ipra_rw* [orbit_zero] using [subst_matEq, subst_matKron]
    exact matEq_symm (matKron_zero_right_fs _ _ _ _ _)
  · ipra_step [ih] using [subst_matEq, subst_orbitSum, subst_matKron, subst_identityMat]
    ipra_rw* [orbit_succ] using [subst_matEq, subst_matKron]
    ipra_scope i sh Δ
    have hpow : Δ ⊢[PRAAx] matEq
        (power (matKron (identityMat (sh m)) (sh V) (sh m) (sh m) (sh k) (sh k)) (sh m * sh k) i)
        (matKron (identityMat (sh m)) (power (sh V) (sh k) i) (sh m) (sh m) (sh k) (sh k))
        (sh m * sh k) (sh m * sh k) :=
      matEq_trans (power_matKron (identityMat (sh m)) (sh V) (sh m) (sh k) i)
        (matKron_congr_matEq (power_id_fs i (sh m)) (matEq_refl _ _ _))
    exact matEq_trans (matAdd_congr_matEq ih hpow) (matEq_symm (matKron_add_right _ _ _ _ _ _ _))

private theorem prime_eq_of_dvd_pow {r p : PTm n} (k : PTm n)
    (hr : Γ ⊢[PRAAx] prime r) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] dvd r (pw p k)) :
    Γ ⊢[PRAAx] r ≐ p := by
  have himp : Γ ⊢[PRAAx] dvd r (pw p k) ⟶ r ≐ p := by
    ipra_binduct k using [AnalyticNumberTheory.Fermat.subst_prime, dvd, rem, pw, subst_ap2]
    · refine .impI ?_
      have hbad : (dvd r (pw p zero) :: Γ) ⊢[PRAAx] dvd r (pw p zero) := Prf.hyp0
      have h1 : (dvd r (pw p zero) :: Γ) ⊢[PRAAx] dvd r one :=
        (congrAp2 remF (pw_zero p).eqSymm (.eqRefl r)).eqTrans hbad
      have hle : (dvd r (pw p zero) :: Γ) ⊢[PRAAx] le r one :=
        dvd_le_of_pos h1 (Common.pos_of_one_le (le_refl one))
      exact .botE _ (lt_irrefl two _ (lt_of_le_of_lt (le_trans hr.wk.andE₁ hle) (le_refl two)))
    · ipra_step [ih] with [hr, hp] using [AnalyticNumberTheory.Fermat.subst_prime, dvd, rem, pw, subst_ap2]
      ipra_scope i sh Δ
      refine .impI ?_
      have hmul : (dvd (sh r) (pw (sh p) (succ i)) :: Δ) ⊢[PRAAx] dvd (sh r) (pw (sh p) (succ i)) :=
        Prf.hyp0
      have hstep : (dvd (sh r) (pw (sh p) (succ i)) :: Δ) ⊢[PRAAx] dvd (sh r) (pw (sh p) i * sh p) :=
        (congrAp2 remF (pw_succ (sh p) i).eqSymm (.eqRefl (sh r))).eqTrans hmul
      refine .orE (euclid_lemma_at hr.wk hstep) ?_ ?_
      · exact ih.wk.wk.impE Prf.hyp0
      · exact prime_eq_of_dvd hp.wk.wk hr.wk.wk.andE₁ Prf.hyp0
  exact himp.impE h

/-- Every proper divisor of `p^(e+1)` (for prime `p`) divides `p^e`. -/
theorem dvd_prime_pow_pred_of_lt (e : PTm n) {p d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd d (pw p (succ e)))
    (hlt : Γ ⊢[PRAAx] lt d (pw p (succ e))) :
    Γ ⊢[PRAAx] dvd d (pw p e) := by
  have hpk_eq : Γ ⊢[PRAAx] pw p (succ e) ≐ p * pw p e := (pw_succ p e).eqTrans (mul_comm _ _)
  have hd_eq : Γ ⊢[PRAAx] pw p (succ e) ≐ d * quo (pw p (succ e)) d := factor_of_dvd hd
  let q := quo (pw p (succ e)) d
  refine .orE (zero_or_succ q) ?_ ?_
  · let Δ0 := (q ≐ zero) :: Γ
    have h0 : Δ0 ⊢[PRAAx] pw p (succ e) ≐ zero :=
      hd_eq.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (mul_zero d))
    have h1 : Δ0 ⊢[PRAAx] le one (pw p (succ e)) :=
      pw_one_le (le_trans Common.one_le_two hp.wk.andE₁) (succ e)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) h0 h1) (zero_le _)))
  · refine .orE (zero_or_succ (pred q)) ?_ ?_
    · let Δ1 := (pred q ≐ zero) :: (q ≐ succ (pred q)) :: Γ
      have hq1 : Δ1 ⊢[PRAAx] q ≐ one := Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      have heq_d : Δ1 ⊢[PRAAx] d ≐ pw p (succ e) :=
        (hd_eq.wk.wk.eqTrans ((congrMul (.eqRefl d) hq1).eqTrans (Common.mul_one_right d))).eqSymm
      exact .botE _ (lt_irrefl _ _ (lt_congr (.eqRefl _) heq_d.eqSymm hlt.wk.wk))
    · let Δ2 := (pred q ≐ succ (pred (pred q))) :: (q ≐ succ (pred q)) :: Γ
      have hq2 : Δ2 ⊢[PRAAx] le two q :=
        le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
          ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have hlp := AnalyticNumberTheory.Smooth.lpf_two (K := q) hq2
      let r := AnalyticNumberTheory.Primes.lpf q
      have hq_dvd_pk : Δ2 ⊢[PRAAx] dvd q (pw p (succ e)) :=
        (congrAp2 remF hd_eq.wk.wk (.eqRefl q)).eqTrans (dvd_of_multiple (mul_comm d q))
      have hrpk : Δ2 ⊢[PRAAx] dvd r (pw p (succ e)) := dvd_trans_all hlp.andE₂ hq_dvd_pk
      have hr_eq_p := prime_eq_of_dvd_pow (succ e) hlp.andE₁ hp.wk.wk hrpk
      have hpq : Δ2 ⊢[PRAAx] dvd p q :=
        (congrAp2 remF (.eqRefl q) hr_eq_p).eqSymm.eqTrans hlp.andE₂
      have hq_fac := factor_of_dvd hpq
      have hmul_eq : Δ2 ⊢[PRAAx] p * pw p e ≐ p * (d * quo q p) :=
        hpk_eq.wk.wk.eqSymm.eqTrans (hd_eq.wk.wk.eqTrans
          ((congrMul (.eqRefl d) hq_fac).eqTrans (by ipra_ring)))
      have hcancel := Common.mul_cancel_eq (Common.pos_of_one_le (le_trans Common.one_le_two hp.wk.wk.andE₁)) hmul_eq
      exact dvd_of_multiple hcancel

/-- Multiplicative order criterion for prime powers: if `ω^(p^(e+1)) ≡ 1 (mod m)` and
`ω^(p^e) ≢ 1 (mod m)` with `p, m` prime, then `m ≡ 1 (mod p^(e+1))`. -/
theorem rem_eq_one_of_prime_pow_order {m p e ω : PTm n}
    (hm : Γ ⊢[PRAAx] prime m)
    (hp : Γ ⊢[PRAAx] prime p)
    (hpow1 : Γ ⊢[PRAAx] rem (pw ω (pw p (succ e))) m ≐ one)
    (hpow0 : Γ ⊢[PRAAx] neg (rem (pw ω (pw p e)) m ≐ one)) :
    Γ ⊢[PRAAx] rem m (pw p (succ e)) ≐ one := by
  have hm2 : Γ ⊢[PRAAx] le two m := hm.andE₁
  have hm1 : Γ ⊢[PRAAx] le one m := le_trans Common.one_le_two hm2
  have hm_pos : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le hm1
  have h1m : Γ ⊢[PRAAx] rem one m ≐ one := (div_mod_of_lt hm_pos hm2).andE₂
  have hpe1_pos : Γ ⊢[PRAAx] le one (pw p (succ e)) :=
    pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)
  have hpe1_2 : Γ ⊢[PRAAx] le two (pw p (succ e)) :=
    le_trans hp.andE₁ (le_congr (one_mul p) (pw_succ p e).eqSymm
      (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e)))
  have hcop : Γ ⊢[PRAAx] gcd ω m ≐ one := by
    have hg := Gcd.gcd_dvd_all (Γ := Γ) ω m
    let g := gcd ω m
    refine .orE (zero_or_succ g) ?_ ?_
    · have hm0 := (Division.rem_by_zero m).eqSymm.eqTrans
        ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₂)
      exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hm0 hm1.wk) (zero_le _)))
    · refine .orE (zero_or_succ (pred g)) ?_ ?_
      · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      · let Δ2 := (pred g ≐ succ (pred (pred g))) :: (g ≐ succ (pred g)) :: Γ
        have h2g : Δ2 ⊢[PRAAx] le two g :=
          le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
            ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
        have hgm := prime_eq_of_dvd hm.wk.wk h2g hg.wk.wk.andE₂
        have hm_dvd_w := (congrAp2 remF (.eqRefl ω) hgm.eqSymm).eqTrans hg.wk.wk.andE₁
        have hk : Δ2 ⊢[PRAAx] pw p (succ e) ≐ succ (pred (pw p (succ e))) :=
          Common.pos_of_one_le hpe1_pos.wk.wk
        have h0_pow :=
          (congrAp2 remF ((congrPw (.eqRefl ω) hk).eqTrans (pw_succ ω _)) (.eqRefl m)).eqTrans
            ((rem_mul_congr_all (.eqRefl _) (hm_dvd_w.eqTrans (rem_zero m).eqSymm)).eqTrans
              ((congrAp2 remF (mul_zero _) (.eqRefl m)).eqTrans (rem_zero m)))
        exact .botE _ (succ_ne_zero (hpow1.wk.wk.eqSymm.eqTrans h0_pow))
  have hd_pe1 := order_dvd_of_pow hcop hm_pos (hpow1.eqTrans h1m.eqSymm)
  have hd_phi := order_dvd_totient hcop hm_pos
  have hphi_eq : Γ ⊢[PRAAx] phi m ≐ pred m :=
    (AnalyticNumberTheory.Radical.phi_prime hm).eqTrans
      ((congrMonus hm_pos (.eqRefl one)).eqTrans ((succ_monus_succ (pred m) zero).eqTrans (monus_zero _)))
  have hd_pred := (congrAp2 remF hphi_eq.eqSymm (.eqRefl _)).eqTrans hd_phi
  have hle_ord := dvd_le_of_pos hd_pe1 (Common.pos_of_one_le hpe1_pos)
  have hord_eq : Γ ⊢[PRAAx] ord ω m ≐ pw p (succ e) := by
    refine .orE (lt_or_le (pw p (succ e)) (ord ω m)) ?_ ?_
    · exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hle_ord.wk Prf.hyp0))
    · let Δ1 := (le (ord ω m) (pw p (succ e)) :: Γ)
      have hle1 : Δ1 ⊢[PRAAx] le (ord ω m) (pw p (succ e)) := Prf.hyp0
      refine .orE (lt_or_le (ord ω m) (pw p (succ e))) ?_ ?_
      · let Δ2 := (lt (ord ω m) (pw p (succ e)) :: Δ1)
        have hd_pe : Δ2 ⊢[PRAAx] dvd (ord ω m) (pw p e) :=
          dvd_prime_pow_pred_of_lt e hp.wk.wk hd_pe1.wk.wk Prf.hyp0
        have hbad : Δ2 ⊢[PRAAx] rem (pw ω (pw p e)) m ≐ one :=
          (pow_of_order_dvd hcop.wk.wk hm_pos.wk.wk hd_pe).eqTrans h1m.wk.wk
        exact .botE _ (hpow0.wk.wk.impE hbad)
      · exact le_antisymm hle1.wk Prf.hyp0
  have hdvd_m := (congrAp2 remF (.eqRefl (pred m)) hord_eq.eqSymm).eqTrans hd_pred
  have hsplit : Γ ⊢[PRAAx] m ≐ one + pw p (succ e) * quo (pred m) (pw p (succ e)) :=
    hm_pos.eqTrans ((succ_eq_add_one (pred m)).eqTrans
      ((add_comm (pred m) one).eqTrans (congrAdd (.eqRefl one) (factor_of_dvd hdvd_m))))
  exact (congrAp2 remF hsplit (.eqRefl _)).eqTrans
    ((rem_add_mul one (pw p (succ e)) _).eqTrans
      (div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hpe1_2)) hpe1_2).andE₂)

/-- Combine `rem m a ≐ rem one a` and `rem m b ≐ rem one b` for coprime `a, b`. -/
theorem rem_mul_coprime_congr_one {m a b : PTm n}
    (hcop : Γ ⊢[PRAAx] gcd a b ≐ one)
    (hma : Γ ⊢[PRAAx] rem m a ≐ rem one a)
    (hmb : Γ ⊢[PRAAx] rem m b ≐ rem one b) :
    Γ ⊢[PRAAx] rem m (a * b) ≐ rem one (a * b) := by
  have hcrt := crt_unique_all hma hmb
  have hq1 : Γ ⊢[PRAAx] quo b one ≐ b :=
    (one_mul (quo b one)).eqSymm.eqTrans
      (((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (AnalyticNumberTheory.Euler.rem_one b).eqSymm)).eqTrans
        (div_mod_eq b one).eqSymm)
  have hmod : Γ ⊢[PRAAx] a * quo b (gcd a b) ≐ a * b :=
    congrMul (.eqRefl a) ((congrAp2 quoF (.eqRefl b) hcop).eqTrans hq1)
  exact (congrAp2 remF (.eqRefl m) hmod.eqSymm).eqTrans
    (hcrt.eqTrans (congrAp2 remF (.eqRefl one) hmod))

-- ============================================================================
-- Composite `overKernelEval` and model-point power / orbit laws
-- ============================================================================

/-- Composite residue evaluation `p → p.enlarged → 𝔽_m`. -/
def overKernelEval (p : OrderProgram) (T m X : PTm 1) : PTm 1 :=
  kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p X)

private theorem kernelEval_congr {D : PRAModel} {x : D.V} {F u d D_F T m X Y : PTm 1}
    (ord : orderData F u d D_F ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory D x)
    (ix : integerRect X d one ∈ theory D x) (iy : integerRect Y d one ∈ theory D x)
    (heq : matEq X Y d one ∈ theory D x) :
    (kernelEval F u d T m X ≐ kernelEval F u d T m Y) ∈ theory D x := by
  have spY := kernelEval_spec ord hm k hdeg iy
  have hcode : (code (idealKernel F (identityMat d) d T m) d X ≐
      code (idealKernel F (identityMat d) d T m) d
        (scaleMat (natCode (kernelEval F u d T m Y)) u d one)) ∈ theory D x := by
    ipra_derive [ord, hm, it := k.integral, ix, iy, heq, hcY := spY.2]
    have hK := kernel_full ord (order_ideal ord) it (le_of_lt hm.andE₁)
    exact (code_congr_matEq_fs hK.andE₁ hK.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix iy heq).eqTrans hcY
  have hrem := kernelEval_eq_rem_of_code ord hm k hdeg ix hcode
  ipra_derive [hm, hrem, hlt := spY.1]
  exact hrem.eqTrans (div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hlt).andE₂

private theorem embedOver_congr {D : PRAModel} {x : D.V} (p : OrderProgram) {X Y : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (ix : integerRect X p.d one ∈ theory D x) (iy : integerRect Y p.d one ∈ theory D x)
    (heq : matEq X Y p.d one ∈ theory D x) :
    matEq (embedOver p X) (embedOver p Y) p.d one ∈ theory D x := by
  ipra_derive [ord, ix, iy, heq]
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hch, _⟩
  have bf := stage_full ord a hch (le_refl p.d)
  exact cancel_left bf.andE₂ (ipra_chain matEq_trans [
    (embedOver_spec ord ix).andE₂,
    scaleMat_congr_matEq (rationalEq_refl _) heq,
    matEq_symm (embedOver_spec ord iy).andE₂])

private theorem embedOver_zero {D : PRAModel} {x : D.V} (p : OrderProgram)
    (ord : orderData p.E p.e p.d p.D ∈ theory D x) :
    matEq (embedOver p (zeroMat p.d one)) (zeroMat p.d one) p.d one ∈ theory D x := by
  ipra_derive [ord]
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a, hch, _⟩
  let Δ := [orderData p.E p.e p.d p.D]
  have bf := stage_full ord a hch (le_refl p.d)
  have hsz : Δ ⊢[PRAAx] matEq
      (scaleMat (natCode p.denom) (zeroMat p.d one) p.d one) (zeroMat p.d one) p.d one :=
    matAdd_cancel_right (ipra_chain matEq_trans [
      matEq_symm (RationalMatrixDistributivity.scaleMat_add (natCode p.denom)
        (zeroMat p.d one) (zeroMat p.d one) p.d one),
      scaleMat_congr_matEq (rationalEq_refl _) (matAdd_zero_left _ _ _),
      matEq_symm (matAdd_zero_left _ _ _)])
  exact cancel_left bf.andE₂ (ipra_chain matEq_trans [
    (embedOver_spec ord (integer_zero p.d one)).andE₂, hsz,
    matEq_symm (matMul_zero_right p.d p.d one p.basis)])

private theorem integer_orbitSum_mem {D : PRAModel} {x : D.V} {L d : PTm 1}
    (iL : integerRect L d d ∈ theory D x) (r : PTm 1) :
    integerRect (orbitSum L d r) d d ∈ theory D x := by
  ipra_derive [iL]
  exact integer_orbitSum r iL

private def overEvalTerm (p : OrderProgram) (T m : PTm 1) (col : PTm 2) : PTm 2 :=
  let K := idealKernel (Syn.shift p.enlarged.E) (identityMat (Syn.shift p.d))
    (Syn.shift p.d) (Syn.shift T) (Syn.shift m)
  let emb := RationalCosetCode.latticeCoords (Syn.shift p.basis) (Syn.shift p.d)
    (scaleMat (natCode (Syn.shift p.denom)) col (Syn.shift p.d) one)
  Foundations.BoundedInverse.boundedPreimage scalarCodeMap (Syn.shift m)
    (pairT K (pairT (Syn.shift p.d) (Syn.shift p.enlarged.e))) (code K (Syn.shift p.d) emb)

private theorem subst_overEvalTerm (p : OrderProgram) (T m : PTm 1) (col : PTm 2) (t : PTm 1) :
    Syn.subst (Syn.inst t) (overEvalTerm p T m col) =
      overKernelEval p T m (Syn.subst (Syn.inst t) col) := by
  simp only [overEvalTerm, overKernelEval, kernelEval, embedOver,
    subst_boundedPreimage, subst_code, subst_latticeCoords, subst_scaleMat, subst_natCode,
    subst_idealKernel, subst_identityMat, subst_pairT, InductTactics.subst_one,
    Syn.subst_inst_shift]

private theorem overKernelEval_power {D : PRAModel} {x : D.V}
    (p : OrderProgram) {T m X : PTm 1} (k : PTm 1)
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (pk : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x)
    (ix : integerRect X p.d one ∈ theory D x) :
    (overKernelEval p T m (algCoords (power (regRep p.E p.d X) p.d k) p.e p.d) ≐
      rem (pw (overKernelEval p T m X) k) m) ∈ theory D x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory D x := by
    ipra_derive [ord]; exact OrderProgram.enlarged_data (p := p) ord
  let L := regRep p.E p.d X
  let ω := overKernelEval p T m X
  let col : PTm 2 := algCoords (power (Syn.shift L) (Syn.shift p.d) (var 0)) (Syn.shift p.e) (Syn.shift p.d)
  let ψ : Fm PTm 2 := (overEvalTerm p T m col ≐ rem (pw (Syn.shift ω) (var 0)) (Syn.shift m))
  have hsub (t : PTm 1) : ψ.subst (Syn.inst t) =
      (overKernelEval p T m (algCoords (power L p.d t) p.e p.d) ≐ rem (pw ω t) m) := by
    rw [Fm.subst_eq, subst_overEvalTerm]
    simp only [col, subst_algCoords, subst_power, rem, pw, subst_ap2,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  have hbase : ψ.subst (Syn.inst zero) ∈ theory D x := by
    rw [hsub zero]
    have hu_eq : matEq (algCoords (power L p.d zero) p.e p.d) p.e p.d one ∈ theory D x := by
      ipra_derive []
      exact matEq_trans (matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_zero L p.d)))
        (matMul_id_left p.e p.d one)
    have i0 : integerRect (algCoords (power L p.d zero) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, ix]
      exact integer_mul (integer_power zero (integer_regular ord.andE₂.andE₁ ix)) ord.andE₂.andE₂.andE₁
    have ie : integerRect p.e p.d one ∈ theory D x := by
      ipra_derive [ord]; exact ord.andE₂.andE₂.andE₁
    have h0 := embedOver_congr p ord i0 ie hu_eq
    have ei0 : integerRect (embedOver p (algCoords (power L p.d zero) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, i0]; exact (embedOver_spec ord i0).andE₁
    have eie : integerRect p.enlarged.e p.d one ∈ theory D x := by
      ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
    have hc := kernelEval_congr ordE hm pk hdeg ei0 eie h0
    have h1 := kernelEval_unit ordE hm pk hdeg
    ipra_derive [hm, hc, h1]
    exact hc.eqTrans (h1.eqTrans
      ((div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hm.andE₁).andE₂.eqSymm.eqTrans
        (congrAp2 remF (pw_zero ω).eqSymm (.eqRefl m))))
  have hstep : ∀ t : PTm 1, ψ.subst (Syn.inst t) ∈ theory D x → ψ.subst (Syn.inst (succ t)) ∈ theory D x := by
    intro t ht
    rw [hsub t] at ht
    rw [hsub (succ t)]
    have it : integerRect (algCoords (power L p.d t) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, ix]
      exact integer_mul (integer_power t (integer_regular ord.andE₂.andE₁ ix)) ord.andE₂.andE₂.andE₁
    have ist : integerRect (algCoords (power L p.d (succ t)) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, ix]
      exact integer_mul (integer_power (succ t) (integer_regular ord.andE₂.andE₁ ix)) ord.andE₂.andE₂.andE₁
    have ipr : integerRect (algMul p.E p.d X (algCoords (power L p.d t) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, ix, it]; exact integer_product ord.andE₂.andE₁ ix it
    have hstep_eq : matEq (algCoords (power L p.d (succ t)) p.e p.d)
        (algMul p.E p.d X (algCoords (power L p.d t) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive []
      exact ipra_chain matEq_trans [
        matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_succ L p.d t)),
        matMul_assoc L (power L p.d t) p.e p.d p.d p.d one]
    have hemb : matEq (embedOver p (algCoords (power L p.d (succ t)) p.e p.d))
        (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power L p.d t) p.e p.d)))
        p.d one ∈ theory D x := by
      have h1 := embedOver_congr p ord ist ipr hstep_eq
      have h2 : matEq (embedOver p (algMul p.E p.d X (algCoords (power L p.d t) p.e p.d)))
          (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power L p.d t) p.e p.d)))
          p.d one ∈ theory D x := by
        ipra_derive [ord, ix, it]; exact embedOver_mul ord ix it
      ipra_derive [h1, h2]; exact matEq_trans h1 h2
    have eist : integerRect (embedOver p (algCoords (power L p.d (succ t)) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, ist]; exact (embedOver_spec ord ist).andE₁
    have eiX : integerRect (embedOver p X) p.d one ∈ theory D x := by
      ipra_derive [ord, ix]; exact (embedOver_spec ord ix).andE₁
    have eit : integerRect (embedOver p (algCoords (power L p.d t) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, it]; exact (embedOver_spec ord it).andE₁
    have eipr : integerRect (algMul p.enlarged.E p.d (embedOver p X)
        (embedOver p (algCoords (power L p.d t) p.e p.d))) p.d one ∈ theory D x := by
      ipra_derive [ordE, eiX, eit]; exact integer_product ordE.andE₂.andE₁ eiX eit
    have hc := kernelEval_congr ordE hm pk hdeg eist eipr hemb
    have hm_ev := kernelEval_mul ordE hm pk hdeg eiX eit
    ipra_derive [hm, hc, hm_ev, ht]
    have hm_pos := Common.pos_of_one_le (le_of_lt hm.andE₁)
    have hrem_t := (congrAp2 remF ht (.eqRefl m)).eqTrans (rem_idempotent hm_pos)
    exact hc.eqTrans (hm_ev.eqTrans
      ((rem_mul_congr_all (.eqRefl (rem ω m)) hrem_t).eqTrans
        (congrAp2 remF ((mul_comm ω (pw ω t)).eqTrans (pw_succ ω t).eqSymm) (.eqRefl m))))
  have hres := term_induction D x ψ trivial hbase hstep k
  rwa [hsub k] at hres

private theorem rem_count_zero_of_over_orbit_zero {D : PRAModel} {x : D.V}
    (p : OrderProgram) {T m X s : PTm 1} (r : PTm 1)
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (pk : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x)
    (ix : integerRect X p.d one ∈ theory D x)
    (hωs : (rem (pw (overKernelEval p T m X) s) m ≐ one) ∈ theory D x)
    (horb : matEq (orbitSum (power (regRep p.E p.d X) p.d s) p.d r) (zeroMat p.d p.d) p.d p.d ∈ theory D x) :
    (rem r m ≐ zero) ∈ theory D x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory D x := by
    ipra_derive [ord]; exact OrderProgram.enlarged_data (p := p) ord
  let L := regRep p.E p.d X
  let Ls := power L p.d s
  let ω := overKernelEval p T m X
  have iLs : integerRect Ls p.d p.d ∈ theory D x := by
    ipra_derive [ord, ix]; exact integer_power s (integer_regular ord.andE₂.andE₁ ix)
  let col : PTm 2 := algCoords (orbitSum (Syn.shift Ls) (Syn.shift p.d) (var 0)) (Syn.shift p.e) (Syn.shift p.d)
  let ψ : Fm PTm 2 := (overEvalTerm p T m col ≐ rem (var 0) (Syn.shift m))
  have hsub (t : PTm 1) : ψ.subst (Syn.inst t) =
      (overKernelEval p T m (algCoords (orbitSum Ls p.d t) p.e p.d) ≐ rem t m) := by
    rw [Fm.subst_eq, subst_overEvalTerm]
    simp only [col, subst_algCoords, subst_orbitSum, rem, subst_ap2,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  have hbase : ψ.subst (Syn.inst zero) ∈ theory D x := by
    rw [hsub zero]
    have i0 : integerRect (algCoords (orbitSum Ls p.d zero) p.e p.d) p.d one ∈ theory D x := by
      have io := integer_orbitSum_mem iLs zero
      ipra_derive [ord, io]; exact integer_mul io ord.andE₂.andE₂.andE₁
    have hz_eq : matEq (algCoords (orbitSum Ls p.d zero) p.e p.d) (zeroMat p.d one) p.d one ∈ theory D x := by
      ipra_derive []
      exact matEq_trans (matMul_congr_left p.e p.d p.d one (matEq_of_eq (orbit_zero Ls p.d)))
        (matMul_zero_left p.d p.d one p.e)
    have h0 := embedOver_congr p ord i0 (of_derivation .nil (integer_zero p.d one)) hz_eq
    have he0 := embedOver_zero p ord
    have ei0 : integerRect (embedOver p (algCoords (orbitSum Ls p.d zero) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, i0]; exact (embedOver_spec ord i0).andE₁
    have hc := kernelEval_congr ordE hm pk hdeg ei0 (of_derivation .nil (integer_zero p.d one))
      (by ipra_derive [h0, he0]; exact matEq_trans h0 he0)
    have hz := kernelEval_zero ordE hm pk hdeg
    ipra_derive [hc, hz]
    exact hc.eqTrans (hz.eqTrans (rem_zero m).eqSymm)
  have hstep : ∀ t : PTm 1, ψ.subst (Syn.inst t) ∈ theory D x → ψ.subst (Syn.inst (succ t)) ∈ theory D x := by
    intro t ht
    rw [hsub t] at ht
    rw [hsub (succ t)]
    have io_t := integer_orbitSum_mem iLs t
    have io_st := integer_orbitSum_mem iLs (succ t)
    have it_o : integerRect (algCoords (orbitSum Ls p.d t) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, io_t]; exact integer_mul io_t ord.andE₂.andE₂.andE₁
    have ist_o : integerRect (algCoords (orbitSum Ls p.d (succ t)) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, io_st]; exact integer_mul io_st ord.andE₂.andE₂.andE₁
    have ip_t : integerRect (algCoords (power Ls p.d t) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, iLs]; exact integer_mul (integer_power t iLs) ord.andE₂.andE₂.andE₁
    have ip_st : integerRect (algCoords (power L p.d (t * s)) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive [ord, ix]
      exact integer_mul (integer_power (t * s) (integer_regular ord.andE₂.andE₁ ix)) ord.andE₂.andE₂.andE₁
    have hsum_eq : matEq (algCoords (orbitSum Ls p.d (succ t)) p.e p.d)
        (matAdd (algCoords (orbitSum Ls p.d t) p.e p.d) (algCoords (power Ls p.d t) p.e p.d) p.d one)
        p.d one ∈ theory D x := by
      ipra_derive []
      exact matEq_trans (matMul_congr_left p.e p.d p.d one (matEq_of_eq (orbit_succ Ls p.d t)))
        (matMul_add_left _ _ p.e p.d p.d one)
    have hemb_sum : matEq (embedOver p (algCoords (orbitSum Ls p.d (succ t)) p.e p.d))
        (matAdd (embedOver p (algCoords (orbitSum Ls p.d t) p.e p.d))
          (embedOver p (algCoords (power Ls p.d t) p.e p.d)) p.d one) p.d one ∈ theory D x := by
      have h1 := embedOver_congr p ord ist_o (by ipra_derive [it_o, ip_t]; exact integer_add it_o ip_t) hsum_eq
      have h2 : matEq (embedOver p (matAdd (algCoords (orbitSum Ls p.d t) p.e p.d)
          (algCoords (power Ls p.d t) p.e p.d) p.d one))
          (matAdd (embedOver p (algCoords (orbitSum Ls p.d t) p.e p.d))
            (embedOver p (algCoords (power Ls p.d t) p.e p.d)) p.d one) p.d one ∈ theory D x := by
        ipra_derive [ord, it_o, ip_t]; exact embedOver_add ord it_o ip_t
      ipra_derive [h1, h2]; exact matEq_trans h1 h2
    have hpm : matEq (algCoords (power Ls p.d t) p.e p.d)
        (algCoords (power L p.d (t * s)) p.e p.d) p.d one ∈ theory D x := by
      ipra_derive []
      exact matMul_congr_left p.e p.d p.d one (power_mul L p.d s t)
    have eip_t : integerRect (embedOver p (algCoords (power Ls p.d t) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, ip_t]; exact (embedOver_spec ord ip_t).andE₁
    have eip_st : integerRect (embedOver p (algCoords (power L p.d (t * s)) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, ip_st]; exact (embedOver_spec ord ip_st).andE₁
    have eit_o : integerRect (embedOver p (algCoords (orbitSum Ls p.d t) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, it_o]; exact (embedOver_spec ord it_o).andE₁
    have eist_o : integerRect (embedOver p (algCoords (orbitSum Ls p.d (succ t)) p.e p.d)) p.d one ∈ theory D x := by
      ipra_derive [ord, ist_o]; exact (embedOver_spec ord ist_o).andE₁
    have hpow_one : (overKernelEval p T m (algCoords (power Ls p.d t) p.e p.d) ≐ one) ∈ theory D x := by
      have hc := kernelEval_congr ordE hm pk hdeg eip_t eip_st (embedOver_congr p ord ip_t ip_st hpm)
      have hp := overKernelEval_power p (t * s) ord hm pk hdeg ix
      ipra_derive [hm, hωs, hc, hp]
      have hm_pos := Common.pos_of_one_le (le_of_lt hm.andE₁)
      have hωs' := hωs.eqTrans (div_mod_of_lt hm_pos hm.andE₁).andE₂.eqSymm
      exact hc.eqTrans (hp.eqTrans
        ((congrAp2 remF ((congrPw (.eqRefl ω) (mul_comm t s)).eqTrans (pw_pow ω s t).eqSymm) (.eqRefl m)).eqTrans
          ((AnalyticNumberTheory.Order.pw_rem_congr hm_pos hωs' t).eqTrans
            ((congrAp2 remF (pw_one_base t) (.eqRefl m)).eqTrans
              (div_mod_of_lt hm_pos hm.andE₁).andE₂))))
    have hc_s := kernelEval_congr ordE hm pk hdeg eist_o
      (by ipra_derive [eit_o, eip_t]; exact integer_add eit_o eip_t) hemb_sum
    have ha_s := kernelEval_add ordE hm pk hdeg eit_o eip_t
    ipra_derive [hm, hc_s, ha_s, ht, hpow_one]
    have hm_pos := Common.pos_of_one_le (le_of_lt hm.andE₁)
    have hrem_t := (congrAp2 remF ht (.eqRefl m)).eqTrans (rem_idempotent hm_pos)
    have hrem_1 := (congrAp2 remF hpow_one (.eqRefl m))
    exact hc_s.eqTrans (ha_s.eqTrans
      ((rem_add_congr_all hrem_t hrem_1).eqTrans
        (congrAp2 remF (succ_eq_add_one t).eqSymm (.eqRefl m))))
  have heval := term_induction D x ψ trivial hbase hstep r
  rw [hsub r] at heval
  have io_r := integer_orbitSum_mem iLs r
  have ir_o : integerRect (algCoords (orbitSum Ls p.d r) p.e p.d) p.d one ∈ theory D x := by
    ipra_derive [ord, io_r]; exact integer_mul io_r ord.andE₂.andE₂.andE₁
  have hz_eq : matEq (algCoords (orbitSum Ls p.d r) p.e p.d) (zeroMat p.d one) p.d one ∈ theory D x := by
    ipra_derive [horb]
    exact matEq_trans (matMul_congr_left p.e p.d p.d one horb) (matMul_zero_left p.d p.d one p.e)
  have hzr := embedOver_congr p ord ir_o (of_derivation .nil (integer_zero p.d one)) hz_eq
  have he0 := embedOver_zero p ord
  have eir : integerRect (embedOver p (algCoords (orbitSum Ls p.d r) p.e p.d)) p.d one ∈ theory D x := by
    ipra_derive [ord, ir_o]; exact (embedOver_spec ord ir_o).andE₁
  have hcz := kernelEval_congr ordE hm pk hdeg eir (of_derivation .nil (integer_zero p.d one))
    (by ipra_derive [hzr, he0]; exact matEq_trans hzr he0)
  have hz0 := kernelEval_zero ordE hm pk hdeg
  ipra_derive [heval, hcz, hz0]
  exact heval.eqSymm.eqTrans (hcz.eqTrans hz0)

end HelpersAndOrder

-- ============================================================================
-- Section 2: `PrimePowWitness`, `NegSquareWitness`, and tensor stability
-- ============================================================================

section Witnesses

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Existence of an integral element `X` of `(E, d)` whose regular action has exact
prime-power order `p^(e₀+1)` witnessed by `X^(p^(e₀+1)) = I` and `∑_{j<p} X^(j·p^e₀) = 0`. -/
def PrimePowWitness (Γ : List (Fm PTm n)) (E d p e₀ : PTm n) : Prop :=
  ∃ X : PTm n,
    (Γ ⊢[PRAAx] integerRect X d one) ∧
    (Γ ⊢[PRAAx] matEq (power (regRep E d X) d (pw p (succ e₀))) (identityMat d) d d) ∧
    (Γ ⊢[PRAAx] matEq (orbitSum (power (regRep E d X) d (pw p e₀)) d p) (zeroMat d d) d d)

/-- Existence of an integral element `X` of `(E, e, d)` satisfying `X² + d₀ · e = 0`. -/
def NegSquareWitness (Γ : List (Fm PTm n)) (E e d d₀ : PTm n) : Prop :=
  ∃ X : PTm n,
    (Γ ⊢[PRAAx] integerRect X d one) ∧
    (Γ ⊢[PRAAx] matEq (matAdd (algMul E d X X) (scaleMat (natCode d₀) e d one) d one)
      (zeroMat d one) d one)

theorem PrimePowWitness.tensorLeft {A B : TraceOrder n} {p e₀ : PTm n}
    (w : PrimePowWitness Γ A.E A.dim p e₀)
    (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (ub : Γ ⊢[PRAAx] integerRect B.a B.dim one) :
    PrimePowWitness Γ (A.tensor B).E (A.tensor B).dim p e₀ := by
  obtain ⟨X, hint, hper, horb⟩ := w
  have pos := Common.one_le_mul A.dim B.dim ha.andE₁ hb.andE₁
  have algB := hb.andE₂.andE₁.andE₁.andE₁
  have hact := matEq_trans (tensor_action A.E B.E X B.a pos)
    (matKron_congr_matEq (matEq_refl _ _ _) (isRatAlg_leftUnit algB))
  have hpow (r : PTm n) := ipra_chain matEq_trans [
    power_of_matEq r hact,
    power_matKron _ (identityMat B.dim) A.dim B.dim r,
    matKron_congr_matEq (matEq_refl _ _ _) (power_id_fs r B.dim)]
  exact ⟨simpleTensor X B.a A.dim B.dim, integer_tensor pos hint ub,
    ipra_chain matEq_trans [hpow (pw p (succ e₀)),
      matKron_congr_matEq hper (matEq_refl _ _ _), matKron_id A.dim B.dim],
    ipra_chain matEq_trans [
      orbitSum_of_matEq_fs p (hpow (pw p e₀)),
      orbitSum_matKron_left _ A.dim B.dim p,
      matKron_congr_matEq horb (matEq_refl _ _ _),
      matKron_zero_left_fs (identityMat B.dim) A.dim A.dim B.dim B.dim]⟩

theorem PrimePowWitness.tensorRight {A B : TraceOrder n} {p e₀ : PTm n}
    (w : PrimePowWitness Γ B.E B.dim p e₀)
    (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (ua : Γ ⊢[PRAAx] integerRect A.a A.dim one) :
    PrimePowWitness Γ (A.tensor B).E (A.tensor B).dim p e₀ := by
  obtain ⟨X, hint, hper, horb⟩ := w
  have pos := Common.one_le_mul A.dim B.dim ha.andE₁ hb.andE₁
  have algA := ha.andE₂.andE₁.andE₁.andE₁
  have hact := matEq_trans (tensor_action A.E B.E A.a X pos)
    (matKron_congr_matEq (isRatAlg_leftUnit algA) (matEq_refl _ _ _))
  have hpow (r : PTm n) := ipra_chain matEq_trans [
    power_of_matEq r hact,
    power_matKron (identityMat A.dim) _ A.dim B.dim r,
    matKron_congr_matEq (power_id_fs r A.dim) (matEq_refl _ _ _)]
  exact ⟨simpleTensor A.a X A.dim B.dim, integer_tensor pos ua hint,
    ipra_chain matEq_trans [hpow (pw p (succ e₀)),
      matKron_congr_matEq (matEq_refl _ _ _) hper, matKron_id A.dim B.dim],
    ipra_chain matEq_trans [
      orbitSum_of_matEq_fs p (hpow (pw p e₀)),
      orbitSum_matKron_right _ A.dim B.dim p,
      matKron_congr_matEq (matEq_refl _ _ _) horb,
      matKron_zero_right_fs (identityMat A.dim) A.dim A.dim B.dim B.dim]⟩

theorem NegSquareWitness.tensorLeft {A B : TraceOrder n} {d₀ : PTm n}
    (w : NegSquareWitness Γ A.E A.a A.dim d₀)
    (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (ub : Γ ⊢[PRAAx] integerRect B.a B.dim one) :
    NegSquareWitness Γ (A.tensor B).E (A.tensor B).a (A.tensor B).dim d₀ := by
  obtain ⟨X, hint, hsq⟩ := w
  have pos := Common.one_le_mul A.dim B.dim ha.andE₁ hb.andE₁
  have algB := hb.andE₂.andE₁.andE₁.andE₁
  have hmul : Γ ⊢[PRAAx] matEq
      (algMul (A.tensor B).E (A.dim * B.dim) (simpleTensor X B.a A.dim B.dim) (simpleTensor X B.a A.dim B.dim))
      (simpleTensor (algMul A.E A.dim X X) B.a A.dim B.dim) (A.dim * B.dim) one := by
    have h1 := matEq_trans (tensor_action A.E B.E X B.a pos)
      (matKron_congr_matEq (matEq_refl _ _ _) (isRatAlg_leftUnit algB))
    have h3 : Γ ⊢[PRAAx] matEq
        (matMul (matKron (regRep A.E A.dim X) (identityMat B.dim) A.dim A.dim B.dim B.dim)
          (matKron X B.a A.dim one B.dim one) (A.dim * B.dim) (A.dim * B.dim) one)
        (matKron (algMul A.E A.dim X X)
          (matMul (identityMat B.dim) B.a B.dim B.dim one) A.dim one B.dim one)
        (A.dim * B.dim) one := by
      have raw := matMul_matKron (Γ := Γ) (regRep A.E A.dim X) (identityMat B.dim) X B.a
        A.dim A.dim one B.dim B.dim one
      ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq, subst_matMul]
      exact raw
    have h4 : Γ ⊢[PRAAx] matEq
        (matKron (algMul A.E A.dim X X)
          (matMul (identityMat B.dim) B.a B.dim B.dim one) A.dim one B.dim one)
        (matKron (algMul A.E A.dim X X) B.a A.dim one B.dim one)
        (A.dim * B.dim) one := by
      have raw := matKron_congr_matEq (Γ := Γ) (matEq_refl (algMul A.E A.dim X X) A.dim one)
        (matMul_id_left (Γ := Γ) B.a B.dim one)
      ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
      exact raw
    exact ipra_chain matEq_trans [
      matMul_congr_left _ _ _ _ h1,
      matMul_congr_right _ _ _ _ (simple_vector X B.a pos),
      h3, h4,
      matEq_symm (simple_vector _ B.a pos)]
  have hscale : Γ ⊢[PRAAx] matEq
      (scaleMat (natCode d₀) (simpleTensor A.a B.a A.dim B.dim) (A.dim * B.dim) one)
      (simpleTensor (scaleMat (natCode d₀) A.a A.dim one) B.a A.dim B.dim) (A.dim * B.dim) one := by
    have hk : Γ ⊢[PRAAx] matEq
        (matKron (scaleMat (natCode d₀) A.a A.dim one) B.a A.dim one B.dim one)
        (scaleMat (natCode d₀) (matKron A.a B.a A.dim one B.dim one) (A.dim * B.dim) one)
        (A.dim * B.dim) one := by
      have raw := matKron_scale_left (Γ := Γ) (natCode d₀) A.a B.a A.dim one B.dim one
      ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
      exact raw
    exact ipra_chain matEq_trans [
      scaleMat_congr_matEq (rationalEq_refl _) (simple_vector A.a B.a pos),
      matEq_symm hk, matEq_symm (simple_vector _ B.a pos)]
  have hadd : Γ ⊢[PRAAx] matEq
      (matAdd (matKron (algMul A.E A.dim X X) B.a A.dim one B.dim one)
        (matKron (scaleMat (natCode d₀) A.a A.dim one) B.a A.dim one B.dim one)
        (A.dim * B.dim) one)
      (matKron (matAdd (algMul A.E A.dim X X) (scaleMat (natCode d₀) A.a A.dim one) A.dim one)
        B.a A.dim one B.dim one) (A.dim * B.dim) one := by
    have raw := matKron_add_left (Γ := Γ) (algMul A.E A.dim X X)
      (scaleMat (natCode d₀) A.a A.dim one) B.a A.dim one B.dim one
    ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact matEq_symm raw
  have hsqk : Γ ⊢[PRAAx] matEq
      (matKron (matAdd (algMul A.E A.dim X X) (scaleMat (natCode d₀) A.a A.dim one) A.dim one)
        B.a A.dim one B.dim one)
      (matKron (zeroMat A.dim one) B.a A.dim one B.dim one) (A.dim * B.dim) one := by
    have raw := matKron_congr_matEq (Γ := Γ) hsq (matEq_refl B.a B.dim one)
    ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact raw
  have hz : Γ ⊢[PRAAx] matEq
      (matKron (zeroMat A.dim one) B.a A.dim one B.dim one)
      (zeroMat (A.dim * B.dim) one) (A.dim * B.dim) one := by
    have raw := matKron_zero_left_fs (Γ := Γ) B.a A.dim one B.dim one
    ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact raw
  exact ⟨simpleTensor X B.a A.dim B.dim, integer_tensor pos hint ub,
    ipra_chain matEq_trans [
      matAdd_congr_matEq hmul hscale,
      matAdd_congr_matEq (simple_vector _ B.a pos) (simple_vector _ B.a pos),
      hadd, hsqk, hz]⟩

theorem NegSquareWitness.tensorRight {A B : TraceOrder n} {d₀ : PTm n}
    (w : NegSquareWitness Γ B.E B.a B.dim d₀)
    (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (ua : Γ ⊢[PRAAx] integerRect A.a A.dim one) :
    NegSquareWitness Γ (A.tensor B).E (A.tensor B).a (A.tensor B).dim d₀ := by
  obtain ⟨X, hint, hsq⟩ := w
  have pos := Common.one_le_mul A.dim B.dim ha.andE₁ hb.andE₁
  have algA := ha.andE₂.andE₁.andE₁.andE₁
  have hmul : Γ ⊢[PRAAx] matEq
      (algMul (A.tensor B).E (A.dim * B.dim) (simpleTensor A.a X A.dim B.dim) (simpleTensor A.a X A.dim B.dim))
      (simpleTensor A.a (algMul B.E B.dim X X) A.dim B.dim) (A.dim * B.dim) one := by
    have h1 := matEq_trans (tensor_action A.E B.E A.a X pos)
      (matKron_congr_matEq (isRatAlg_leftUnit algA) (matEq_refl _ _ _))
    have h3 : Γ ⊢[PRAAx] matEq
        (matMul (matKron (identityMat A.dim) (regRep B.E B.dim X) A.dim A.dim B.dim B.dim)
          (matKron A.a X A.dim one B.dim one) (A.dim * B.dim) (A.dim * B.dim) one)
        (matKron (matMul (identityMat A.dim) A.a A.dim A.dim one)
          (algMul B.E B.dim X X) A.dim one B.dim one)
        (A.dim * B.dim) one := by
      have raw := matMul_matKron (Γ := Γ) (identityMat A.dim) (regRep B.E B.dim X) A.a X
        A.dim A.dim one B.dim B.dim one
      ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq, subst_matMul]
      exact raw
    have h4 : Γ ⊢[PRAAx] matEq
        (matKron (matMul (identityMat A.dim) A.a A.dim A.dim one)
          (algMul B.E B.dim X X) A.dim one B.dim one)
        (matKron A.a (algMul B.E B.dim X X) A.dim one B.dim one)
        (A.dim * B.dim) one := by
      have raw := matKron_congr_matEq (Γ := Γ) (matMul_id_left (Γ := Γ) A.a A.dim one)
        (matEq_refl (algMul B.E B.dim X X) B.dim one)
      ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
      exact raw
    exact ipra_chain matEq_trans [
      matMul_congr_left _ _ _ _ h1,
      matMul_congr_right _ _ _ _ (simple_vector A.a X pos),
      h3, h4,
      matEq_symm (simple_vector A.a _ pos)]
  have hscale : Γ ⊢[PRAAx] matEq
      (scaleMat (natCode d₀) (simpleTensor A.a B.a A.dim B.dim) (A.dim * B.dim) one)
      (simpleTensor A.a (scaleMat (natCode d₀) B.a B.dim one) A.dim B.dim) (A.dim * B.dim) one := by
    have hk : Γ ⊢[PRAAx] matEq
        (matKron A.a (scaleMat (natCode d₀) B.a B.dim one) A.dim one B.dim one)
        (scaleMat (natCode d₀) (matKron A.a B.a A.dim one B.dim one) (A.dim * B.dim) one)
        (A.dim * B.dim) one := by
      have raw := matKron_scale_right (Γ := Γ) (natCode d₀) A.a B.a A.dim one B.dim one
      ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
      exact raw
    exact ipra_chain matEq_trans [
      scaleMat_congr_matEq (rationalEq_refl _) (simple_vector A.a B.a pos),
      matEq_symm hk, matEq_symm (simple_vector A.a _ pos)]
  have hadd : Γ ⊢[PRAAx] matEq
      (matAdd (matKron A.a (algMul B.E B.dim X X) A.dim one B.dim one)
        (matKron A.a (scaleMat (natCode d₀) B.a B.dim one) A.dim one B.dim one)
        (A.dim * B.dim) one)
      (matKron A.a (matAdd (algMul B.E B.dim X X) (scaleMat (natCode d₀) B.a B.dim one) B.dim one)
        A.dim one B.dim one) (A.dim * B.dim) one := by
    have raw := matKron_add_right (Γ := Γ) A.a (algMul B.E B.dim X X)
      (scaleMat (natCode d₀) B.a B.dim one) A.dim one B.dim one
    ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact matEq_symm raw
  have hsqk : Γ ⊢[PRAAx] matEq
      (matKron A.a (matAdd (algMul B.E B.dim X X) (scaleMat (natCode d₀) B.a B.dim one) B.dim one)
        A.dim one B.dim one)
      (matKron A.a (zeroMat B.dim one) A.dim one B.dim one) (A.dim * B.dim) one := by
    have raw := matKron_congr_matEq (matEq_refl A.a A.dim one) hsq
    ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact raw
  have hz : Γ ⊢[PRAAx] matEq
      (matKron A.a (zeroMat B.dim one) A.dim one B.dim one)
      (zeroMat (A.dim * B.dim) one) (A.dim * B.dim) one := by
    have raw := matKron_zero_right_fs (Γ := Γ) A.a A.dim one B.dim one
    ipra_rw [Common.mul_one_right (one : PTm n)] at raw using [subst_matEq]
    exact raw
  exact ⟨simpleTensor A.a X A.dim B.dim, integer_tensor pos ua hint,
    ipra_chain matEq_trans [
      matAdd_congr_matEq hmul hscale,
      matAdd_congr_matEq (simple_vector A.a _ pos) (simple_vector A.a _ pos),
      hadd, hsqk, hz]⟩

/-- From a supported `PrimePowWitness` in `p` at prime `p₀`, every degree-1 prime kernel of
`p.enlarged` over a prime `m > p₀` satisfies `m ≡ 1 (mod p₀^(e₀+1))`. -/
theorem rem_eq_one_of_primePowWitness {D : PRAModel} {x : D.V}
    (p : OrderProgram) {T m p₀ e₀ : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x)
    (hp₀ : prime p₀ ∈ theory D x)
    (hpm : lt p₀ m ∈ theory D x)
    (hw : Supported (theory D x) (fun Γ => PrimePowWitness Γ p.E p.d p₀ e₀)) :
    (rem m (pw p₀ (succ e₀)) ≐ one) ∈ theory D x := by
  obtain ⟨Γ₀, uses, X, hint₀, hper₀, horb₀⟩ := hw.obtain_context
  have hint := of_derivation uses hint₀
  have hper := of_derivation uses hper₀
  have horb := of_derivation uses horb₀
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory D x := by
    ipra_derive [ord]; exact OrderProgram.enlarged_data (p := p) ord
  have ip : integerRect (algCoords (power (regRep p.E p.d X) p.d (pw p₀ (succ e₀))) p.e p.d)
      p.d one ∈ theory D x := by
    ipra_derive [ord, hint]
    exact integer_mul (integer_power _ (integer_regular ord.andE₂.andE₁ hint)) ord.andE₂.andE₂.andE₁
  have hcol : matEq (algCoords (power (regRep p.E p.d X) p.d (pw p₀ (succ e₀))) p.e p.d)
      p.e p.d one ∈ theory D x := by
    ipra_derive [hper]
    exact matEq_trans (matMul_congr_left p.e p.d p.d one hper) (matMul_id_left p.e p.d one)
  have hemb := embedOver_congr p ord ip (by ipra_derive [ord]; exact ord.andE₂.andE₂.andE₁) hcol
  have eip : integerRect (embedOver p (algCoords (power (regRep p.E p.d X) p.d (pw p₀ (succ e₀))) p.e p.d))
      p.d one ∈ theory D x := by
    ipra_derive [ord, ip]; exact (embedOver_spec ord ip).andE₁
  have eie : integerRect p.enlarged.e p.d one ∈ theory D x := by
    ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
  have hpow1 : (rem (pw (overKernelEval p T m X) (pw p₀ (succ e₀))) m ≐ one) ∈ theory D x := by
    have h1 := overKernelEval_power p (pw p₀ (succ e₀)) ord hm k hdeg hint
    have h2 := kernelEval_congr ordE hm k hdeg eip eie hemb
    have h3 := kernelEval_unit ordE hm k hdeg
    ipra_derive [h1, h2, h3]
    exact h1.eqSymm.eqTrans (h2.eqTrans h3)
  have hpow0 : neg (rem (pw (overKernelEval p T m X) (pw p₀ e₀)) m ≐ one) ∈ theory D x := by
    refine Foundations.GeneratedModels.mem_neg_iff.mpr fun heq => ?_
    have hrm0 := rem_count_zero_of_over_orbit_zero p p₀ ord hm k hdeg hint heq horb
    have hbad : Fm.bot ∈ theory D x := by
      ipra_derive [hm, hp₀, hpm, hrm0]
      have hsmall := (div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hpm).andE₂
      exact succ_ne_zero (le_antisymm (le_congr (.eqRefl _) (hsmall.eqSymm.eqTrans hrm0)
        (le_trans Common.one_le_two hp₀.andE₁)) (zero_le _))
    exact hbad
  ipra_derive [hm, hp₀, hpow1, hpow0]
  exact rem_eq_one_of_prime_pow_order hm hp₀ hpow1 hpow0

/-- From supported `NegSquareWitness`es (`I² = -e`, `J² = -d₀·e`) in `p`, `X := I·J`
satisfies `X² = d₀·e`, giving `(rb m d₀ ≐ one) ∈ theory D x` at every degree-1
prime kernel of `p.enlarged` over prime `m`. -/
theorem rb_one_of_negSquare_pair {D : PRAModel} {x : D.V}
    (p : OrderProgram) {T m d₀ : PTm 1}
    (ord : orderData p.E p.e p.d p.D ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (k : PrimeKernel D x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory D x)
    (hwI : Supported (theory D x) (fun Γ => NegSquareWitness Γ p.E p.e p.d one))
    (hwJ : Supported (theory D x) (fun Γ => NegSquareWitness Γ p.E p.e p.d d₀)) :
    (rb m d₀ ≐ one) ∈ theory D x := by
  obtain ⟨Γ₁, u₁, I, hIi, hIsq⟩ := hwI.obtain_context
  obtain ⟨Γ₂, u₂, J, hJi, hJsq⟩ := hwJ.obtain_context
  have iI := of_derivation u₁ hIi
  have iJ := of_derivation u₂ hJi
  have sqI := of_derivation u₁ hIsq
  have sqJ := of_derivation u₂ hJsq
  let X := algMul p.E p.d I J
  have ix : integerRect X p.d one ∈ theory D x := by
    ipra_derive [ord, iI, iJ]; exact integer_product ord.andE₂.andE₁ iI iJ
  have hsq : matEq (algMul p.E p.d X X) (scaleMat (natCode d₀) p.e p.d one) p.d one ∈ theory D x := by
    ipra_derive [ord, sqI, sqJ]
    let Δ : List (Fm PTm 1) := [
      orderData p.E p.e p.d p.D,
      matEq (matAdd (algMul p.E p.d I I) (scaleMat (natCode one) p.e p.d one) p.d one) (zeroMat p.d one) p.d one,
      matEq (matAdd (algMul p.E p.d J J) (scaleMat (natCode d₀) p.e p.d one) p.d one) (zeroMat p.d one) p.d one]
    have hComm := ord.andE₁.andE₁
    have hAlg := hComm.andE₁
    have hi2 := matEq_matNeg_of_add_zero sqI
    have hj2 := matEq_matNeg_of_add_zero sqJ
    have hswap : Δ ⊢[PRAAx] matEq (algMul p.E p.d X X)
        (algMul p.E p.d (algMul p.E p.d I I) (algMul p.E p.d J J)) p.d one :=
      ipra_chain matEq_trans [
        algMul_assoc hAlg I J X,
        matMul_congr_right (regRep p.E p.d I) p.d p.d one (algMul_left_comm hComm J I J),
        matEq_symm (algMul_assoc hAlg I I (algMul p.E p.d J J))]
    have hneg_prod : Δ ⊢[PRAAx] matEq
        (algMul p.E p.d (matNeg (scaleMat (natCode one) p.e p.d one) p.d one)
          (matNeg (scaleMat (natCode d₀) p.e p.d one) p.d one))
        (scaleMat (natCode d₀) p.e p.d one) p.d one :=
      ipra_chain matEq_trans [
        matMul_congr_left (matNeg (scaleMat (natCode d₀) p.e p.d one) p.d one) p.d p.d one
          (regRep_congr_matEq (matNeg_congr_matEq (scaleMat_one p.e p.d one))),
        matMul_congr_left (matNeg (scaleMat (natCode d₀) p.e p.d one) p.d one) p.d p.d one
          (regRep_neg p.E p.d p.e),
        matMul_neg_left (regRep p.E p.d p.e) (matNeg (scaleMat (natCode d₀) p.e p.d one) p.d one)
          p.d p.d one,
        matNeg_congr_matEq (algMul_leftUnit_fs hAlg),
        matNeg_neg (scaleMat (natCode d₀) p.e p.d one) p.d one]
    exact ipra_chain matEq_trans [
      hswap,
      matMul_congr_left (algMul p.E p.d J J) p.d p.d one (regRep_congr_matEq hi2),
      matMul_congr_right (regRep p.E p.d (matNeg (scaleMat (natCode one) p.e p.d one) p.d one)) p.d p.d one hj2,
      hneg_prod]
  exact rb_one_of_enlarged_square p ord ix hsq hm k hdeg

/-- Combining `rb m d ≐ 1` with `m ≡ 1 (mod 4)` flips via quadratic reciprocity
to `rb d m ≐ 1` for every odd prime `d < m`. -/
theorem rb_flip_one_of_enlarged_square {D : PRAModel} {x : D.V} {d m : PTm 1}
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (hdm : lt d m ∈ theory D x)
    (hm4 : (rem m (two * two) ≐ one) ∈ theory D x)
    (hrb : (rb m d ≐ one) ∈ theory D x) :
    (rb d m ≐ one) ∈ theory D x := by
  ipra_derive [hd, hodd, hm, hdm, hm4, hrb]
  have hne : _ ⊢[PRAAx] neg (m ≐ d) := .impI (lt_irrefl d _ (lt_congr (.eqRefl d) Prf.hyp0 hdm.wk))
  have hrec := reciprocity_one_left hm hd hodd hne hm4
  have hsm := (sign_eq m d).eqTrans ((congrMonus (.eqRefl one) hrb).eqTrans (monus_self one))
  exact rb_of_sign_zero (hrec.eqSymm.eqTrans hsm)

end Witnesses

-- ============================================================================
-- Section 3: Binary, cyclotomic, and quadratic witnesses
-- ============================================================================

section ConcreteWitnesses

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `PrimePowWitness` for `TraceOrder.binary a` at prime `2`, exponent `succ a`. -/
theorem PrimePowWitness.binary (a : PTm n) :
    let B := TraceOrder.binary a
    PrimePowWitness Γ B.E B.dim two (succ a) := by
  intro B
  let h := pw two (succ a)
  have hh : Γ ⊢[PRAAx] lt one h :=
    lt_of_lt_of_le (le_refl two) (le_congr (one_mul two) (pw_succ two a).eqSymm
      (mul_le_mul_right two (pw_one_le Common.one_le_two a)))
  have hreg := regRep_stdCol B.E h one hh
  have he1 : Γ ⊢[PRAAx] pw two (succ (succ a)) ≐ h * two := pw_succ two (succ a)
  exact ⟨stdCol h one, RationalNegacyclic.integer_standard hh,
    matEq_trans (matEq_of_eq (congrAp2 _ he1 (.eqRefl _)))
      (matEq_trans (power_of_matEq _ hreg) (RationalMetricGraph.binary_period hh)),
    matEq_trans (orbitSum_of_matEq_fs two (power_of_matEq h hreg))
      (RationalMetricGraph.signed_orbit hh)⟩

/-- `PrimePowWitness` for `TraceOrder.cyclotomic p (pred p) (pw p e)` at odd prime `p`, exponent `e`. -/
theorem PrimePowWitness.cyclotomic (e : PTm n) {p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] lt two p) :
    let B := TraceOrder.cyclotomic p (pred p) (pw p e)
    PrimePowWitness Γ B.E B.dim p e := by
  intro B
  let s := pw p e
  let m₀ := pred p
  let h := m₀ * s
  have size : Γ ⊢[PRAAx] p ≐ succ m₀ := prime_eq_succ_pred hp
  have hs : Γ ⊢[PRAAx] le one s := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  have hm₀ : Γ ⊢[PRAAx] le two m₀ := Common.le_of_lt_succ (lt_congr (.eqRefl _) size odd)
  have hh : Γ ⊢[PRAAx] lt one h := TraceOrder.degree_bound hm₀ hs
  have hdim : Γ ⊢[PRAAx] h ≐ s * m₀ := mul_comm m₀ s
  have hreg : Γ ⊢[PRAAx] matEq (regRep B.E h (stdCol h one)) (entry (RationalCyclotomic.basis h s) one) h h :=
    regRep_stdCol B.E h one hh
  have he1 : Γ ⊢[PRAAx] pw p (succ e) ≐ s * succ m₀ :=
    (pw_succ p e).eqTrans (congrMul (.eqRefl s) size)
  have hper_base : Γ ⊢[PRAAx] matEq (power (entry (RationalCyclotomic.basis h s) one) h (s * succ m₀))
      (identityMat h) h h :=
    RationalMetricGraph.cyclotomic_period hs hdim hh
  have horb_base : Γ ⊢[PRAAx] matEq (orbitSum (power (entry (RationalCyclotomic.basis h s) one) h s) h (succ m₀))
      (zeroMat h h) h h :=
    RationalMetricGraph.cyclotomic_sum hs hdim hh
  exact ⟨stdCol h one, RationalNegacyclic.integer_standard hh,
    matEq_trans (matEq_of_eq (congrAp2 _ he1 (.eqRefl _)))
      (matEq_trans (power_of_matEq (s * succ m₀) hreg) hper_base),
    matEq_trans (matEq_of_eq (congrAp2 _ size (.eqRefl _)))
      (matEq_trans (orbitSum_of_matEq_fs (succ m₀) (power_of_matEq s hreg)) horb_base)⟩

/-- `NegSquareWitness` for `TraceOrder.binary a` with `d₀ = 1` (`i² + e = 0`). -/
theorem NegSquareWitness.binary (a : PTm n) :
    let B := TraceOrder.binary a
    NegSquareWitness Γ B.E B.a B.dim one := by
  intro B
  have hpos : Γ ⊢[PRAAx] le one (pw two a) := pw_one_le Common.one_le_two a
  have hlt : Γ ⊢[PRAAx] lt (pw two a) (pw two (succ a)) :=
    lt_congr (Common.mul_one_right _) (pw_succ two a).eqSymm
      (Order.mul_lt_mul_left hpos (le_refl two))
  have himag : Γ ⊢[PRAAx] matEq (algMul B.E B.dim (TraceOrder.binaryUnit a) (TraceOrder.binaryUnit a))
      (matNeg B.a B.dim one) B.dim one := (TraceOrder.binary_marked a).andE₂.andE₁
  exact ⟨TraceOrder.binaryUnit a, RationalNegacyclic.integer_standard hlt,
    ipra_chain matEq_trans [
      matAdd_congr_matEq himag (scaleMat_one B.a B.dim one),
      matAdd_comm (matNeg B.a B.dim one) B.a B.dim one,
      matAdd_neg_cancel B.a B.dim one]⟩

private theorem vec2_eq {X Y : PTm n}
    (a : Γ ⊢[PRAAx] RationalArgmin.rationalEq
      (GaussianPolynomialDeterminantTerms.cell X zero zero)
      (GaussianPolynomialDeterminantTerms.cell Y zero zero))
    (b : Γ ⊢[PRAAx] RationalArgmin.rationalEq
      (GaussianPolynomialDeterminantTerms.cell X one zero)
      (GaussianPolynomialDeterminantTerms.cell Y one zero)) :
    Γ ⊢[PRAAx] matEq X Y two one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hr, hz] with [a, b] using [GaussianPolynomialDeterminantTerms.subst_cell,
    RationalArgmin.subst_rationalEq]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [RationalArgmin.subst_rationalEq,
    GaussianPolynomialDeterminantTerms.subst_cell]
  ipra_rcases Foundations.BackwardViability.bit_of_lt_two hr as l | r with [a, b]
  · ipra_rw [l] using [RationalArgmin.subst_rationalEq, GaussianPolynomialDeterminantTerms.subst_cell]
    exact a
  · ipra_rw [r] using [RationalArgmin.subst_rationalEq, GaussianPolynomialDeterminantTerms.subst_cell]
    exact b

/-- `NegSquareWitness` for `RationalQuadratic.certificate c d` (`d + 1 = 4c`) with `d₀ = d`. -/
theorem NegSquareWitness.quadratic {c d : PTm n}
    (disc : Γ ⊢[PRAAx] d + one ≐ two * two * c) :
    let Q := RationalQuadratic.certificate c d
    NegSquareWitness Γ Q.E Q.a two d := by
  intro Q
  let e : PTm n := stdCol two zero
  let w : PTm n := stdCol two one
  let S : PTm n := scaleMat (natCode two) w two one
  let J : PTm n := matSub S e two one
  have ie : Γ ⊢[PRAAx] integerRect e two one :=
    RationalNegacyclic.integer_standard (le_trans (le_refl one) Common.one_le_two)
  have iw : Γ ⊢[PRAAx] integerRect w two one := RationalNegacyclic.integer_standard (le_refl two)
  have iJ : Γ ⊢[PRAAx] integerRect J two one := integer_add (integer_scale two iw) (integer_neg ie)
  have hAlg : Γ ⊢[PRAAx] isRatAlg Q.E e two := (RationalQuadratic.algebra c).andE₁
  have hw2 : Γ ⊢[PRAAx] matEq (algMul Q.E two w w)
      (matSub w (scaleMat (natCode c) e two one) two one) two one := by
    have hreg : Γ ⊢[PRAAx] matEq (regRep Q.E two w) (RationalQuadratic.companion c) two two :=
      matEq_trans (regRep_stdCol Q.E two one (le_refl two))
        (matEq_of_eq (RationalQuadratic.basis_one (Γ := Γ) c))
    have h0lt2 : Γ ⊢[PRAAx] lt zero two := le_trans (le_refl one) Common.one_le_two
    have h1lt2 : Γ ⊢[PRAAx] lt one two := le_refl two
    have h0lt1 : Γ ⊢[PRAAx] lt zero one := le_refl one
    have hne01 : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) := Common.ne_of_lt h0lt1
    have hne10 : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := Order.ne_symm hne01
    have hcol : Γ ⊢[PRAAx] matEq
        (RationalStarAlgebraTraceForm.colOfMat (RationalQuadratic.companion c) one two)
        (matSub w (scaleMat (natCode c) e two one) two one) two one :=
      vec2_eq
        (RationalDivision.rationalEq_trans
          (rationalEq_of_eq
            ((RationalStarAlgebraTraceForm.colOfMat_at _ _ _ _ h0lt2).eqTrans
              (RationalTwoByTwo.at01 _ _ _ _)))
          (RationalDivision.rationalEq_symm
            (RationalDivision.rationalEq_trans
              (rationalEq_of_eq
                ((RationalMatrixTraceAndProjectors.matSub_at _ _ _ _ _ _ h0lt2 h0lt1).eqTrans
                  (RationalDivision.subtract_congr
                    (RationalStarAlgebraTraceForm.stdCol_off two one zero h0lt2 h1lt2 hne01)
                    ((RationalMatrixScaling.scaleMat_at (natCode c) e two one zero zero h0lt2 h0lt1).eqTrans
                      (RationalAlgebra.multiply_congr (.eqRefl _)
                        (RationalStarAlgebraTraceForm.stdCol_diag two zero zero h0lt2 h0lt2 (.eqRefl _)))))))
              (RationalDivision.rationalEq_trans
                (RationalDivision.rationalEq_add_zero_left _)
                (RationalDivision.rationalEq_negative_congr
                  (RationalDivision.rationalEq_multiply_one_right (natCode c)))))))
        (RationalDivision.rationalEq_trans
          (rationalEq_of_eq
            ((RationalStarAlgebraTraceForm.colOfMat_at _ _ _ _ h1lt2).eqTrans
              (RationalTwoByTwo.at11 _ _ _ _)))
          (RationalDivision.rationalEq_symm
            (RationalDivision.rationalEq_trans
              (rationalEq_of_eq
                ((RationalMatrixTraceAndProjectors.matSub_at _ _ _ _ _ _ h1lt2 h0lt1).eqTrans
                  (RationalDivision.subtract_congr
                    (RationalStarAlgebraTraceForm.stdCol_diag two one one h1lt2 h1lt2 (.eqRefl _))
                    ((RationalMatrixScaling.scaleMat_at (natCode c) e two one one zero h1lt2 h0lt1).eqTrans
                      (RationalAlgebra.multiply_congr (.eqRefl _)
                        (RationalStarAlgebraTraceForm.stdCol_off two zero one h1lt2 h0lt2 hne10))))))
              (RationalDivision.rationalEq_trans
                (RationalDivision.rationalEq_subtract_congr (rationalEq_refl _)
                  (RationalDivision.rationalEq_multiply_zero_right (rationalEq_refl _)))
                (RationalDivision.rationalEq_trans
                  (rationalEq_of_eq (RationalDivision.subtract_zero_right _))
                  (RationalDivision.rationalEq_recode _))))))
    exact ipra_chain matEq_trans [
      matMul_congr_left w two two one hreg,
      RationalStarAlgebraTraceForm.matMul_stdCol (RationalQuadratic.companion c) two two one h1lt2,
      hcol]
  have h2w : Γ ⊢[PRAAx] matEq (algMul Q.E two w e) w two one :=
    matEq_trans (algMul_comm (RationalQuadratic.algebra c) w e) (algMul_leftUnit_fs hAlg)
  have h2w_add : Γ ⊢[PRAAx] matEq (matAdd S S two one)
      (scaleMat (natCode (two * two)) w two one) two one :=
    matEq_trans (nat_scale_add two two w two one)
      (nat_scale_congr w two one (by ipra_ring : Γ ⊢[PRAAx] two + two ≐ two * two))
  have hJ2_expand : Γ ⊢[PRAAx] matEq (algMul Q.E two J J)
      (matSub (matAdd (scaleMat (natCode (two * two)) (algMul Q.E two w w) two one) e two one)
        (scaleMat (natCode (two * two)) w two one) two one) two one := by
    have h1 := algMul_sub_right_fs (Γ := Γ) (F := Q.E) (d := two) (A := J) (B := S) (C := e)
    have h2 : Γ ⊢[PRAAx] matEq (algMul Q.E two J S)
        (matSub (scaleMat (natCode (two * two)) (algMul Q.E two w w) two one) S two one) two one :=
      ipra_chain matEq_trans [
        algMul_comm (RationalQuadratic.algebra c) J S,
        algMul_scale_left_fs (Γ := Γ) (F := Q.E) (d := two) (s := natCode two) (A := w) (B := J),
        scaleMat_congr_matEq (rationalEq_refl _)
          (algMul_sub_right_fs (Γ := Γ) (F := Q.E) (d := two) (A := w) (B := S) (C := e)),
        scaleMat_sub (natCode two) _ _ two one,
        matSub_congr_matEq
          (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _)
            (matEq_trans (algMul_comm (RationalQuadratic.algebra c) w S)
              (algMul_scale_left_fs (Γ := Γ) (F := Q.E) (d := two) (s := natCode two) (A := w) (B := w))))
            (nat_scale_mul two two (algMul Q.E two w w) two one))
          (scaleMat_congr_matEq (rationalEq_refl _) h2w)]
    have h3 : Γ ⊢[PRAAx] matEq (algMul Q.E two J e) (matSub S e two one) two one :=
      matEq_trans (algMul_comm (RationalQuadratic.algebra c) J e) (algMul_leftUnit_fs hAlg)
    exact ipra_chain matEq_trans [
      h1, matSub_congr_matEq h2 h3,
      (by ipra_mat_expr : Γ ⊢[PRAAx] matEq
        (matSub (matSub (scaleMat (natCode (two * two)) (algMul Q.E two w w) two one) S two one)
          (matSub S e two one) two one)
        (matSub (matAdd (scaleMat (natCode (two * two)) (algMul Q.E two w w) two one) e two one)
          (matAdd S S two one) two one) two one),
      matSub_congr_matEq (matEq_refl _ _ _) h2w_add]
  have h4c : Γ ⊢[PRAAx] matEq (scaleMat (natCode (two * two)) (algMul Q.E two w w) two one)
      (matSub (scaleMat (natCode (two * two)) w two one)
        (scaleMat (natCode (two * two * c)) e two one) two one) two one :=
    ipra_chain matEq_trans [
      scaleMat_congr_matEq (rationalEq_refl _) hw2,
      scaleMat_sub (natCode (two * two)) _ _ two one,
      matSub_congr_matEq (matEq_refl _ _ _) (nat_scale_mul (two * two) c e two one)]
  have hd1 : Γ ⊢[PRAAx] matEq (matAdd e (scaleMat (natCode d) e two one) two one)
      (scaleMat (natCode (two * two * c)) e two one) two one :=
    ipra_chain matEq_trans [
      matAdd_congr_matEq (matEq_symm (scaleMat_one e two one : Γ ⊢[PRAAx] matEq (scaleMat (natCode one) e two one) e two one)) (matEq_refl _ _ _),
      nat_scale_add one d e two one,
      nat_scale_congr e two one ((add_comm one d).eqTrans disc)]
  have hcancel : Γ ⊢[PRAAx] matEq
      (matAdd (matSub (matAdd (matSub (scaleMat (natCode (two * two)) w two one)
          (scaleMat (natCode (two * two * c)) e two one) two one) e two one)
        (scaleMat (natCode (two * two)) w two one) two one)
        (scaleMat (natCode d) e two one) two one)
      (matSub (matAdd e (scaleMat (natCode d) e two one) two one)
        (scaleMat (natCode (two * two * c)) e two one) two one) two one := by
    ipra_mat_expr
  exact ⟨J, iJ, ipra_chain matEq_trans [
    matAdd_congr_matEq (matEq_trans hJ2_expand
      (matSub_congr_matEq (matAdd_congr_matEq h4c (matEq_refl _ _ _)) (matEq_refl _ _ _)))
      (matEq_refl _ _ _),
    hcancel,
    matSub_congr_matEq hd1 (matEq_refl _ _ _),
    matSub_self _ two one]⟩

end ConcreteWitnesses

-- ============================================================================
-- Section 4: Conductor Frobenius discharge
-- ============================================================================

section ConductorFrob

open DescendingPrimeFactors (Chain Conductor)

private theorem orderData_of_indexData_fs {D : PRAModel} {x : D.V} {A : TraceOrder 1} {c : PTm 1}
    (h : Supported (theory D x) (fun Γ => IndexData Γ A c)) :
    orderData A.E A.a A.dim c ∈ theory D x := by
  obtain ⟨Γ, uses, d⟩ := h.obtain_context
  exact of_derivation uses
    (.andI d.field (.andI d.valid.andE₂.andE₂.andE₁ (.andI d.unit (.andI d.entries d.valid.andE₁))))

private theorem dvd_four_of_two_succ_succ {D : PRAModel} {x : D.V} {a m : PTm 1}
    (hrm : (rem m (pw two (succ (succ a))) ≐ one) ∈ theory D x) :
    (rem m (two * two) ≐ one) ∈ theory D x := by
  ipra_derive [hrm]
  let Δ := [rem m (pw two (succ (succ a))) ≐ one]
  have heq : Δ ⊢[PRAAx] pw two (succ (succ a)) ≐ (two * two) * pw two a := by
    ipra_rw [pw_succ two (succ a), pw_succ two a]; ipra_ring
  have h1 : Δ ⊢[PRAAx] rem (rem m (pw two (succ (succ a)))) (two * two) ≐ rem m (two * two) :=
    rem_rem_of_factor heq
  have h4_pos : Δ ⊢[PRAAx] two * two ≐ succ (pred (two * two)) :=
    Common.pos_of_one_le (by ipra_le! : Δ ⊢[PRAAx] le one (two * two))
  have h1lt4 : Δ ⊢[PRAAx] lt one (two * two) := by ipra_le!
  exact h1.eqSymm.eqTrans ((congrAp2 remF hrm (.eqRefl _)).eqTrans (div_mod_of_lt h4_pos h1lt4).andE₂)

/-- Transport of supported `PrimePowWitness`es from order `A` to order `C`. -/
def LiftPrimePow (D : PRAModel) (x : D.V) (A C : TraceOrder 1) : Prop :=
  ∀ p₀ e₀,
    Supported (theory D x) (fun Γ => PrimePowWitness Γ A.E A.dim p₀ e₀) →
    Supported (theory D x) (fun Γ => PrimePowWitness Γ C.E C.dim p₀ e₀)

theorem LiftPrimePow.refl {D : PRAModel} {x : D.V} (A : TraceOrder 1) :
    LiftPrimePow D x A A := fun _ _ h => h

theorem LiftPrimePow.tensorLeft {D : PRAModel} {x : D.V} (A B : TraceOrder 1)
    (hA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid))
    (hB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid))
    (uB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one)) :
    LiftPrimePow D x A (A.tensor B) := fun _ _ hw =>
  ((hw.and hA).and (hB.and uB)).map fun ⟨⟨w, va⟩, vb, ub⟩ => w.tensorLeft va vb ub

theorem LiftPrimePow.tensorRight {D : PRAModel} {x : D.V} (A B : TraceOrder 1)
    (hA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid))
    (hB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid))
    (uA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one)) :
    LiftPrimePow D x B (A.tensor B) := fun _ _ hw =>
  ((hw.and hA).and (hB.and uA)).map fun ⟨⟨w, va⟩, vb, ua⟩ => w.tensorRight va vb ua

theorem LiftPrimePow.trans {D : PRAModel} {x : D.V} {A B C : TraceOrder 1}
    (h1 : LiftPrimePow D x A B) (h2 : LiftPrimePow D x B C) :
    LiftPrimePow D x A C := fun p₀ e₀ hw => h2 p₀ e₀ (h1 p₀ e₀ hw)

private theorem chain_exists_frobTower {D : PRAModel} {x : D.V} {M limit : PTm 1}
    (c : Chain D x M limit) :
    ∃ (A : TraceOrder 1) (G : RowGenerator 1),
      Supported (theory D x) (fun Γ => ∀ q, (Γ ⊢[PRAAx] prime q) → TraceOrder.SplitTower Γ q M limit A G) ∧
      (∀ (C : TraceOrder 1) (c_C : PTm 1) {m T : PTm 1},
        LiftPrimePow D x A C →
        orderData C.E C.a C.dim c_C ∈ theory D x →
        prime m ∈ theory D x → lt M m ∈ theory D x →
        PrimeKernel D x (OrderProgram.mk C.E C.a C.dim c_C).enlarged.E C.dim m T →
        (kernelDegree (OrderProgram.mk C.E C.a C.dim c_C).enlarged.E (identityMat C.dim) C.dim T m ≐ m) ∈ theory D x →
        (rem m M ≐ rem one M) ∈ theory D x) := by
  induction c with
  | start t =>
    refine ⟨TraceOrder.seed, TraceOrder.identityGenerator,
      Supported.pure (fun _ _ hq => TraceOrder.SplitTower.start t hq), ?_⟩
    intro _ _ m _ _ _ _ _ _ _
    exact of_derivation .nil ((AnalyticNumberTheory.Euler.rem_one m).eqTrans
      (AnalyticNumberTheory.Euler.rem_one one).eqSymm)
  | @adjoin N t p base e hp small odd ih =>
    obtain ⟨A, G, build, frob⟩ := ih
    let B := TraceOrder.cyclotomic p (pred p) (pw p e)
    let H := (TraceOrder.powerGenerator B).tensor G (pw p e * succ (pred p)) N B.dim A.dim
    have more := (Supported.fact hp).and ((Supported.fact small).and (Supported.fact odd))
    have build' : Supported (theory D x)
        (fun Γ => ∀ q, (Γ ⊢[PRAAx] prime q) → TraceOrder.SplitTower Γ q (pw p (succ e) * N) p (B.tensor A) H) :=
      (build.and more).map fun ⟨tower, pr, lt', gt⟩ q hq => (tower q hq).adjoin e hq pr lt' gt
    have hvalidA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid) :=
      build.map fun tower => (tower two PhiLower.prime_two).split.generator.valid
    have hunitA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one) :=
      build.map fun tower => (tower two PhiLower.prime_two).split.unit
    have hvalidB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid) :=
      (Supported.fact hp).map fun pr =>
        have size := prime_eq_succ_pred pr
        have pos := pw_one_le (le_trans Common.one_le_two pr.andE₁) e
        TraceOrder.cyclotomic_valid pos pr.andE₁ (size.eqTrans (succ_eq_add_one _))
    have hunitB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one) :=
      hvalidB.map fun vb => TraceOrder.standard_unit (A := B) vb.andE₁ rfl
    have hwB : Supported (theory D x) (fun Γ => PrimePowWitness Γ B.E B.dim p e) :=
      ((Supported.fact hp).and (Supported.fact odd)).map fun ⟨pr, gt⟩ =>
        PrimePowWitness.cyclotomic e pr gt
    refine ⟨B.tensor A, H, build', ?_⟩
    intro C c_C m T hlift ordC hm hlt pk hdeg
    have hN_pos : le one N ∈ theory D x := base.positive
    have hpe1_pos : le one (pw p (succ e)) ∈ theory D x := by
      ipra_derive [hp]; exact pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e)
    have hpm : lt p m ∈ theory D x := by
      ipra_derive [hp, hN_pos, hlt]
      have h1 : [prime p, le one N, lt (pw p (succ e) * N) m] ⊢[PRAAx] le p (pw p (succ e)) :=
        le_congr (one_mul p) (pw_succ p e).eqSymm
          (mul_le_mul_right p (pw_one_le (le_trans Common.one_le_two hp.andE₁) e))
      have h2 : [prime p, le one N, lt (pw p (succ e) * N) m] ⊢[PRAAx] le (pw p (succ e)) (pw p (succ e) * N) :=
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
      exact hrm_p.eqTrans (div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hpe1_2)) hpe1_2).andE₂.eqSymm
    have hrm_N := frob C c_C (LiftPrimePow.trans (LiftPrimePow.tensorRight B A hvalidB hvalidA hunitB) hlift)
      ordC hm hNm pk hdeg
    have hcop : (gcd (pw p (succ e)) N ≐ one) ∈ theory D x := by
      obtain ⟨Δ, u, tw, pr, sm⟩ := (build.and ((Supported.fact hp).and (Supported.fact small))).obtain_context
      exact of_derivation u ((tw two PhiLower.prime_two).away.coprime (succ e) pr sm)
    ipra_derive [hcop, hrm_p', hrm_N]
    exact rem_mul_coprime_congr_one hcop hrm_p' hrm_N

/-- Every factored `Conductor D x q` produces a cyclotomic `TraceOrder` of degree `phi q`
with `IndexData`, `orderData`, and unconditional Frobenius splitting `(rem m q ≐ rem one q)`
and `(rem m 4 ≐ one)` at every degree-1 prime kernel over any prime `m > q`. -/
theorem conductor_exists_frobSplitOrder {D : PRAModel} {x : D.V} {q : PTm 1}
    (c : Conductor D x q) :
    ∃ (A : TraceOrder 1),
      Supported (theory D x) (fun Γ => IndexData Γ A one) ∧
      (A.dim ≐ phi q) ∈ theory D x ∧
      le A.dim (phi q) ∈ theory D x ∧
      Supported (theory D x) (fun Γ => NegSquareWitness Γ A.E A.a A.dim one) ∧
      (∀ m T, prime m ∈ theory D x → lt q m ∈ theory D x →
        PrimeKernel D x (OrderProgram.mk A.E A.a A.dim one).enlarged.E A.dim m T →
        (kernelDegree (OrderProgram.mk A.E A.a A.dim one).enlarged.E (identityMat A.dim) A.dim T m ≐ m) ∈ theory D x →
        (rem m q ≐ rem one q) ∈ theory D x ∧ (rem m (two * two) ≐ one) ∈ theory D x) := by
  have h2q : le two q ∈ theory D x := c.two_le
  obtain ⟨a, N, t, chain, lo, eq⟩ := c
  obtain ⟨A, G, build, frob⟩ := chain_exists_frobTower chain
  let B := TraceOrder.binary a
  let AH := B.tensor A
  have more := (Supported.fact lo).and (Supported.fact eq)
  have fullBuild : Supported (theory D x)
      (fun Γ => IndexData Γ AH one ∧ ∀ r, (Γ ⊢[PRAAx] prime r) → TraceOrder.SplitField Γ r q AH _) :=
    (build.and more).map fun ⟨tower, lo', period⟩ =>
      let full (r : PTm 1) (hr : _ ⊢[PRAAx] prime r) :=
        ((tower r hr).finish a hr PhiLower.prime_two lo').congr period
      let f := full two PhiLower.prime_two
      ⟨⟨f.generator.valid, f.field, f.unit, f.entries,
        le_congr (Common.mul_one_right two) (.eqRefl _)
          (Common.mul_le_mul (le_base_pw (Common.one_le_succ a))
            (tower two PhiLower.prime_two).split.generator.valid.andE₁),
        le_refl one⟩, full⟩
  have hidx : Supported (theory D x) (fun Γ => IndexData Γ AH one) := fullBuild.map fun h => h.1
  obtain ⟨Γ₀, u₀, _, mk⟩ := fullBuild.obtain_context
  have f₀ := mk two PhiLower.prime_two
  have hdeg : (AH.dim ≐ phi q) ∈ theory D x := of_derivation u₀ f₀.degree
  have hle : le AH.dim (phi q) ∈ theory D x := of_derivation u₀ f₀.size
  have hvalidA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] A.valid) :=
    build.map fun tower => (tower two PhiLower.prime_two).split.generator.valid
  have hunitA : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect A.a A.dim one) :=
    build.map fun tower => (tower two PhiLower.prime_two).split.unit
  have hvalidB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] B.valid) :=
    Supported.pure fun _ => (TraceOrder.binary_marked a).andE₁
  have hunitB : Supported (theory D x) (fun Γ => Γ ⊢[PRAAx] integerRect B.a B.dim one) :=
    hvalidB.map fun vb => TraceOrder.standard_unit (A := B) vb.andE₁ rfl
  have hneg : Supported (theory D x) (fun Γ => NegSquareWitness Γ AH.E AH.a AH.dim one) :=
    (hvalidB.and (hvalidA.and hunitA)).map fun ⟨vb, va, ua⟩ =>
      (NegSquareWitness.binary a).tensorLeft vb va ua
  have hw2 : Supported (theory D x) (fun Γ => PrimePowWitness Γ AH.E AH.dim two (succ a)) :=
    LiftPrimePow.tensorLeft B A hvalidB hvalidA hunitA two (succ a)
      (Supported.pure fun _ => PrimePowWitness.binary a)
  refine ⟨AH, hidx, hdeg, hle, hneg, ?_⟩
  intro m T hm hqm pk hker
  have ordH := orderData_of_indexData_fs hidx
  have h2m : lt two m ∈ theory D x := by
    ipra_derive [h2q, hqm]; exact lt_of_le_of_lt h2q hqm
  have hrm_2a : (rem m (pw two (succ (succ a))) ≐ one) ∈ theory D x :=
    rem_eq_one_of_primePowWitness (OrderProgram.mk AH.E AH.a AH.dim one) ordH hm pk hker
      (of_derivation .nil PhiLower.prime_two) h2m hw2
  have hrm4 := dvd_four_of_two_succ_succ hrm_2a
  have hNm : lt N m ∈ theory D x := by
    ipra_derive [eq, hqm]
    have h2pos : [pw two (succ (succ a)) * N ≐ q, lt q m] ⊢[PRAAx] le one (pw two (succ (succ a))) :=
      pw_one_le Common.one_le_two (succ (succ a))
    exact lt_of_le_of_lt (le_congr (one_mul N) eq (mul_le_mul_right N h2pos)) hqm
  have hrm_N := frob AH one (LiftPrimePow.tensorRight B A hvalidB hvalidA hunitB) ordH hm hNm pk hker
  have hcop : (gcd (pw two (succ (succ a))) N ≐ one) ∈ theory D x := by
    obtain ⟨Δ, u, tw, lo'⟩ := (build.and (Supported.fact lo)).obtain_context
    exact of_derivation u ((tw two PhiLower.prime_two).away.coprime (succ (succ a)) PhiLower.prime_two lo')
  have hrm_2a' : (rem m (pw two (succ (succ a))) ≐ rem one (pw two (succ (succ a)))) ∈ theory D x := by
    ipra_derive [hrm_2a]
    have h4 : [rem m (pw two (succ (succ a))) ≐ one] ⊢[PRAAx] le two (pw two (succ (succ a))) :=
      le_trans (le_refl two) (le_congr (one_mul two) (pw_succ two (succ a)).eqSymm
        (mul_le_mul_right two (pw_one_le Common.one_le_two (succ a))))
    exact hrm_2a.eqTrans (div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two h4)) h4).andE₂.eqSymm
  have hrm_q : (rem m q ≐ rem one q) ∈ theory D x := by
    ipra_derive [eq, hcop, hrm_2a', hrm_N]
    exact (congrAp2 remF (.eqRefl m) eq.eqSymm).eqTrans
      ((rem_mul_coprime_congr_one hcop hrm_2a' hrm_N).eqTrans (congrAp2 remF (.eqRefl one) eq))
  exact ⟨hrm_q, hrm4⟩

/-- For any order `A_S` carrying a binary factor (for `m ≡ 1 mod 4` and `i² = -1`) and
a quadratic factor (`J² = -d`), every degree-1 prime kernel over prime `m ≥ 2 + d`
splits both `q = 4` and the Legendre symbol `(d/m) = 1`. -/
theorem frob_quadratic_of_binary_and_disc {D : PRAModel} {x : D.V}
    (A_S : TraceOrder 1) (c_S : PTm 1) {a d m T : PTm 1}
    (hidx : Supported (theory D x) (fun Γ => IndexData Γ A_S c_S))
    (hw2 : Supported (theory D x) (fun Γ => PrimePowWitness Γ A_S.E A_S.dim two (succ a)))
    (hwI : Supported (theory D x) (fun Γ => NegSquareWitness Γ A_S.E A_S.a A_S.dim one))
    (hwJ : Supported (theory D x) (fun Γ => NegSquareWitness Γ A_S.E A_S.a A_S.dim d))
    (hd : prime d ∈ theory D x)
    (hodd : (par d ≐ one) ∈ theory D x)
    (hm : prime m ∈ theory D x)
    (hge : le (two + d) m ∈ theory D x)
    (pk : PrimeKernel D x (OrderProgram.mk A_S.E A_S.a A_S.dim c_S).enlarged.E A_S.dim m T)
    (hker : (kernelDegree (OrderProgram.mk A_S.E A_S.a A_S.dim c_S).enlarged.E (identityMat A_S.dim) A_S.dim T m ≐ m) ∈ theory D x) :
    (rem m (two * two) ≐ one) ∈ theory D x ∧ (rb d m ≐ one) ∈ theory D x := by
  have ordS := orderData_of_indexData_fs hidx
  have hdm : lt d m ∈ theory D x := by ipra_derive [hge]; ipra_le! with [hge]
  have h2m : lt two m ∈ theory D x := by ipra_derive [hd, hdm]; exact lt_of_le_of_lt hd.andE₁ hdm
  have hrm_2a := rem_eq_one_of_primePowWitness (OrderProgram.mk A_S.E A_S.a A_S.dim c_S) ordS hm pk hker
    (of_derivation .nil PhiLower.prime_two) h2m hw2
  have hrm4 := dvd_four_of_two_succ_succ hrm_2a
  have hrb_md := rb_one_of_negSquare_pair (OrderProgram.mk A_S.E A_S.a A_S.dim c_S) ordS hm pk hker hwI hwJ
  exact ⟨hrm4, rb_flip_one_of_enlarged_square hd hodd hm hdm hrm4 hrb_md⟩

end ConductorFrob

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
