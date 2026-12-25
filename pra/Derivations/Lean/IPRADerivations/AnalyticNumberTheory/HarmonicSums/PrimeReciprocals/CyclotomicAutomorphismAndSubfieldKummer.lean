import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePeriod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRootReadings
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiFinalRelation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.IntegralCyclePrincipalNormTag

/-! # Cyclotomic Galois automorphisms and ambient-conductor Kummer realization

Constructs the cyclotomic subfield relation and the full Galois automorphism
group `cyclotomicAutomorphism M k` (`σ_k : ζ_M ↦ ζ_M^k` for `gcd k M = 1`)
directly on `baseTable M = (cyclotomicOrder M).E`, eliminating the external
ambient field tuple `(Ω, aΩ, r_a, ζ, Sig)` and all 6 ambient hypotheses
`(fldΩ, hr_a, hφ, hresp, hSig_unit, hSig_ζ)` from the `Conductor.radicalOrder_*`
Kummer realization, unramified Frobenius, `EulerProjection`, and orbit-locking
theorems whenever the radical generator `ω` lies inside any larger factored
cyclotomic conductor `cM : Conductor D x M` with `L ∣ M`:

1. **Section 1 (`CyclotomicStridePowerRelations`)**:
   - `rectKrylov_integer` and `rectKrylov_congr_matEq`.
   - `read_rectKrylov_stride`: reads `rectKrylov (T^s) X m d` along any
     normalized split eigenrow of `T` as `evaluationRow (g^(b * u * s)) d`.
   - `stride_lastPower_of_family`, `Conductor.subfield_lastPower_relation`,
     `automorphism_lastPower_of_family`, and `Conductor.automorphism_lastPower_relation`.
2. **Section 2 (`CyclotomicGaloisAutomorphisms`)**:
   - `cyclotomicAutomorphism M k := rectKrylov (C_M^k) e_M (phi M) (phi M)`.
   - `cyclotomicAutomorphism_integer`, `cyclotomicAutomorphism_unit`.
   - `Conductor.cyclotomicAutomorphism_intertwine`,
     `Conductor.cyclotomicAutomorphism_respects`,
     `Conductor.cyclotomicAutomorphism_power_col`,
     `Conductor.cyclotomicAutomorphism_fixes_primitiveCol`.
3. **Section 3 (`AmbientConductorKummerRadicalOrder`)**:
   - `Conductor.radicalOrder_orderData_of_conductor`
   - `Conductor.radicalOrder_cyclicInclusion_of_conductor`
   - `Conductor.radicalOrder_unramified_joint_frob_and_nthPower_residue_of_conductor`
   - `Conductor.radicalOrder_eulerProjection_modResidue_of_conductor`
   - `Conductor.radicalOrder_unimodular_orbit_locks_modResidue_of_conductor`
   - `Conductor.radicalOrder_coprime_orbit_locks_modResidue_of_conductor`

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
  (baseTable base_generator_integer base_period_of_family base_power base_rows_of_transport
   base_transport_of_family integer_cyclotomic lastPower lastPower_integer lastPower_modAt
   op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalColumnList (integralList)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (power power_intertwine power_zero subst_power)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (power_add power_mul)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion projection)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_identity integer_mul integer_power
   integral_of_integer subst_integerRect wellFormedRect_regRep)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLatticeBox (integer_column)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_of_action matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
   matMul_id_right sameAction subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (differenceHeight exact_of_modAt modAt)
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder evaluationRow)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (RowGenerator SplitField)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalRegularTransport
  (powerTransport_of_generator scaled_identity)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul inRegAlg isCommRatAlg regRep regRep_congr_matEq regRep_stdCol stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primitivePeriod primitive_step_order)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
  (detect_rows normalized read_power splitRows unitAgreement)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction kummerLagrangeInv kummerLagrangeScale lagrangeProd modResidueTag
   powerResidueTag rectKrylov rectKrylov_at rectKrylov_cyclotomic_hbase rectKrylov_intertwine
   rectKrylov_zero regRep_power_unit subst_rectKrylov)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self two_le_phi)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_or_iff of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis.RationalLevelPrefix (nextRow)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one gcd_comm_one)

open private rectKrylovBody rectKrylovBody_at from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclotomicKrylovKummerRealization

private theorem subst_phi_w105 {n m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (phi a) = phi (Syn.subst σ a) := by
  simp [phi, subst_ap2]

private theorem subst_cons_shift_w105 {n : ℕ} (a A : PTm n) :
    Syn.subst (Fin.cons a var) (Syn.shift A) = A := by
  have h : Syn.subst (Fin.cons a var) (Syn.shift A) = Syn.subst var A := by
    simp only [Syn.shift, Syn.subst_subst, Syn.subst_var, Fin.cons_succ]
  rw [h, Syn.subst_id]

private theorem scaleMat_natCode_congr {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n}
    (A r c : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode a) A r c) (scaleMat (natCode b) A r c) r c := by
  have heq := Prf.eqCongr
    (scaleMat (natCode (var 0)) (Syn.shift A) (Syn.shift r) (Syn.shift c))
    (σ := Fin.cons a var) (σ' := Fin.cons b var)
    (fun j => Fin.cases h (fun i => .eqRefl (var i)) j)
  exact matEq_of_eq (by
    simpa only [RationalMatrixScaling.subst_scaleMat, RationalSignedInteger.subst_natCode,
      Syn.subst_var, Fin.cons_zero, subst_cons_shift_w105] using heq)

private theorem power_exp_congr_w105 {n : ℕ} {Γ : List (Fm PTm n)} (A d : PTm n) {a b : PTm n}
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] matEq (power A d a) (power A d b) d d := by
  have heq := Prf.eqCongr
    (power (Syn.shift A) (Syn.shift d) (var 0))
    (σ := Fin.cons a var) (σ' := Fin.cons b var)
    (fun j => Fin.cases h (fun i => .eqRefl (var i)) j)
  exact matEq_of_eq (by
    simpa only [subst_power, Syn.subst_var, Fin.cons_zero,
      subst_cons_shift_w105] using heq)

private theorem gcd_one_of_dvd_coprime {n : ℕ} {Γ : List (Fm PTm n)} {u L M : PTm n}
    (hL : Γ ⊢[PRAAx] le one L) (hLM : Γ ⊢[PRAAx] dvd L M) (huM : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] gcd u L ≐ one := by
  refine .orE (zero_or_succ (gcd u L)) ?_ ?_
  · let Δ := (gcd u L ≐ zero) :: Γ
    have hL_pos : Δ ⊢[PRAAx] L ≐ succ (pred L) := Common.pos_of_one_le hL.wk
    have hL0 : Δ ⊢[PRAAx] L ≐ zero := Gcd.eq_zero_right (a := u) (b := L) Prf.hyp0
    exact .botE _ (succ_ne_zero (hL_pos.eqSymm.eqTrans hL0))
  · let Δ := (gcd u L ≐ succ (pred (gcd u L))) :: Γ
    have hd := gcd_dvd_at (Γ := Δ) (a := u) (b := L) Prf.hyp0
    have hgm : Δ ⊢[PRAAx] dvd (gcd u L) M := dvd_trans_all hd.andE₂ hLM.wk
    have hd1 : Δ ⊢[PRAAx] dvd (gcd u L) one :=
      dvd_congr huM.wk (gcd_greatest_of_dvd hd.andE₁ hgm)
    have hle1 : Δ ⊢[PRAAx] le (gcd u L) one :=
      dvd_le_of_pos hd1 (Common.pos_of_one_le (le_refl one))
    have hge1 : Δ ⊢[PRAAx] le one (gcd u L) :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (by ipra_le!)
    exact le_antisymm hle1 hge1

private theorem coprime_mul_left_w105 {n : ℕ} {Γ : List (Fm PTm n)} {u k M : PTm n}
    (hu : Γ ⊢[PRAAx] gcd u M ≐ one) (hk : Γ ⊢[PRAAx] gcd k M ≐ one) :
    Γ ⊢[PRAAx] gcd (u * k) M ≐ one :=
  (Gcd.gcd_mul_of_coprime k hu).eqTrans hk

private theorem power_period_mul {n : ℕ} {Γ : List (Fm PTm n)} {A d K : PTm n} (q : PTm n)
    (hper : Γ ⊢[PRAAx] matEq (power A d K) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (power A d (K * q)) (identityMat d) d d := by
  have h1 : Γ ⊢[PRAAx] matEq (power (power A d K) d q) (identityMat d) d d := by
    refine matEq_trans (power_congr_matEq q hper) ?_
    ipra_binduct q using [subst_matEq, subst_power, subst_identityMat]
    · exact matEq_of_eq (power_zero (identityMat d) d)
    · ipra_step [ih] using [subst_matEq, subst_power, subst_identityMat]
      ipra_scope j sh Δ
      exact matEq_trans (matEq_of_eq (RationalCyclicAction.power_succ (identityMat (sh d)) (sh d) j))
        (matEq_trans (matMul_id_left (power (identityMat (sh d)) (sh d) j) (sh d) (sh d)) ih)
  exact matEq_trans (power_exp_congr_w105 A d (mul_comm K q))
    (matEq_trans (matEq_symm (power_mul A d K q)) h1)

-- ============================================================================
-- Section 1: Stride and Galois power relations on `baseTable M`
-- ============================================================================

section CyclotomicStridePowerRelations

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `rectKrylov T X r h` is an integer matrix whenever `T` and `X` are. -/
theorem rectKrylov_integer {T X r h : PTm n}
    (iT : Γ ⊢[PRAAx] integerRect T r r)
    (iX : Γ ⊢[PRAAx] integerRect X r one) :
    Γ ⊢[PRAAx] integerRect (rectKrylov T X r h) r h := by
  unfold rectKrylov
  apply RationalColumnList.integral
  unfold integralList
  ipra_enter [hj] with [iT, iX] using
    [subst_integerRect, subst_pairT]
  ipra_scope j sh Δ
  have hcol : Δ ⊢[PRAAx] integerRect (matMul (power (sh T) (sh r) j) (sh X) (sh r) (sh r) one)
      (sh r) one := integer_mul (integer_power j iT) iX
  have heq : Δ ⊢[PRAAx] inst2 rectKrylovBody j (pairT (pairT (sh T) (sh X)) (sh r)) ≐
      matMul (power (sh T) (sh r) j) (sh X) (sh r) (sh r) one :=
    rectKrylovBody_at (sh T) (sh X) (sh r) j
  ipra_rw [heq] using [subst_integerRect]
  exact hcol

/-- `rectKrylov T X r h` respects `matEq` in both `T` and `X`. -/
theorem rectKrylov_congr_matEq {T₁ T₂ X₁ X₂ r h : PTm n}
    (hT : Γ ⊢[PRAAx] matEq T₁ T₂ r r)
    (hX : Γ ⊢[PRAAx] matEq X₁ X₂ r one) :
    Γ ⊢[PRAAx] matEq (rectKrylov T₁ X₁ r h) (rectKrylov T₂ X₂ r h) r h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hj] with [hT, hX] using
    [subst_matEq, subst_matMul, subst_rectKrylov, subst_stdCol]
  ipra_scope j sh Δ
  exact matEq_trans (rectKrylov_at (sh T₁) (sh X₁) hj)
    (matEq_trans
      (matEq_trans
        (matMul_congr_left (sh X₁) (sh r) (sh r) one (power_congr_matEq j hT))
        (matMul_congr_right (power (sh T₂) (sh r) j) (sh r) (sh r) one hX))
      (matEq_symm (rectKrylov_at (sh T₂) (sh X₂) hj)))

/-- Reading `rectKrylov (T^s) X m d` along any normalized split eigenrow of `T`
gives `evaluationRow (g^(b * u * s)) d` modulo `q`. -/
theorem read_rectKrylov_stride {q b M T X m H u s d : PTm n}
    (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect q T m m)
    (hx : Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q b M T m H)
    (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hu : Γ ⊢[PRAAx] lt u M)
    (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] modAt q one
      (matMul (nextRow H u m) (rectKrylov (power T m s) X m d) one m d)
      (evaluationRow (pw (ModularArithmetic.primitiveSeed q) ((b * u) * s)) d) one d := by
  apply RationalMatrixValuation.of_columns hq
  unfold RationalMatrixValuation.onColumns
  ipra_enter [hj] with [hq, ht, hx, rows, norm, hu, unit] using
    [Fermat.subst_prime, RationalMatrixAlgebra.subst_integralRect,
     ModularArithmetic.Jacobi.subst_splitRows, ModularArithmetic.Jacobi.subst_normalized,
     ↓Gcd.subst_gcd, RationalMatrixValuation.subst_modAt, subst_matMul,
     RationalLevelPrefix.subst_nextRow, subst_rectKrylov, subst_power, subst_stdCol,
     RationalMetricGraph.subst_evaluationRow, ModularArithmetic.subst_primitiveSeed,
     pw, subst_ap2]
  ipra_scope j sh Δ
  have hcol : Δ ⊢[PRAAx] matEq
      (matMul (matMul (nextRow (sh H) (sh u) (sh m))
          (rectKrylov (power (sh T) (sh m) (sh s)) (sh X) (sh m) (sh d)) one (sh m) (sh d))
        (stdCol (sh d) j) one (sh d) one)
      (matMul (nextRow (sh H) (sh u) (sh m))
        (matMul (power (sh T) (sh m) (j * sh s)) (sh X) (sh m) (sh m) one) one (sh m) one)
      one one :=
    matEq_trans
      (matMul_assoc (nextRow (sh H) (sh u) (sh m))
        (rectKrylov (power (sh T) (sh m) (sh s)) (sh X) (sh m) (sh d))
        (stdCol (sh d) j) one (sh m) (sh d) one)
      (matMul_congr_right (nextRow (sh H) (sh u) (sh m)) one (sh m) one
        (matEq_trans (rectKrylov_at (power (sh T) (sh m) (sh s)) (sh X) hj)
          (matMul_congr_left (sh X) (sh m) (sh m) one (power_mul (sh T) (sh m) (sh s) j))))
  have hpw_eq : Δ ⊢[PRAAx]
      pw (pw (ModularArithmetic.primitiveSeed (sh q)) (sh b * sh u)) (j * sh s) ≐
      pw (pw (ModularArithmetic.primitiveSeed (sh q)) ((sh b * sh u) * sh s)) j := by
    have h1 := pw_pow (Γ := Δ) (ModularArithmetic.primitiveSeed (sh q)) (sh b * sh u) (j * sh s)
    have h2 := pw_pow (Γ := Δ) (ModularArithmetic.primitiveSeed (sh q)) ((sh b * sh u) * sh s) j
    have hm : Δ ⊢[PRAAx] (sh b * sh u) * (j * sh s) ≐ ((sh b * sh u) * sh s) * j := by ipra_ring
    exact h1.eqTrans ((congrAp2 powF hm (.eqRefl _)).eqTrans h2.eqSymm)
  have hscale_eq : Δ ⊢[PRAAx] matEq
      (scaleMat (natCode (pw (pw (ModularArithmetic.primitiveSeed (sh q)) (sh b * sh u)) (j * sh s)))
        (identityMat one) one one)
      (matMul (evaluationRow (pw (ModularArithmetic.primitiveSeed (sh q)) ((sh b * sh u) * sh s)) (sh d))
        (stdCol (sh d) j) one (sh d) one) one one :=
    matEq_trans
      (scaleMat_natCode_congr (identityMat one) one one hpw_eq)
      (matEq_symm (RationalMetricGraph.evaluation_column
        (pw (ModularArithmetic.primitiveSeed (sh q)) ((sh b * sh u) * sh s)) hj))
  exact RationalMatrixValuation.transAt hq (RationalMatrixValuation.eqAt hq hcol)
    (RationalMatrixValuation.transAt hq (read_power (j * sh s) hq ht hx rows norm hu unit)
      (RationalMatrixValuation.eqAt hq hscale_eq))

private theorem stride_unitAgreement_of_rows {M s q b R CM eM dM dL lw : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hb : Γ ⊢[PRAAx] le one b)
    (level : Γ ⊢[PRAAx] pred q ≐ b * M) (nd : Γ ⊢[PRAAx] neg (dvd q M))
    (iC : Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect q CM dM dM)
    (ie : Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect q eM dM one)
    (iw : Γ ⊢[PRAAx] RationalMatrixAlgebra.integralRect q lw dL one)
    (rows : Γ ⊢[PRAAx] splitRows q b M CM dM R ⋏ normalized q M R eM dM)
    (hunit_case : ∀ {Δ : List (Fm PTm (n + 1))} {q' b' u : PTm (n + 1)},
      (∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] Fm.shift φ)) →
      (Δ ⊢[PRAAx] prime q') → (Δ ⊢[PRAAx] le one b') → (Δ ⊢[PRAAx] pred q' ≐ b' * Syn.shift M) →
      (Δ ⊢[PRAAx] neg (dvd q' (Syn.shift M))) → (Δ ⊢[PRAAx] lt u (Syn.shift M)) → (Δ ⊢[PRAAx] gcd u (Syn.shift M) ≐ one) →
      (Δ ⊢[PRAAx] modAt q' one
        (matMul (evaluationRow (pw (ModularArithmetic.primitiveSeed q') ((b' * u) * Syn.shift s)) (Syn.shift dL))
          (Syn.shift lw) one (Syn.shift dL) one)
        (scaleMat (natCode (pw (pw (ModularArithmetic.primitiveSeed q') ((b' * u) * Syn.shift s)) (Syn.shift dL)))
          (identityMat one) one one) one one)) :
    Γ ⊢[PRAAx] unitAgreement q M R
      (matMul (power (power CM dM s) dM dL) eM dM dM one)
      (matMul (rectKrylov (power CM dM s) eM dM dL) lw dM dL one) dM one := by
  unfold unitAgreement
  ipra_enter [hu, unit] with [hq, hb, level, nd, iC, ie, iw, rows] using
    [Fermat.subst_prime, ↓Gcd.subst_gcd, RationalMatrixValuation.subst_modAt,
     RationalMatrixAlgebra.subst_integralRect, ModularArithmetic.Jacobi.subst_splitRows,
     ModularArithmetic.Jacobi.subst_normalized,
     subst_matMul, RationalLevelPrefix.subst_nextRow, subst_power, subst_rectKrylov,
     subst_identityMat]
  ipra_scope u sh Δ
  have hL_rd : Δ ⊢[PRAAx] modAt (sh q) one
      (matMul (nextRow (sh R) u (sh dM))
        (matMul (power (power (sh CM) (sh dM) (sh s)) (sh dM) (sh dL)) (sh eM) (sh dM) (sh dM) one)
        one (sh dM) one)
      (scaleMat (natCode (pw (pw (ModularArithmetic.primitiveSeed (sh q)) ((sh b * u) * sh s)) (sh dL)))
        (identityMat one) one one) one one := by
    have hpm : Δ ⊢[PRAAx] matEq
        (matMul (power (power (sh CM) (sh dM) (sh s)) (sh dM) (sh dL)) (sh eM) (sh dM) (sh dM) one)
        (matMul (power (sh CM) (sh dM) (sh dL * sh s)) (sh eM) (sh dM) (sh dM) one)
        (sh dM) one :=
      matMul_congr_left (sh eM) (sh dM) (sh dM) one
        (power_mul (sh CM) (sh dM) (sh s) (sh dL))
    have hpw_eq : Δ ⊢[PRAAx]
        pw (pw (ModularArithmetic.primitiveSeed (sh q)) (sh b * u)) (sh dL * sh s) ≐
        pw (pw (ModularArithmetic.primitiveSeed (sh q)) ((sh b * u) * sh s)) (sh dL) := by
      have h1 := pw_pow (Γ := Δ) (ModularArithmetic.primitiveSeed (sh q)) (sh b * u) (sh dL * sh s)
      have h2 := pw_pow (Γ := Δ) (ModularArithmetic.primitiveSeed (sh q)) ((sh b * u) * sh s) (sh dL)
      have hm : Δ ⊢[PRAAx] (sh b * u) * (sh dL * sh s) ≐ ((sh b * u) * sh s) * sh dL := by
        ipra_ring
      exact h1.eqTrans ((congrAp2 powF hm (.eqRefl _)).eqTrans h2.eqSymm)
    have hsc := scaleMat_natCode_congr (identityMat one) one one hpw_eq
    exact RationalMatrixValuation.transAt hq
      (RationalMatrixValuation.eqAt hq (matMul_congr_right _ one (sh dM) one hpm))
      (RationalMatrixValuation.transAt hq
        (read_power (sh dL * sh s) hq iC ie rows.andE₁ rows.andE₂ hu unit)
        (RationalMatrixValuation.eqAt hq hsc))
  have hR_rd : Δ ⊢[PRAAx] modAt (sh q) one
      (matMul (nextRow (sh R) u (sh dM))
        (matMul (rectKrylov (power (sh CM) (sh dM) (sh s)) (sh eM) (sh dM) (sh dL))
          (sh lw) (sh dM) (sh dL) one)
        one (sh dM) one)
      (scaleMat (natCode (pw (pw (ModularArithmetic.primitiveSeed (sh q)) ((sh b * u) * sh s)) (sh dL)))
        (identityMat one) one one) one one := by
    have hassoc := matMul_assoc (Γ := Δ) (nextRow (sh R) u (sh dM))
      (rectKrylov (power (sh CM) (sh dM) (sh s)) (sh eM) (sh dM) (sh dL))
      (sh lw) one (sh dM) (sh dL) one
    have hrr := read_rectKrylov_stride (T := sh CM) (X := sh eM) (m := sh dM)
      (H := sh R) (u := u) (s := sh s) (d := sh dL)
      hq iC ie rows.andE₁ rows.andE₂ hu unit
    exact RationalMatrixValuation.transAt hq (RationalMatrixValuation.eqAt hq (matEq_symm hassoc))
      (RationalMatrixValuation.transAt hq
        (RationalMatrixValuation.rightAt hq hrr iw)
        (hunit_case (fun h => by exact h.shift.wk.wk) hq hb level nd hu unit))
  exact RationalMatrixValuation.transAt hq hL_rd (RationalMatrixValuation.symmAt hq hR_rd)

/-- Shared `SplittingPrime` + `detect_rows` engine proving the last-power relation
for `(C_M^s)` against `lastPower L` under the implication `lt one (phi L) ⟶ ...`,
keeping `family` and `splitting_prime` in the outer context `Γ`. -/
private theorem stride_lastPower_core_imp {M L s : PTm n}
    {A : TraceOrder n} {G : RowGenerator n}
    (hdM : Γ ⊢[PRAAx] lt one (phi M))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G)
    (hunit_case : ∀ {Δ : List (Fm PTm (n + 1))} {q b u : PTm (n + 1)},
      (∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] Fm.shift φ)) →
      (Δ ⊢[PRAAx] lt one (phi (Syn.shift L))) →
      (Δ ⊢[PRAAx] prime q) → (Δ ⊢[PRAAx] le one b) → (Δ ⊢[PRAAx] pred q ≐ b * Syn.shift M) →
      (Δ ⊢[PRAAx] neg (dvd q (Syn.shift M))) → (Δ ⊢[PRAAx] lt u (Syn.shift M)) → (Δ ⊢[PRAAx] gcd u (Syn.shift M) ≐ one) →
      (Δ ⊢[PRAAx] modAt q one
        (matMul (evaluationRow (pw (ModularArithmetic.primitiveSeed q) ((b * u) * Syn.shift s)) (phi (Syn.shift L)))
          (lastPower (Syn.shift L)) one (phi (Syn.shift L)) one)
        (scaleMat (natCode (pw (pw (ModularArithmetic.primitiveSeed q) ((b * u) * Syn.shift s)) (phi (Syn.shift L))))
          (identityMat one) one one) one one)) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    let T := power C_M (phi M) s
    Γ ⊢[PRAAx] lt one (phi L) ⟶ matEq
      (matMul (power T (phi M) (phi L)) e_M (phi M) (phi M) one)
      (matMul (rectKrylov T e_M (phi M) (phi L)) (lastPower L) (phi M) (phi L) one)
      (phi M) one := by
  intro C_M e_M T
  have hM : Γ ⊢[PRAAx] le one M := (family two PhiLower.prime_two).positive
  let lhs := matMul (power T (phi M) (phi L)) e_M (phi M) (phi M) one
  let rhs := matMul (rectKrylov T e_M (phi M) (phi L)) (lastPower L) (phi M) (phi L) one
  have sel := Ramanujan.PowerTest.splitting_prime (differenceHeight lhs rhs (phi M) one) hM
  ipra_rcases sel as ⟨hq, large, hb, level, nd⟩
  have rows := base_rows_of_transport hq hb level (family _ hq) (base_transport_of_family hdM family)
  have iC_int : Γ ⊢[PRAAx] integerRect C_M (phi M) (phi M) := base_generator_integer hM hdM
  have ie_int : Γ ⊢[PRAAx] integerRect e_M (phi M) one :=
    integer_column (integer_identity (phi M)) (phi_positive hM)
  have iT_int : Γ ⊢[PRAAx] integerRect T (phi M) (phi M) := integer_power s iC_int
  refine .impI ?_
  let Δ₀ := lt one (phi L) :: Γ
  have hdL : Δ₀ ⊢[PRAAx] lt one (phi L) := Prf.hyp0
  have hL : Δ₀ ⊢[PRAAx] le one L :=
    le_trans Common.one_le_two (le_trans hdL (phi_le_self L))
  have iw_int : Δ₀ ⊢[PRAAx] integerRect (lastPower L) (phi L) one :=
    lastPower_integer hL hdL
  have hq' : Δ₀ ⊢[PRAAx] prime _ := hq.wk
  have iC := integral_of_integer hq' iC_int.wk
  have ie := integral_of_integer hq' ie_int.wk
  have iT := integral_of_integer hq' iT_int.wk
  have iw := integral_of_integer hq' iw_int
  have ia := RationalMatrixAlgebra.integralRect_matMul _ _ _ _ _ _ hq'
    (RationalCyclicAction.power_integral _ _ _ (phi L) hq' iT) ie
  have ib := RationalMatrixAlgebra.integralRect_matMul _ _ _ _ _ _ hq'
    (integral_of_integer hq' (rectKrylov_integer iT_int.wk ie_int.wk)) iw
  have hagree := stride_unitAgreement_of_rows hq' hb.wk level.wk nd.wk iC ie iw rows.wk
    (fun hlift hq'' hb'' lev'' nd'' hu'' unit'' => by
      have hdL' := hlift hdL
      simp only [Fm.shift, subst_lt, subst_phi_w105, InductTactics.subst_one] at hdL'
      have hu0 := hunit_case (fun h => hlift h.wk) hdL' hq'' hb'' lev'' nd'' hu'' unit''
      simpa only [Syn.shift, subst_phi_w105, CyclotomicPowerColumn.subst_lastPower] using hu0)
  exact exact_of_modAt hq' large.wk
    (detect_rows hq' hb.wk level.wk (le_refl (phi M)) iC_int.wk ie rows.wk.andE₁ rows.wk.andE₂ ia ib hagree)

private theorem stride_lastPower_core {M L s : PTm n}
    {A : TraceOrder n} {G : RowGenerator n}
    (hdM : Γ ⊢[PRAAx] lt one (phi M))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G)
    (hdL : Γ ⊢[PRAAx] lt one (phi L))
    (hunit_case : ∀ {Δ : List (Fm PTm (n + 1))} {q b u : PTm (n + 1)},
      (∀ {φ : Fm PTm n}, (Γ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] Fm.shift φ)) →
      (Δ ⊢[PRAAx] prime q) → (Δ ⊢[PRAAx] le one b) → (Δ ⊢[PRAAx] pred q ≐ b * Syn.shift M) →
      (Δ ⊢[PRAAx] neg (dvd q (Syn.shift M))) → (Δ ⊢[PRAAx] lt u (Syn.shift M)) → (Δ ⊢[PRAAx] gcd u (Syn.shift M) ≐ one) →
      (Δ ⊢[PRAAx] modAt q one
        (matMul (evaluationRow (pw (ModularArithmetic.primitiveSeed q) ((b * u) * Syn.shift s)) (phi (Syn.shift L)))
          (lastPower (Syn.shift L)) one (phi (Syn.shift L)) one)
        (scaleMat (natCode (pw (pw (ModularArithmetic.primitiveSeed q) ((b * u) * Syn.shift s)) (phi (Syn.shift L))))
          (identityMat one) one one) one one)) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    let T := power C_M (phi M) s
    Γ ⊢[PRAAx] matEq
      (matMul (power T (phi M) (phi L)) e_M (phi M) (phi M) one)
      (matMul (rectKrylov T e_M (phi M) (phi L)) (lastPower L) (phi M) (phi L) one)
      (phi M) one :=
  (stride_lastPower_core_imp hdM family (fun hlift _hdL' => hunit_case hlift)).impE hdL

/-- Subfield cyclotomic last-power relation (implication form) inside any uniform
splitting-field family over `M` whenever `s * L ≐ M` (`1 ≤ s`). -/
theorem subfield_lastPower_imp_of_family {M L s : PTm n}
    {A : TraceOrder n} {G : RowGenerator n}
    (hdM : Γ ⊢[PRAAx] lt one (phi M))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G)
    (hs : Γ ⊢[PRAAx] le one s)
    (hML : Γ ⊢[PRAAx] s * L ≐ M) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    let T := power C_M (phi M) s
    Γ ⊢[PRAAx] lt one (phi L) ⟶ matEq
      (matMul (power T (phi M) (phi L)) e_M (phi M) (phi M) one)
      (matMul (rectKrylov T e_M (phi M) (phi L)) (lastPower L) (phi M) (phi L) one)
      (phi M) one := by
  refine stride_lastPower_core_imp hdM family ?_
  intro Δ q b u hlift hdL' hq hb level nd hu unit
  have hML' : Δ ⊢[PRAAx] Syn.shift s * Syn.shift L ≐ Syn.shift M := by
    simpa only [Fm.shift, Fm.subst_eq, PTm.subst_mul, Syn.shift] using hlift hML
  have hs' : Δ ⊢[PRAAx] le one (Syn.shift s) := by
    simpa only [Fm.shift, subst_le, InductTactics.subst_one, Syn.shift] using hlift hs
  have hL' : Δ ⊢[PRAAx] le one (Syn.shift L) :=
    le_trans Common.one_le_two (le_trans hdL' (phi_le_self (Syn.shift L)))
  have hbs : Δ ⊢[PRAAx] le one (b * Syn.shift s) := Common.one_le_mul b (Syn.shift s) hb hs'
  have hlevL : Δ ⊢[PRAAx] pred q ≐ (b * Syn.shift s) * Syn.shift L :=
    level.eqTrans ((congrMul (.eqRefl b) hML'.eqSymm).eqTrans (mul_assoc b (Syn.shift s) (Syn.shift L)).eqSymm)
  have hLM : Δ ⊢[PRAAx] dvd (Syn.shift L) (Syn.shift M) :=
    dvd_congr hML' (dvd_of_multiple (mul_comm (Syn.shift s) (Syn.shift L)))
  have ndL : Δ ⊢[PRAAx] neg (dvd q (Syn.shift L)) :=
    .impI (nd.wk.impE (dvd_trans_all Prf.hyp0 hLM.wk))
  have huL : Δ ⊢[PRAAx] gcd u (Syn.shift L) ≐ one := gcd_one_of_dvd_coprime hL' hLM unit
  have hcomm_eq : Δ ⊢[PRAAx] (b * u) * Syn.shift s ≐ (b * Syn.shift s) * u := by ipra_ring
  have hper := primitive_step_order hq hbs hlevL huL
  have hmod := lastPower_modAt hq ndL hdL' hper
  ipra_rw [← hcomm_eq] at hmod using
    [RationalMatrixValuation.subst_modAt, subst_matMul,
     RationalMetricGraph.subst_evaluationRow, CyclotomicPowerColumn.subst_lastPower,
     RationalMatrixScaling.subst_scaleMat, RationalSignedInteger.subst_natCode,
     subst_identityMat, pw, subst_ap2, ModularArithmetic.subst_primitiveSeed]
  exact hmod

/-- Subfield cyclotomic last-power relation inside any uniform splitting-field family
over `M` whenever `s * L ≐ M` (`1 ≤ s`). -/
theorem subfield_lastPower_of_family {M L s : PTm n}
    {A : TraceOrder n} {G : RowGenerator n}
    (hdM : Γ ⊢[PRAAx] lt one (phi M))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G)
    (hdL : Γ ⊢[PRAAx] lt one (phi L))
    (hs : Γ ⊢[PRAAx] le one s)
    (hML : Γ ⊢[PRAAx] s * L ≐ M) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    let T := power C_M (phi M) s
    Γ ⊢[PRAAx] matEq
      (matMul (power T (phi M) (phi L)) e_M (phi M) (phi M) one)
      (matMul (rectKrylov T e_M (phi M) (phi L)) (lastPower L) (phi M) (phi L) one)
      (phi M) one :=
  (subfield_lastPower_imp_of_family hdM family hs hML).impE hdL

/-- Subfield cyclotomic last-power relation inside any larger factored conductor
`cM : Conductor D x M` with `L ∣ M` and `M ≥ 3`, discharging `hφ` directly
for `Ω := (cyclotomicOrder M).E` and `ζ := primitiveCol M L`. -/
theorem Conductor.subfield_lastPower_relation {D : PRAModel} {x : D.V} {M L : PTm 1}
    (cM : Conductor D x M)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x) :
    (lt one (phi L) ⟶
      matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) (primitiveCol M L)) (phi M) (phi L))
          (cyclotomicOrder M).e (phi M) (phi M) one)
        (matMul (rectKrylov (regRep (cyclotomicOrder M).E (phi M) (primitiveCol M L))
            (cyclotomicOrder M).e (phi M) (phi L))
          (lastPower L) (phi M) (phi L) one)
        (phi M) one) ∈ theory D x := by
  obtain ⟨A, G, build⟩ := cM.split_field
  obtain ⟨Γ, uses, ⟨⟨_, family⟩, hM3'⟩, hdvdL'⟩ :=
    ((build.and (Supported.fact hM3)).and (Supported.fact hdvdL)).obtain_context
  refine of_derivation uses ?_
  have hdM : Γ ⊢[PRAAx] lt one (phi M) := two_le_phi hM3'
  have hM : Γ ⊢[PRAAx] le one M :=
    le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hM3'
  have hfac : Γ ⊢[PRAAx] M ≐ L * quo M L := factor_of_dvd hdvdL'
  have hML : Γ ⊢[PRAAx] quo M L * L ≐ M :=
    (mul_comm (quo M L) L).eqTrans hfac.eqSymm
  have hs : Γ ⊢[PRAAx] le one (quo M L) :=
    OrderTactics.one_le_of_mul_right (le_congr (.eqRefl one) hfac hM)
  have hraw := subfield_lastPower_imp_of_family hdM (fun q hq => family q hq) hs hML
  refine .impI ?_
  have heq_p : (lt one (phi L) :: Γ) ⊢[PRAAx] matEq
      (regRep (cyclotomicOrder M).E (phi M) (primitiveCol M L))
      (power (entry (baseTable M) one) (phi M) (quo M L)) (phi M) (phi M) :=
    regRep_primitiveCol hM3'.wk
  have hl := matMul_congr_left (cyclotomicOrder M).e (phi M) (phi M) one
    (power_congr_matEq (phi L) heq_p)
  have hr := matMul_congr_left (lastPower L) (phi M) (phi L) one
    (rectKrylov_congr_matEq heq_p (matEq_refl (cyclotomicOrder M).e (phi M) one))
  exact matEq_trans hl (matEq_trans (hraw.wk.impE Prf.hyp0) (matEq_symm hr))

/-- Galois power relation `(C_M^k)^(phi M) · e_M ≈ rectKrylov (C_M^k) e_M · lastPower M`
for any `k` with `gcd k M ≐ one` inside a uniform splitting-field family over `M`. -/
theorem automorphism_lastPower_of_family {M k : PTm n}
    {A : TraceOrder n} {G : RowGenerator n}
    (hdM : Γ ⊢[PRAAx] lt one (phi M))
    (family : ∀ q, (Γ ⊢[PRAAx] prime q) → SplitField Γ q M A G)
    (hk : Γ ⊢[PRAAx] gcd k M ≐ one) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    let T := power C_M (phi M) k
    Γ ⊢[PRAAx] matEq
      (matMul (power T (phi M) (phi M)) e_M (phi M) (phi M) one)
      (matMul (rectKrylov T e_M (phi M) (phi M)) (lastPower M) (phi M) (phi M) one)
      (phi M) one := by
  refine stride_lastPower_core hdM family hdM ?_
  intro Δ q b u hlift hq hb level nd _hu unit
  have hk' : Δ ⊢[PRAAx] gcd (Syn.shift k) (Syn.shift M) ≐ one := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, Gcd.subst_gcd, InductTactics.subst_one] using hlift hk
  have hdM' : Δ ⊢[PRAAx] lt one (phi (Syn.shift M)) := by
    simpa only [Fm.shift, subst_lt, Syn.shift, subst_phi_w105, InductTactics.subst_one] using hlift hdM
  have huk : Δ ⊢[PRAAx] gcd (u * Syn.shift k) (Syn.shift M) ≐ one := coprime_mul_left_w105 unit hk'
  have hper := primitive_step_order hq hb level huk
  have hmod := lastPower_modAt hq nd hdM' hper
  have hass : Δ ⊢[PRAAx] (b * u) * Syn.shift k ≐ b * (u * Syn.shift k) := by ipra_ring
  ipra_rw [← hass] at hmod using
    [RationalMatrixValuation.subst_modAt, subst_matMul,
     RationalMetricGraph.subst_evaluationRow, CyclotomicPowerColumn.subst_lastPower,
     RationalMatrixScaling.subst_scaleMat, RationalSignedInteger.subst_natCode, subst_identityMat, pw, subst_ap2,
     ModularArithmetic.subst_primitiveSeed]
  exact hmod

/-- Galois power relation on `(cyclotomicOrder M).E` for any `Conductor D x M`
(`M ≥ 3`) and `gcd k M ≐ one`. -/
theorem Conductor.automorphism_lastPower_relation {D : PRAModel} {x : D.V} {M k : PTm 1}
    (cM : Conductor D x M)
    (hM3 : le (succ two) M ∈ theory D x)
    (hk : (gcd k M ≐ one) ∈ theory D x) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    let T := power C_M (phi M) k
    matEq
      (matMul (power T (phi M) (phi M)) e_M (phi M) (phi M) one)
      (matMul (rectKrylov T e_M (phi M) (phi M)) (lastPower M) (phi M) (phi M) one)
      (phi M) one ∈ theory D x := by
  obtain ⟨A, G, build⟩ := cM.split_field
  obtain ⟨Γ, uses, ⟨⟨_, family⟩, hM3'⟩, hk'⟩ :=
    ((build.and (Supported.fact hM3)).and (Supported.fact hk)).obtain_context
  refine of_derivation uses ?_
  have hdM := two_le_phi hM3'
  exact automorphism_lastPower_of_family hdM (fun q hq => family q hq) hk'

end CyclotomicStridePowerRelations

-- ============================================================================
-- Section 2: Cyclotomic Galois automorphisms `σ_k : ζ_M ↦ ζ_M^k`
-- ============================================================================

section CyclotomicGaloisAutomorphisms

/-- The matrix of the cyclotomic Galois automorphism `σ_k : ζ_M ↦ ζ_M^k` on the
power basis of `baseTable M = ℚ(ζ_M)`. -/
def cyclotomicAutomorphism {n : ℕ} (M k : PTm n) : PTm n :=
  rectKrylov (power (entry (baseTable M) one) (phi M) k) (stdCol (phi M) zero) (phi M) (phi M)

ipra_subst cyclotomicAutomorphism
  [subst_rectKrylov, subst_power, subst_entry, CyclotomicPowerColumn.subst_baseTable,
   subst_stdCol, subst_phi_w105, PTm.subst_zero, InductTactics.subst_one]

/-- `cyclotomicAutomorphism M k` has integer entries for every `M ≥ 3`. -/
theorem cyclotomicAutomorphism_integer {n : ℕ} {Γ : List (Fm PTm n)} {M k : PTm n}
    (hM3 : Γ ⊢[PRAAx] le (succ two) M) :
    Γ ⊢[PRAAx] integerRect (cyclotomicAutomorphism M k) (phi M) (phi M) := by
  have hM : Γ ⊢[PRAAx] le one M := le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hM3
  have hdM : Γ ⊢[PRAAx] lt one (phi M) := two_le_phi hM3
  exact rectKrylov_integer
    (integer_power k (base_generator_integer hM hdM))
    (integer_column (integer_identity (phi M)) (phi_positive hM))

/-- `cyclotomicAutomorphism M k` fixes the unit `stdCol (phi M) zero`. -/
theorem cyclotomicAutomorphism_unit {n : ℕ} {Γ : List (Fm PTm n)} {M k : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] matEq
      (matMul (cyclotomicAutomorphism M k) (stdCol (phi M) zero) (phi M) (phi M) one)
      (stdCol (phi M) zero) (phi M) one :=
  rectKrylov_zero _ _ (phi_positive hM)

/-- Intertwining `C_M^k · σ_k ≈ σ_k · C_M` for every `gcd k M ≐ one`. -/
theorem Conductor.cyclotomicAutomorphism_intertwine {D : PRAModel} {x : D.V} {M k : PTm 1}
    (cM : Conductor D x M)
    (hM3 : le (succ two) M ∈ theory D x)
    (hk : (gcd k M ≐ one) ∈ theory D x) :
    matEq
      (matMul (power (entry (baseTable M) one) (phi M) k)
        (cyclotomicAutomorphism M k) (phi M) (phi M) (phi M))
      (matMul (cyclotomicAutomorphism M k)
        (entry (baseTable M) one) (phi M) (phi M) (phi M))
      (phi M) (phi M) ∈ theory D x := by
  have hrel := cM.automorphism_lastPower_relation hM3 hk
  ipra_derive [hM3, hrel]
  have hM : _ ⊢[PRAAx] le one M := le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hM3
  exact rectKrylov_intertwine (base_power hM) hrel

private theorem subst_inst_up_shift_w105 {n : ℕ} (j : PTm (n + 1)) (t : PTm n) :
    Syn.subst (Syn.inst j) (Syn.subst (Syn.up (fun i => var i.succ))
      (Syn.subst (fun i => var i.succ) t)) =
      Syn.subst (fun i => var i.succ) t := by
  rw [Syn.subst_subst, Syn.subst_subst]
  exact congrArg (fun σ => Syn.subst σ t) (funext fun _ => rfl)

private theorem cyclotomicAutomorphism_respects_ctx {n : ℕ} {Γ : List (Fm PTm n)} {M k : PTm n}
    (commM : Γ ⊢[PRAAx] isCommRatAlg (baseTable M) (stdCol (phi M) zero) (phi M))
    (hM3 : Γ ⊢[PRAAx] le (succ two) M)
    (hrel : Γ ⊢[PRAAx]
      matEq (matMul (power (power (entry (baseTable M) one) (phi M) k) (phi M) (phi M))
          (stdCol (phi M) zero) (phi M) (phi M) one)
        (matMul (rectKrylov (power (entry (baseTable M) one) (phi M) k)
            (stdCol (phi M) zero) (phi M) (phi M)) (lastPower M) (phi M) (phi M) one)
        (phi M) one) :
    Γ ⊢[PRAAx] respects (baseTable M) (cyclotomicAutomorphism M k) (phi M) := by
  have hM : Γ ⊢[PRAAx] le one M := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (succ two)) hM3
  have hdM : Γ ⊢[PRAAx] lt one (phi M) := two_le_phi hM3
  let E := baseTable M
  let d := phi M
  let e := stdCol d zero
  let C_M := entry E one
  let ζ_k := matMul (power C_M d k) e d d one
  have hregC : Γ ⊢[PRAAx] matEq (regRep E d (matMul C_M e d d one)) C_M d d := by
    have h1 : Γ ⊢[PRAAx] matEq (matMul C_M e d d one) (stdCol d one) d one :=
      RationalStarAlgebraTraceForm.isRatAlg_rightUnit_at (E := E) (u := e) (h := d) (k := one)
        commM.andE₁ hdM
    exact matEq_trans (regRep_congr_matEq h1) (regRep_stdCol E d one hdM)
  have hpowC : Γ ⊢[PRAAx] matEq (regRep E d ζ_k) (power C_M d k) d d := by
    have hζ1 : Γ ⊢[PRAAx] matEq ζ_k
        (matMul (power (regRep E d (matMul C_M e d d one)) d k) e d d one) d one :=
      matMul_congr_left e d d one (power_congr_matEq k (matEq_symm hregC))
    exact matEq_trans (regRep_congr_matEq hζ1)
      (matEq_trans (regRep_power_unit k commM) (power_congr_matEq k hregC))
  have hSig_eq : Γ ⊢[PRAAx] matEq (rectKrylov (regRep E d ζ_k) e d d)
      (cyclotomicAutomorphism M k) d d :=
    rectKrylov_congr_matEq hpowC (matEq_refl e d one)
  have hφ_k : Γ ⊢[PRAAx] lt one (phi M) ⟶
      matEq (matMul (power (regRep E d ζ_k) d (phi M)) e d d one)
        (matMul (rectKrylov (regRep E d ζ_k) e d d) (lastPower M) d (phi M) one) d one :=
    .impI (matEq_trans
      (matMul_congr_left e d d one (power_congr_matEq d hpowC.wk))
      (matEq_trans hrel.wk
        (matMul_congr_left (lastPower M) d d one (matEq_symm hSig_eq.wk))))
  have hbase := rectKrylov_cyclotomic_hbase hM commM hφ_k
  unfold respects
  ipra_enter [hj] with [hbase, hSig_eq] using
    [subst_matEq, subst_matMul, RationalStarAlgebraTraceForm.subst_regRep, subst_stdCol,
     subst_rectKrylov, CyclotomicPowerColumn.subst_baseTable, PTm.subst_zero,
     subst_cyclotomicAutomorphism, subst_phi_w105]
  ipra_scope j sh Δ
  let E' := baseTable (sh M)
  let d' := phi (sh M)
  let e' := stdCol d' zero
  let Sig' := cyclotomicAutomorphism (sh M) (sh k)
  let J' := rectKrylov (regRep E' d' (sh ζ_k)) e' d' d'
  have hat : Δ ⊢[PRAAx] matEq
      (matMul J' (entry E' j) d' d' d')
      (matMul (regRep E' d' (matMul J' (stdCol d' j) d' d' one)) J' d' d' d')
      d' d' := by
    have h1 := Prf.allE j hbase
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
      RationalStarAlgebraTraceForm.subst_regRep, subst_entry, subst_stdCol, subst_rectKrylov,
      CyclotomicPowerColumn.subst_multiplication, InductTactics.subst_one, PTm.subst_zero,
      subst_phi_w105, Syn.subst_var, Syn.inst_zero] at h1
    simp only [subst_inst_up_shift_w105] at h1
    have h2 := h1.impE hj
    simpa only [subst_stdCol, PTm.subst_zero, InductTactics.subst_one, subst_phi_w105,
      CyclotomicPowerColumn.subst_multiplication, subst_inst_up_shift_w105,
      E', d', e', J', baseTable, sh, Syn.shift] using h2
  have hSig_eq' : Δ ⊢[PRAAx] matEq J' Sig' d' d' := by
    simpa only [E', d', e', J', Sig', E, d, e, sh, Syn.shift, subst_stdCol, PTm.subst_zero,
      subst_phi_w105, CyclotomicPowerColumn.subst_baseTable] using hSig_eq
  have hL := matEq_trans
    (matMul_congr_left Sig' d' d' d'
      (regRep_congr_matEq (E := E') (matMul_congr_left (stdCol d' j) d' d' one (matEq_symm hSig_eq'))))
    (matMul_congr_right (regRep E' d' (matMul J' (stdCol d' j) d' d' one))
      d' d' d' (matEq_symm hSig_eq'))
  have hR := matEq_trans
    (matMul_congr_left (entry E' j) d' d' d' hSig_eq')
    (matMul_congr_right Sig' d' d' d' (matEq_symm (regRep_stdCol E' d' j hj)))
  exact matEq_trans hL (matEq_trans (matEq_symm hat) hR)

/-- `cyclotomicAutomorphism M k` is a multiplicative algebra endomorphism
(`respects (cyclotomicOrder M).E (cyclotomicAutomorphism M k) (phi M)`)
for every `gcd k M ≐ one`. -/
theorem Conductor.cyclotomicAutomorphism_respects {D : PRAModel} {x : D.V} {M k : PTm 1}
    (cM : Conductor D x M)
    (hM3 : le (succ two) M ∈ theory D x)
    (hk : (gcd k M ≐ one) ∈ theory D x) :
    respects (cyclotomicOrder M).E (cyclotomicAutomorphism M k) (phi M) ∈ theory D x := by
  have hE : (cyclotomicOrder M).E = baseTable M := rfl
  have he : (cyclotomicOrder M).e = stdCol (phi M) zero := rfl
  have commM : isCommRatAlg (baseTable M) (stdCol (phi M) zero) (phi M) ∈ theory D x := by
    have ordM := cM.cyclotomic_order
    rw [hE, he] at ordM
    exact ipra_fact [ordM] => ordM.andE₁.andE₁
  have hrel := cM.automorphism_lastPower_relation hM3 hk
  rw [hE]
  exact ipra_fact [commM, hM3, hrel] => cyclotomicAutomorphism_respects_ctx commM hM3 hrel

private theorem cyclotomicAutomorphism_power_col_ctx {n : ℕ} {Γ : List (Fm PTm n)} {M k t : PTm n}
    (hM3 : Γ ⊢[PRAAx] le (succ two) M)
    (hint : Γ ⊢[PRAAx]
      matEq (matMul (power (entry (baseTable M) one) (phi M) k)
          (cyclotomicAutomorphism M k) (phi M) (phi M) (phi M))
        (matMul (cyclotomicAutomorphism M k)
          (entry (baseTable M) one) (phi M) (phi M) (phi M)) (phi M) (phi M)) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    Γ ⊢[PRAAx] matEq
      (matMul (cyclotomicAutomorphism M k)
        (matMul (power C_M (phi M) t) e_M (phi M) (phi M) one) (phi M) (phi M) one)
      (matMul (power C_M (phi M) (k * t)) e_M (phi M) (phi M) one)
      (phi M) one := by
  have hM : Γ ⊢[PRAAx] le one M := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (succ two)) hM3
  let C_M := entry (baseTable M) one
  let d := phi M
  let e_M := stdCol d zero
  let Sig := cyclotomicAutomorphism M k
  have hpow := power_intertwine t hint
  have htk : Γ ⊢[PRAAx] t * k ≐ k * t := mul_comm t k
  exact matEq_trans
    (matEq_symm (matMul_assoc Sig (power C_M d t) e_M d d d one))
    (matEq_trans
      (matMul_congr_left e_M d d one (matEq_symm hpow))
      (matEq_trans
        (matMul_assoc (power (power C_M d k) d t) Sig e_M d d d one)
        (matEq_trans
          (matMul_congr_right (power (power C_M d k) d t) d d one (cyclotomicAutomorphism_unit hM))
          (matMul_congr_left e_M d d one
            (matEq_trans (power_mul C_M d k t) (power_exp_congr_w105 C_M d htk))))))

/-- Action of `cyclotomicAutomorphism M k` on any base power column `C_M^t · e_M`. -/
theorem Conductor.cyclotomicAutomorphism_power_col {D : PRAModel} {x : D.V} {M k t : PTm 1}
    (cM : Conductor D x M)
    (hM3 : le (succ two) M ∈ theory D x)
    (hk : (gcd k M ≐ one) ∈ theory D x) :
    let C_M := entry (baseTable M) one
    let e_M := stdCol (phi M) zero
    matEq
      (matMul (cyclotomicAutomorphism M k)
        (matMul (power C_M (phi M) t) e_M (phi M) (phi M) one) (phi M) (phi M) one)
      (matMul (power C_M (phi M) (k * t)) e_M (phi M) (phi M) one)
      (phi M) one ∈ theory D x := by
  have hint := cM.cyclotomicAutomorphism_intertwine hM3 hk
  exact ipra_fact [hM3, hint] => cyclotomicAutomorphism_power_col_ctx hM3 hint

private theorem cyclotomicAutomorphism_fixes_primitiveCol_ctx {n : ℕ} {Γ : List (Fm PTm n)}
    {M L k : PTm n}
    (_hM3 : Γ ⊢[PRAAx] le (succ two) M)
    (hdvdL : Γ ⊢[PRAAx] dvd L M)
    (hL1 : Γ ⊢[PRAAx] le one L)
    (hk_mod : Γ ⊢[PRAAx] rem k L ≐ rem one L)
    (hcol : Γ ⊢[PRAAx] matEq
      (matMul (cyclotomicAutomorphism M k)
        (matMul (power (entry (baseTable M) one) (phi M) (quo M L)) (stdCol (phi M) zero) (phi M) (phi M) one)
        (phi M) (phi M) one)
      (matMul (power (entry (baseTable M) one) (phi M) (k * quo M L)) (stdCol (phi M) zero) (phi M) (phi M) one)
      (phi M) one)
    (hper_M : Γ ⊢[PRAAx] matEq (power (entry (baseTable M) one) (phi M) M)
      (identityMat (phi M)) (phi M) (phi M)) :
    Γ ⊢[PRAAx] matEq (matMul (cyclotomicAutomorphism M k) (primitiveCol M L) (phi M) (phi M) one)
      (primitiveCol M L) (phi M) one := by
  let C_M := entry (baseTable M) one
  let d := phi M
  let e_M := stdCol d zero
  have hfac : Γ ⊢[PRAAx] M ≐ L * quo M L := factor_of_dvd hdvdL
  have hL_pos : Γ ⊢[PRAAx] L ≐ succ (pred L) := Common.pos_of_one_le hL1
  have hpow_k : Γ ⊢[PRAAx] matEq (power C_M d (k * quo M L)) (power C_M d (quo M L)) d d := by
    refine .orE (lt_or_le one L) ?_ ?_
    · let Δ := lt one L :: Γ
      have hr1 : Δ ⊢[PRAAx] rem one L ≐ one :=
        (Division.div_mod_of_lt (Common.pos_of_one_le hL1.wk) Prf.hyp0).andE₂
      have hk_eq : Δ ⊢[PRAAx] k ≐ L * quo k L + one :=
        (div_mod_eq k L).eqTrans (congrAdd (.eqRefl _) (hk_mod.wk.eqTrans hr1))
      have hkt : Δ ⊢[PRAAx] k * quo M L ≐ M * quo k L + quo M L := by
        have h1 : Δ ⊢[PRAAx] k * quo M L ≐ (L * quo k L + one) * quo M L :=
          congrMul hk_eq (.eqRefl (quo M L))
        have h2 : Δ ⊢[PRAAx] (L * quo k L + one) * quo M L ≐ (L * quo M L) * quo k L + quo M L := by
          ipra_ring
        exact h1.eqTrans (h2.eqTrans (congrAdd (congrMul hfac.wk.eqSymm (.eqRefl _)) (.eqRefl _)))
      exact matEq_trans (power_exp_congr_w105 C_M d hkt)
        (matEq_trans (power_add C_M d (M * quo k L) (quo M L))
          (matEq_trans (matMul_congr_left _ d d d (power_period_mul (quo k L) hper_M.wk))
            (matMul_id_left _ d d)))
    · let Δ := le L one :: Γ
      have hL_eq1 : Δ ⊢[PRAAx] L ≐ one := le_antisymm Prf.hyp0 hL1.wk
      have hq_eqM : Δ ⊢[PRAAx] quo M L ≐ M := by
        have h1 : Δ ⊢[PRAAx] M ≐ one * quo M L := hfac.wk.eqTrans (congrMul hL_eq1 (.eqRefl _))
        exact (one_mul (quo M L)).eqSymm.eqTrans h1.eqSymm
      have hkq : Δ ⊢[PRAAx] k * quo M L ≐ M * k :=
        (congrMul (.eqRefl k) hq_eqM).eqTrans (mul_comm k M)
      exact matEq_trans
        (matEq_trans (power_exp_congr_w105 C_M d hkq) (power_period_mul k hper_M.wk))
        (matEq_symm (matEq_trans (power_exp_congr_w105 C_M d hq_eqM) hper_M.wk))
  unfold primitiveCol primitiveAction
  exact matEq_trans hcol (matMul_congr_left e_M d d one hpow_k)

/-- `cyclotomicAutomorphism M k` fixes `primitiveCol M L` whenever `L ∣ M`, `1 ≤ L`,
and `rem k L ≐ rem one L`. -/
theorem Conductor.cyclotomicAutomorphism_fixes_primitiveCol
    {D : PRAModel} {x : D.V} {M L k : PTm 1}
    (cM : Conductor D x M)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hL1 : le one L ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x) :
    matEq (matMul (cyclotomicAutomorphism M k) (primitiveCol M L) (phi M) (phi M) one)
      (primitiveCol M L) (phi M) one ∈ theory D x := by
  have hcol := cM.cyclotomicAutomorphism_power_col (t := quo M L) hM3 hk_cop
  have hper_M : matEq (power (entry (baseTable M) one) (phi M) M)
      (identityMat (phi M)) (phi M) (phi M) ∈ theory D x := by
    obtain ⟨A, G, build⟩ := cM.split_field
    obtain ⟨Γ, uses, ⟨_, family⟩, hM3'⟩ := (build.and (Supported.fact hM3)).obtain_context
    exact of_derivation uses (base_period_of_family (two_le_phi hM3') (fun q hq => family q hq))
  exact ipra_fact [hM3, hdvdL, hL1, hk_mod, hcol, hper_M] =>
    cyclotomicAutomorphism_fixes_primitiveCol_ctx hM3 hdvdL hL1 hk_mod hcol hper_M

end CyclotomicGaloisAutomorphisms

-- ============================================================================
-- Section 3: Ambient-conductor Kummer realization for `radicalOrder N L A`
-- ============================================================================

section AmbientConductorKummerRadicalOrder

private theorem conductor_ambient_kummer_data
    {D : PRAModel} {x : D.V} {N L M A ω k : PTm 1}
    (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x) :
    let Ω := (cyclotomicOrder M).E
    let aΩ := (cyclotomicOrder M).e
    let r_a := phi M
    let ζ := primitiveCol M L
    let Sig := cyclotomicAutomorphism M k
    isRatField Ω aΩ r_a ∈ theory D x ∧
    le one r_a ∈ theory D x ∧
    (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory D x ∧
    matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory D x ∧
    respects Ω Sig r_a ∈ theory D x ∧
    matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory D x ∧
    matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory D x ∧
    matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory D x := by
  have hE : (cyclotomicOrder M).E = baseTable M := rfl
  have he : (cyclotomicOrder M).e = stdCol (phi M) zero := rfl
  have hM : le one M ∈ theory D x :=
    ipra_fact [hM3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hM3
  have hL1 : le one L ∈ theory D x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have fldΩ : isRatField (cyclotomicOrder M).E (cyclotomicOrder M).e (phi M) ∈ theory D x := by
    rw [hE, he]; exact cM.base_field
  have hr_a : le one (phi M) ∈ theory D x := ipra_fact [hM] => phi_positive hM
  have hφ := cM.subfield_lastPower_relation hM3 hdvdL
  have hreg_p : matEq (regRep (cyclotomicOrder M).E (phi M) (primitiveCol M L))
      (primitiveAction M L) (phi M) (phi M) ∈ theory D x := by
    rw [hE]; exact ipra_fact [hM3] => regRep_primitiveCol hM3
  have hω' := ipra_fact [hreg_p, hω] =>
    matEq_trans hω (matMul_congr_left _ (phi M) (phi L) one
      (rectKrylov_congr_matEq (matEq_symm hreg_p)
        (matEq_refl (cyclotomicOrder M).e (phi M) one)))
  have hresp := cM.cyclotomicAutomorphism_respects hM3 hk_cop
  have hunit : matEq (matMul (cyclotomicAutomorphism M k) (cyclotomicOrder M).e (phi M) (phi M) one)
      (cyclotomicOrder M).e (phi M) one ∈ theory D x := by
    rw [he]; exact ipra_fact [hM] => cyclotomicAutomorphism_unit hM
  have hζ := cM.cyclotomicAutomorphism_fixes_primitiveCol hM3 hdvdL hL1 hk_cop hk_mod
  have hSig_ω' := ipra_fact [hreg_p, hSig_ω] =>
    matEq_trans hSig_ω (matMul_congr_left ω (phi M) (phi M) one
      (power_congr_matEq (quo L N) (matEq_symm hreg_p)))
  exact ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩

/-- `orderData` for `radicalOrder N L A` from a pair of factored conductors
`cL : Conductor D x L` and `cM : Conductor D x M` (`L ∣ M`), with ZERO external
`(Ω, aΩ, r_a, ζ, Sig)` parameters. -/
theorem Conductor.radicalOrder_orderData_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x) :
    orderData (radicalOrder N L A).E (radicalOrder N L A).e (N * phi L)
      (radicalOrder N L A).D ∈ theory D x := by
  obtain ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩ :=
    conductor_ambient_kummer_data cM hL3 hM3 hdvdL hk_cop hk_mod hω hSig_ω
  exact cL.radicalOrder_orderData hL3 hdvdN hN fldΩ hr_a hA_int hA_det
    hφ hω' hresp hunit hζ hSig_ω'

/-- `CyclicInclusion` for `radicalOrder N L A` over `cyclotomicOrder L` from a pair
of factored conductors `cL : Conductor D x L` and `cM : Conductor D x M` (`L ∣ M`). -/
theorem Conductor.radicalOrder_cyclicInclusion_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    CyclicInclusion D x p q (blockPowerAction U N (phi L)) (projection N (phi L))
      (inclusion N (phi L)) N := by
  obtain ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩ :=
    conductor_ambient_kummer_data cM hL3 hM3 hdvdL hk_cop hk_mod hω hSig_ω
  exact cL.radicalOrder_cyclicInclusion hL3 hdvdN hN fldΩ hr_a hA_int hA_det
    hφ hω' hresp hunit hζ hSig_ω'

/-- Cutoff-free joint degree-1 Frobenius and Euler `N`-th power-residue splitting
on `(radicalOrder N L A).enlarged` from a conductor pair `(cL, cM)`. -/
theorem Conductor.radicalOrder_unramified_joint_frob_and_nthPower_residue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k a₀ m T : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hA_scal : matEq (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one)
      (scaleMat (natCode a₀) (stdCol (phi L) zero) (phi L) one) (phi L) one ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hpm : prime m ∈ theory D x)
    (hcopL : (gcd L m ≐ one) ∈ theory D x)
    (hcopa : (gcd a₀ m ≐ one) ∈ theory D x)
    (pk : PrimeKernel D x (radicalOrder N L A).enlarged.E (radicalOrder N L A).enlarged.d m T)
    (hdeg : (kernelDegree (radicalOrder N L A).enlarged.E
      (identityMat (radicalOrder N L A).enlarged.d) (radicalOrder N L A).enlarged.d T m ≐ m)
      ∈ theory D x) :
    (rem m L ≐ rem one L) ∈ theory D x ∧
    (rem m N ≐ rem one N) ∈ theory D x ∧
    (rem (pw a₀ (quo (pred m) N)) m ≐ rem one m) ∈ theory D x ∧
    (inst2 (powerResidueTag m (quo (pred m) N)) a₀ (var 0) ≐
      inst2 (powerResidueTag m (quo (pred m) N)) one (var 0)) ∈ theory D x := by
  obtain ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩ :=
    conductor_ambient_kummer_data cM hL3 hM3 hdvdL hk_cop hk_mod hω hSig_ω
  have hres := cL.radicalOrder_unramified_joint_frob_and_nthPower_residue hL3 hdvdN hN2
    fldΩ hr_a hA_int hA_det hφ hω' hresp hunit hζ hSig_ω'
    hA_scal pk hpm hdeg hcopL hcopa
  have htag : (inst2 (powerResidueTag m (quo (pred m) N)) a₀ (var 0) ≐
      inst2 (powerResidueTag m (quo (pred m) N)) one (var 0)) ∈ theory D x := by
    rw [PrimeDigitCharge.inst2_powerResidueTag, PrimeDigitCharge.inst2_powerResidueTag]
    have hr3 := hres.2.2
    exact ipra_fact [hr3] =>
      hr3.eqTrans (congrAp2 remF (pw_base_one (quo (pred m) N)).eqSymm (.eqRefl m))
  exact ⟨hres.1, hres.2.1, hres.2.2, htag⟩

/-- Ambient-field-free, presentation-free, `t`-free, and `htag_one`-free
`EulerProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`) and `B₀ := L`
from a conductor pair `(cL, cM)`. -/
theorem Conductor.radicalOrder_eulerProjection_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN : le one N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p D x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) L N := by
  obtain ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩ :=
    conductor_ambient_kummer_data cM hL3 hM3 hdvdL hk_cop hk_mod hω hSig_ω
  exact cL.radicalOrder_eulerProjection_modResidue_canonical hL3 hdvdN hN fldΩ hr_a
    hA_int hA_det hφ hω' hresp hunit hζ hSig_ω' hr1 hrL

/-- Ambient-field-free, presentation-free, `t`-free, and `htag_one`-free unimodular
residue-tag orbit locking at `B₀ := L` from a conductor pair `(cL, cM)`. -/
theorem Conductor.radicalOrder_unimodular_orbit_locks_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k r a b : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (ha : (cyclotomicOrder L).enlarged.Active D x a)
    (hb : (cyclotomicOrder L).enlarged.Active D x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory D x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory D x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory D x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory D x) := by
  obtain ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩ :=
    conductor_ambient_kummer_data cM hL3 hM3 hdvdL hk_cop hk_mod hω hSig_ω
  exact cL.radicalOrder_unimodular_orbit_locks_modResidue_canonical hL3 hdvdN hN2 fldΩ
    hr_a hA_int hA_det hφ hω' hresp hunit hζ hSig_ω' iinv hr1 hrL ha hb

/-- Ambient-field-free, presentation-free, `t`-free, and `htag_one`-free
coprime-auxiliary residue-tag orbit locking at `B₀ := L` from a conductor pair `(cL, cM)`. -/
theorem Conductor.radicalOrder_coprime_orbit_locks_modResidue_of_conductor
    {D : PRAModel} {x : D.V} {N L M A ω k α₂ δ₂ q₂ r a b : PTm 1}
    (cL : Conductor D x L) (cM : Conductor D x M)
    (hL3 : le (succ two) L ∈ theory D x)
    (hM3 : le (succ two) M ∈ theory D x)
    (hdvdN : dvd N L ∈ theory D x)
    (hdvdL : dvd L M ∈ theory D x)
    (hN2 : le two N ∈ theory D x)
    (hA_int : integerRows A (phi L) zero ∈ theory D x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory D x)
    (hk_cop : (gcd k M ≐ one) ∈ theory D x)
    (hk_mod : (rem k L ≐ rem one L) ∈ theory D x)
    (hω : matEq (matMul (power (regRep (cyclotomicOrder M).E (phi M) ω) (phi M) N)
        (cyclotomicOrder M).e (phi M) (phi M) one)
      (matMul (rectKrylov (primitiveAction M L) (cyclotomicOrder M).e (phi M) (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) (phi M) (phi L) one)
      (phi M) one ∈ theory D x)
    (hSig_ω : matEq (matMul (cyclotomicAutomorphism M k) ω (phi M) (phi M) one)
      (matMul (power (primitiveAction M L) (phi M) (quo L N)) ω (phi M) (phi M) one)
      (phi M) one ∈ theory D x)
    (hq₂ : le one q₂ ∈ theory D x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory D x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory D x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory D x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory D x)
    (hr1 : le one r ∈ theory D x)
    (hrL : dvd r L ∈ theory D x)
    (ha : (cyclotomicOrder L).enlarged.Active D x a)
    (hb : (cyclotomicOrder L).enlarged.Active D x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let k_q := r * classDenominator q.enlarged.d q.enlarged.D
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory D x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory D x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory D x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory D x) := by
  obtain ⟨fldΩ, hr_a, hφ, hω', hresp, hunit, hζ, hSig_ω'⟩ :=
    conductor_ambient_kummer_data cM hL3 hM3 hdvdL hk_cop hk_mod hω hSig_ω
  exact cL.radicalOrder_coprime_orbit_locks_modResidue_canonical hL3 hdvdN hN2 fldΩ
    hr_a hA_int hA_det hφ hω' hresp hunit hζ hSig_ω'
    hq₂ hcop iα₂ iδ₂ hval₂ hr1 hrL ha hb

end AmbientConductorKummerRadicalOrder

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
