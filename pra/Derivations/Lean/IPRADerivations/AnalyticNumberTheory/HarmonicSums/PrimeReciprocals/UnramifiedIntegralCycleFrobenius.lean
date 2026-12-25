import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EnlargedNthPowerResidueSplitting

/-! # Cutoff-free unramified Frobenius and power-residue splitting from `integralCycle`

Eliminates `cycleWeightBound U d K` completely from `IntegralCycleDegreeOneFrobenius`
and `EnlargedNthPowerResidueSplitting` using the universal polynomial derivative
identity on `RationalCyclicAction.primitive`:

$$S_K(V) + (I_d - V) \cdot P_K(V) = K \cdot I_d, \qquad
  (V - I_d) \cdot S_K(V) = V^K - I_d$$

where $S_K(V) = \operatorname{orbitSum} V\, d\, K = \sum_{k < K} V^k$ and
$P_K(V) = \operatorname{primitive} V\, d\, K = \sum_{k < K} S_k(V)$.
When `integralCycle E e U d K` holds, every proper power $V = U^j$ ($1 \le j < K$)
has $V^K \approx I_d$ and $\det(V - I_d) \ne 0$, forcing $S_K(V) \approx 0$ and hence

$$(U^j - I_d) \cdot \bigl(-P_K(U^j)\bigr) \approx K \cdot I_d$$

with $-P_K(U^j)$ integral. Consequently:

1. **Section 1 (`IntegralCycleDerivativeInverse`)**:
   - `cycleDerivativeInverse V d K := matNeg (primitive V d K) d d`.
   - `cycleDerivativeInverse_integer`, `orbitSum_add_sub_primitive`,
     `sub_mul_orbitSum`, and `integralCycle_sub_mul_derivativeInverse`.
2. **Section 2 (`UnramifiedDegreeOneFrobenius`)**:
   - `rem_eq_one_of_integralCycle_unramified`: ANY `p : OrderProgram` with
     `integralCycle p.E p.e U p.d K` forces `rem m K ≐ rem one K` at every
     degree-1 prime kernel `(T, m)` of `p.enlarged` with `gcd K m ≐ one`
     (no `cycleWeightBound`!).
   - `rem_eq_one_of_blockShift_integralCycle_unramified`: same cutoff-free
     Frobenius for any degree-`N` block-shift extension `p` over `q` from a
     base `integralCycle q.E q.e U q.d K`.
   - `blockShift_unramified_joint_frob_and_nthPower_residue`: cutoff-free
     joint Frobenius + Euler $N$-th power-residue splitting under only
     `gcd K m ≐ one` and `gcd a₀ m ≐ one`.
3. **Section 3 (`ConductorUnramifiedSpecializations`)**:
   - `Conductor.cyclotomicOrder_unramified_frob_mod_one`.
   - `Conductor.radicalOrder_unramified_frob_mod_one`.
   - `Conductor.radicalOrder_unramified_joint_frob_and_nthPower_residue`.
   - `Conductor.radicalOrder_eulerProjection_modResidueTag_at_L`,
     `Conductor.radicalOrder_unimodular_orbit_locks_modResidueTag_at_L`, and
     `Conductor.radicalOrder_coprime_orbit_locks_modResidueTag_at_L`,
     lowering the cutoff `B₀` in Wave 101 all the way down to **`B₀ := L`**.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.CyclotomicPowerColumn (lastPower op primitiveAction)
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq matAdd_neg_cancel matAdd_zero_left
   matAdd_zero_right matMul_zero_right matNeg matNeg_congr_matEq subst_matAdd zeroMat)
open LeanProofs.IPRA.Analysis.RationalCosetCode (code latticeCoords subst_code subst_latticeCoords)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (freePowers freePowers_at integralCycle orbitSum orbit_succ orbit_zero
   power power_matKron power_mul power_of_matEq power_succ power_zero
   primitive primitive_succ primitive_zero subst_orbitSum subst_power subst_primitive)
open LeanProofs.IPRA.Analysis.RationalCyclicProduct (respects)
open LeanProofs.IPRA.Analysis.RationalDivision (rationalEq_refl)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (inclusion inclusion_integer projection)
open LeanProofs.IPRA.Analysis.RationalImageTransport (integer_scale)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect integer_add integer_identity integer_kron integer_mul integer_neg
   integer_power integer_regular integer_zero subst_integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron matKron_congr_matEq matKron_id matKron_scale_right matKron_sub_right)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq matEq_of_eq matEq_refl matEq_symm matEq_trans
   matMul matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
   subst_identityMat subst_matEq subst_matMul)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_right matMul_neg_right)
open LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat scaleMat_congr_matEq scaleMat_mul_right subst_scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_left matSub matSub_congr_matEq matSub_self subst_matSub)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (nat_scale_add nat_scale_congr)
open LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode subst_natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algCoords algMul inRegAlg inRegAlg_id inRegAlg_regRep inRegAlg_sub isRatAlg regRep stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion (integerRows)
open LeanProofs.IPRA.AnalyticNumberTheory.Order
  (order_cong order_dvd_of_pow order_dvd_totient phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (blockPowerAction blockShift_firstBlock_regular embedOver embedOver_add embedOver_mul
   embedOver_scale embedOver_spec inst2_modResidueTag isBlockShiftTable
   kernelEval kernelEval_add kernelEval_eq_rem_of_code kernelEval_mul kernelEval_natScalar
   kernelEval_spec kernelEval_unit kernelEval_zero kummerLagrangeInv kummerLagrangeScale
   lagrangeProd modResidueTag radicalOrder_isBlockShiftTable rectKrylov scalarCodeMap)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Division
  (div_mod_of_lt rem_add_mul rem_idempotent rem_mul_congr_all rem_rem_of_factor)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedPreimage subst_boundedPreimage)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (term_induction)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)

-- ============================================================================
-- Section 1: Universal polynomial derivative inverse for an integralCycle
-- ============================================================================

section IntegralCycleDerivativeInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Integral matrix `-∑_{k < K} ∑_{i < k} V^i`, satisfying
`(V - I_d) · cycleDerivativeInverse V d K ≈ K · I_d - orbitSum V d K`. -/
def cycleDerivativeInverse (V d K : PTm n) : PTm n :=
  matNeg (primitive V d K) d d

private theorem integer_sub_w103 {A B M N : PTm n}
    (iA : Γ ⊢[PRAAx] integerRect A M N) (iB : Γ ⊢[PRAAx] integerRect B M N) :
    Γ ⊢[PRAAx] integerRect (matSub A B M N) M N :=
  integer_add iA (integer_neg iB)

private theorem integer_orbitSum_w103 (K : PTm n) {V d : PTm n}
    (iV : Γ ⊢[PRAAx] integerRect V d d) :
    Γ ⊢[PRAAx] integerRect (orbitSum V d K) d d := by
  ipra_binduct K using [subst_integerRect, subst_orbitSum]
  · ipra_rw [orbit_zero] using [subst_integerRect]
    exact integer_zero d d
  · ipra_step [ih] with [iV] using [subst_integerRect, subst_orbitSum]
    ipra_rw [orbit_succ] using [subst_integerRect]
    exact integer_add ih (integer_power _ iV)

private theorem integer_primitive_w103 (K : PTm n) {V d : PTm n}
    (iV : Γ ⊢[PRAAx] integerRect V d d) :
    Γ ⊢[PRAAx] integerRect (primitive V d K) d d := by
  ipra_binduct K using [subst_integerRect, subst_primitive]
  · ipra_rw [primitive_zero] using [subst_integerRect]
    exact integer_zero d d
  · ipra_step [ih] with [iV] using [subst_integerRect, subst_primitive]
    ipra_rw [primitive_succ] using [subst_integerRect]
    exact integer_add ih (integer_orbitSum_w103 _ iV)

/-- `cycleDerivativeInverse V d K` is integral whenever `V` is integral. -/
theorem cycleDerivativeInverse_integer (K : PTm n) {V d : PTm n}
    (iV : Γ ⊢[PRAAx] integerRect V d d) :
    Γ ⊢[PRAAx] integerRect (cycleDerivativeInverse V d K) d d :=
  integer_neg (integer_primitive_w103 K iV)

private theorem nat_scale_zero_w103 (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode zero) A M N) (zeroMat M N) M N :=
  RationalMatrixTraceAndProjectors.matAdd_cancel_right (ipra_chain matEq_trans [
    nat_scale_add zero zero A M N,
    nat_scale_congr A M N (zero_add zero),
    matEq_symm (matAdd_zero_left (scaleMat (natCode zero) A M N) M N)])

private theorem matAdd_sub_cancel_w103 (A B C M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matSub A B M N) (matSub B C M N) M N) (matSub A C M N) M N :=
  ipra_chain matEq_trans [
    matAdd_assoc A (matNeg B M N) (matSub B C M N) M N,
    matAdd_congr_matEq (matEq_refl A M N) (ipra_chain matEq_trans [
      matEq_symm (matAdd_assoc (matNeg B M N) B (matNeg C M N) M N),
      matAdd_congr_matEq (matEq_trans (matAdd_comm (matNeg B M N) B M N) (matAdd_neg_cancel B M N))
        (matEq_refl (matNeg C M N) M N),
      matAdd_zero_left (matNeg C M N) M N])]

private theorem matAdd_sub_self_w103 (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matSub A B M N) B M N) A M N :=
  ipra_chain matEq_trans [
    matAdd_assoc A (matNeg B M N) B M N,
    matAdd_congr_matEq (matEq_refl A M N)
      (matEq_trans (matAdd_comm (matNeg B M N) B M N) (matAdd_neg_cancel B M N)),
    matAdd_zero_right A M N]

private theorem matAdd_four_shuffle_w103 (A B C D M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B M N) (matAdd C D M N) M N)
      (matAdd (matAdd A C M N) (matAdd B D M N) M N) M N :=
  ipra_chain matEq_trans [
    matAdd_assoc A B (matAdd C D M N) M N,
    matAdd_congr_matEq (matEq_refl A M N) (ipra_chain matEq_trans [
      matEq_symm (matAdd_assoc B C D M N),
      matAdd_congr_matEq (matAdd_comm B C M N) (matEq_refl D M N),
      matAdd_assoc C B D M N]),
    matEq_symm (matAdd_assoc A C (matAdd B D M N) M N)]


private theorem matNeg_add_w103 (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (matAdd A B M N) M N)
      (matAdd (matNeg A M N) (matNeg B M N) M N) M N :=
  RationalMatrixTraceAndProjectors.matAdd_cancel_right (ipra_chain matEq_trans [
    matAdd_comm (matNeg (matAdd A B M N) M N) (matAdd A B M N) M N,
    matAdd_neg_cancel (matAdd A B M N) M N,
    matEq_symm (ipra_chain matEq_trans [
      matAdd_four_shuffle_w103 (matNeg A M N) (matNeg B M N) A B M N,
      matAdd_congr_matEq
        (matEq_trans (matAdd_comm (matNeg A M N) A M N) (matAdd_neg_cancel A M N))
        (matEq_trans (matAdd_comm (matNeg B M N) B M N) (matAdd_neg_cancel B M N)),
      matAdd_zero_left (zeroMat M N) M N])])

/-- Telescoping identity `(V - I_d) · orbitSum V d K ≈ V^K - I_d`. -/
theorem sub_mul_orbitSum (V d K : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSub V (identityMat d) d d) (orbitSum V d K) d d d)
      (matSub (power V d K) (identityMat d) d d) d d := by
  ipra_binduct K using [subst_matEq, subst_matMul, subst_matSub, subst_identityMat,
    subst_orbitSum, subst_power]
  · ipra_rw [orbit_zero, power_zero] using [subst_matEq, subst_matMul, subst_matSub]
    exact matEq_trans (matMul_zero_right d d d _) (matEq_symm (matSub_self (identityMat d) d d))
  · ipra_step [ih] using [subst_matEq, subst_matMul, subst_matSub, subst_identityMat,
      subst_orbitSum, subst_power]
    ipra_scope k sh Δ
    have hstep_pow : Δ ⊢[PRAAx] matEq
        (matMul (matSub (sh V) (identityMat (sh d)) (sh d) (sh d)) (power (sh V) (sh d) k)
          (sh d) (sh d) (sh d))
        (matSub (power (sh V) (sh d) (succ k)) (power (sh V) (sh d) k) (sh d) (sh d))
        (sh d) (sh d) :=
      ipra_chain matEq_trans [
        matMul_sub_left (sh V) (identityMat (sh d)) (power (sh V) (sh d) k)
          (sh d) (sh d) (sh d),
        matSub_congr_matEq (matEq_symm (matEq_of_eq (power_succ (sh V) (sh d) k)))
          (matMul_id_left (power (sh V) (sh d) k) (sh d) (sh d))]
    exact ipra_chain matEq_trans [
      matMul_congr_right _ (sh d) (sh d) (sh d) (matEq_of_eq (orbit_succ (sh V) (sh d) k)),
      matMul_add_right _ (orbitSum (sh V) (sh d) k) (power (sh V) (sh d) k)
        (sh d) (sh d) (sh d),
      matAdd_congr_matEq ih hstep_pow,
      matAdd_comm _ _ (sh d) (sh d),
      matAdd_sub_cancel_w103 (power (sh V) (sh d) (succ k)) (power (sh V) (sh d) k)
        (identityMat (sh d)) (sh d) (sh d)]

/-- Telescoping identity `orbitSum V d K + (I_d - V) · orbitSum V d K` step:
`V^K + (I_d - V) · orbitSum V d K ≈ I_d`. -/
private theorem pow_add_neg_sub_orbitSum (V d K : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (power V d K)
        (matMul (matSub (identityMat d) V d d) (orbitSum V d K) d d d) d d)
      (identityMat d) d d := by
  have hneg : Γ ⊢[PRAAx] matEq (matSub (identityMat d) V d d)
      (matNeg (matSub V (identityMat d) d d) d d) d d := by
    have h1 := matNeg_add_w103 (Γ := Γ) V (matNeg (identityMat d) d d) d d
    have h2 := RationalMatrixDistributivity.matNeg_neg (Γ := Γ) (identityMat d) d d
    exact ipra_chain matEq_trans [
      matAdd_comm (identityMat d) (matNeg V d d) d d,
      matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm h2),
      matEq_symm h1]
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq (matEq_refl _ _ _) (ipra_chain matEq_trans [
      matMul_congr_left (orbitSum V d K) d d d hneg,
      RationalMatrixDistributivity.matMul_neg_left (matSub V (identityMat d) d d)
        (orbitSum V d K) d d d,
      matNeg_congr_matEq (sub_mul_orbitSum V d K)]),
    matAdd_congr_matEq (matEq_refl _ _ _) (ipra_chain matEq_trans [
      matNeg_add_w103 (power V d K) (matNeg (identityMat d) d d) d d,
      matAdd_congr_matEq (matEq_refl _ _ _) (RationalMatrixDistributivity.matNeg_neg (identityMat d) d d)]),
    matEq_symm (matAdd_assoc (power V d K) (matNeg (power V d K) d d) (identityMat d) d d),
    matAdd_congr_matEq (matAdd_neg_cancel (power V d K) d d) (matEq_refl _ _ _),
    matAdd_zero_left (identityMat d) d d]

/-- Universal polynomial derivative identity:
`orbitSum V d K + (I_d - V) · primitive V d K ≈ scaleMat (natCode K) I_d`. -/
theorem orbitSum_add_sub_primitive (V d K : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (orbitSum V d K)
        (matMul (matSub (identityMat d) V d d) (primitive V d K) d d d) d d)
      (scaleMat (natCode K) (identityMat d) d d) d d := by
  ipra_binduct K using [subst_matEq, subst_matAdd, subst_orbitSum, subst_matMul,
    subst_matSub, subst_identityMat, subst_primitive, subst_scaleMat, subst_natCode]
  · exact ipra_chain matEq_trans [
      matAdd_congr_matEq (matEq_of_eq (orbit_zero V d))
        (matEq_trans (matMul_congr_right _ d d d (matEq_of_eq (primitive_zero V d)))
          (matMul_zero_right d d d _)),
      matAdd_zero_left (zeroMat d d) d d,
      matEq_symm (nat_scale_zero_w103 (identityMat d) d d)]
  · ipra_step [ih] using [subst_matEq, subst_matAdd, subst_orbitSum, subst_matMul,
      subst_matSub, subst_identityMat, subst_primitive, subst_scaleMat, subst_natCode]
    ipra_scope k sh Δ
    let D := matSub (identityMat (sh d)) (sh V) (sh d) (sh d)
    exact ipra_chain matEq_trans [
      matAdd_congr_matEq (matEq_of_eq (orbit_succ (sh V) (sh d) k))
        (matEq_trans (matMul_congr_right D (sh d) (sh d) (sh d)
            (matEq_of_eq (primitive_succ (sh V) (sh d) k)))
          (matMul_add_right D (primitive (sh V) (sh d) k) (orbitSum (sh V) (sh d) k)
            (sh d) (sh d) (sh d))),
      matAdd_four_shuffle_w103 (orbitSum (sh V) (sh d) k) (power (sh V) (sh d) k)
        (matMul D (primitive (sh V) (sh d) k) (sh d) (sh d) (sh d))
        (matMul D (orbitSum (sh V) (sh d) k) (sh d) (sh d) (sh d)) (sh d) (sh d),
      matAdd_congr_matEq ih (pow_add_neg_sub_orbitSum (sh V) (sh d) k),
      matAdd_congr_matEq (matEq_refl _ _ _)
        (matEq_symm (RationalMatrixScaling.scaleMat_one (identityMat (sh d)) (sh d) (sh d))),
      nat_scale_add k one (identityMat (sh d)) (sh d) (sh d),
      nat_scale_congr (identityMat (sh d)) (sh d) (sh d)
        ((add_succ k zero).eqTrans (congrSucc (add_zero k)))]

/-- For any `integralCycle E e U d K` and any `1 ≤ j < K`,
`(U^j - I_d) · cycleDerivativeInverse (U^j) d K ≈ scaleMat (natCode K) I_d`. -/
theorem integralCycle_sub_mul_derivativeInverse {E e U d K j : PTm n}
    (hcyc : Γ ⊢[PRAAx] integralCycle E e U d K)
    (hj1 : Γ ⊢[PRAAx] le one j) (hjK : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] matEq
      (matMul (matSub (power U d j) (identityMat d) d d)
        (cycleDerivativeInverse (power U d j) d K) d d d)
      (scaleMat (natCode K) (identityMat d) d d) d d := by
  let V := power U d j
  let A := matSub V (identityMat d) d d
  have hU_per : Γ ⊢[PRAAx] matEq (power U d K) (identityMat d) d d :=
    hcyc.andE₂.andE₂.andE₁
  have hV_per : Γ ⊢[PRAAx] matEq (power V d K) (identityMat d) d d := by
    have h1 := power_mul (Γ := Γ) U d j K
    have h2 : Γ ⊢[PRAAx] matEq (power U d (K * j)) (power U d (j * K)) d d := by
      ipra_rw [mul_comm K j] using [subst_matEq, subst_power]
      exact matEq_refl _ _ _
    have h3 := power_mul (Γ := Γ) U d K j
    have h4 := power_of_matEq j hU_per
    have h5 : Γ ⊢[PRAAx] matEq (power (identityMat d) d j) (identityMat d) d d := by
      ipra_binduct j using [subst_matEq, subst_power, subst_identityMat]
      · exact matEq_of_eq (power_zero (identityMat d) d)
      · ipra_step [ih] using [subst_matEq, subst_power, subst_identityMat]
        ipra_scope i sh Δ
        exact ipra_chain matEq_trans [
          matEq_of_eq (power_succ (identityMat (sh d)) (sh d) i),
          matMul_congr_right (identityMat (sh d)) (sh d) (sh d) (sh d) ih,
          matMul_id_left (identityMat (sh d)) (sh d) (sh d)]
    exact ipra_chain matEq_trans [h1, h2, matEq_symm h3, h4, h5]
  have hAS : Γ ⊢[PRAAx] matEq (matMul A (orbitSum V d K) d d d) (zeroMat d d) d d :=
    matEq_trans (sub_mul_orbitSum V d K)
      (matEq_trans (matSub_congr_matEq hV_per (matEq_refl (identityMat d) d d))
        (matSub_self (identityMat d) d d))
  have hnz : Γ ⊢[PRAAx] nonzero (determinant A d) :=
    freePowers_at hcyc.andE₂.andE₂.andE₂ hj1 hjK
  have hS0 : Γ ⊢[PRAAx] matEq (orbitSum V d K) (zeroMat d d) d d :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_id_left (orbitSum V d K) d d),
      matMul_congr_left (orbitSum V d K) d d d (matEq_symm (ratInv_mul_left A d hnz)),
      matMul_assoc (ratInv A d) A (orbitSum V d K) d d d d,
      matMul_congr_right (ratInv A d) d d d hAS,
      matMul_zero_right d d d (ratInv A d)]
  have hneg : Γ ⊢[PRAAx] matEq (matSub (identityMat d) V d d) (matNeg A d d) d d := by
    have h1 := matNeg_add_w103 (Γ := Γ) V (matNeg (identityMat d) d d) d d
    have h2 := RationalMatrixDistributivity.matNeg_neg (Γ := Γ) (identityMat d) d d
    exact ipra_chain matEq_trans [
      matAdd_comm (identityMat d) (matNeg V d d) d d,
      matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm h2),
      matEq_symm h1]
  have hmul_neg : Γ ⊢[PRAAx] matEq (matMul A (cycleDerivativeInverse V d K) d d d)
      (matMul (matSub (identityMat d) V d d) (primitive V d K) d d d) d d :=
    ipra_chain matEq_trans [
      matMul_neg_right A (primitive V d K) d d d,
      matEq_symm (RationalMatrixDistributivity.matMul_neg_left A (primitive V d K) d d d),
      matMul_congr_left (primitive V d K) d d d (matEq_symm hneg)]
  exact ipra_chain matEq_trans [
    hmul_neg,
    matEq_symm (matAdd_zero_left _ d d),
    matAdd_congr_matEq (matEq_symm hS0) (matEq_refl _ _ _),
    orbitSum_add_sub_primitive V d K]

end IntegralCycleDerivativeInverse

-- ============================================================================
-- Section 2: Cutoff-free unramified degree-1 Frobenius & joint splitting
-- ============================================================================

section UnramifiedDegreeOneFrobenius

private def overEvalW103 (p : OrderProgram) (T m X : PTm 1) : PTm 1 :=
  kernelEval p.enlarged.E p.enlarged.e p.d T m (embedOver p X)

private def overEvalTermW103 (p : OrderProgram) (T m : PTm 1) (col : PTm 2) : PTm 2 :=
  let K := idealKernel (Syn.shift p.enlarged.E) (identityMat (Syn.shift p.d))
    (Syn.shift p.d) (Syn.shift T) (Syn.shift m)
  let emb := latticeCoords (Syn.shift p.basis) (Syn.shift p.d)
    (scaleMat (natCode (Syn.shift p.denom)) col (Syn.shift p.d) one)
  boundedPreimage scalarCodeMap (Syn.shift m)
    (pairT K (pairT (Syn.shift p.d) (Syn.shift p.enlarged.e))) (code K (Syn.shift p.d) emb)

private theorem subst_overEvalTermW103 (p : OrderProgram) (T m : PTm 1) (col : PTm 2) (t : PTm 1) :
    Syn.subst (Syn.inst t) (overEvalTermW103 p T m col) =
      overEvalW103 p T m (Syn.subst (Syn.inst t) col) := by
  simp only [overEvalTermW103, overEvalW103, kernelEval, embedOver,
    subst_boundedPreimage, subst_code, subst_latticeCoords, subst_scaleMat, subst_natCode,
    subst_idealKernel, subst_identityMat, subst_pairT, InductTactics.subst_one,
    Syn.subst_inst_shift]

private theorem kernelEval_congr_w103 {M : PRAModel} {x : M.V} {F u d D_F T m X Y : PTm 1}
    (ordF : orderData F u d D_F ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x F d m T)
    (hdeg : (kernelDegree F (identityMat d) d T m ≐ m) ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x)
    (heq : matEq X Y d one ∈ theory M x) :
    (kernelEval F u d T m X ≐ kernelEval F u d T m Y) ∈ theory M x := by
  have spY := kernelEval_spec ordF hm pk hdeg iy
  have hcode : (code (idealKernel F (identityMat d) d T m) d X ≐
      code (idealKernel F (identityMat d) d T m) d
        (scaleMat (natCode (kernelEval F u d T m Y)) u d one)) ∈ theory M x := by
    ipra_derive [ordF, hm, it := pk.integral, ix, iy, heq, hcY := spY.2]
    have hK := kernel_full ordF (order_ideal ordF) it (le_of_lt hm.andE₁)
    have hcd := RationalCosetCode.code_eq_of_difference hK.andE₁ hK.andE₂.andE₁
      ordF.andE₂.andE₂.andE₂.andE₂ ix iy (integer_zero d one)
      (ipra_chain matEq_trans [
        matSub_congr_matEq heq (matEq_refl Y d one),
        matSub_self Y d one,
        matEq_symm (matMul_zero_right d d one (idealKernel F (identityMat d) d T m))])
    exact hcd.eqTrans hcY
  have hrem := kernelEval_eq_rem_of_code ordF hm pk hdeg ix hcode
  ipra_derive [hm, hrem, hlt := spY.1]
  exact hrem.eqTrans (div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hlt).andE₂

private theorem embedOver_congr_w103 {M : PRAModel} {x : M.V} (p : OrderProgram) {X Y : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (ix : integerRect X p.d one ∈ theory M x) (iy : integerRect Y p.d one ∈ theory M x)
    (heq : matEq X Y p.d one ∈ theory M x) :
    matEq (embedOver p X) (embedOver p Y) p.d one ∈ theory M x := by
  ipra_derive [ordP, ix, iy, heq]
  ipra_rcases OrderProgram.chosen (p := p) ordP as ⟨a, hch, _⟩
  have bf := stage_full ordP a hch (le_refl p.d)
  exact RationalKernelProduct.cancel_left bf.andE₂ (ipra_chain matEq_trans [
    (embedOver_spec ordP ix).andE₂,
    scaleMat_congr_matEq (rationalEq_refl _) heq,
    matEq_symm (embedOver_spec ordP iy).andE₂])

private theorem overEvalW103_power {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m U : PTm 1} (k : PTm 1)
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hU_reg : inRegAlg p.E p.e p.d U ∈ theory M x)
    (hU_int : integerRect U p.d p.d ∈ theory M x) :
    (overEvalW103 p T m (algCoords (power U p.d k) p.e p.d) ≐
      rem (pw (overEvalW103 p T m (algCoords U p.e p.d)) k) m) ∈ theory M x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x := by
    ipra_derive [ordP]; exact OrderProgram.enlarged_data (p := p) ordP
  let X := algCoords U p.e p.d
  let ω := overEvalW103 p T m X
  have ix : integerRect X p.d one ∈ theory M x := by
    ipra_derive [ordP, hU_int]; exact integer_mul hU_int ordP.andE₂.andE₂.andE₁
  have hUX : matEq (regRep p.E p.d X) U p.d p.d ∈ theory M x := by
    ipra_derive [hU_reg]; exact matEq_symm hU_reg
  let col : PTm 2 := algCoords (power (Syn.shift U) (Syn.shift p.d) (var 0)) (Syn.shift p.e) (Syn.shift p.d)
  let ψ : Fm PTm 2 := (overEvalTermW103 p T m col ≐ rem (pw (Syn.shift ω) (var 0)) (Syn.shift m))
  have hsub (t : PTm 1) : ψ.subst (Syn.inst t) =
      (overEvalW103 p T m (algCoords (power U p.d t) p.e p.d) ≐ rem (pw ω t) m) := by
    rw [Fm.subst_eq, subst_overEvalTermW103]
    simp only [col, RationalStarAlgebraTraceForm.subst_algCoords, subst_power, rem, pw, subst_ap2,
      Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero]
  have hbase : ψ.subst (Syn.inst zero) ∈ theory M x := by
    rw [hsub zero]
    have hu_eq : matEq (algCoords (power U p.d zero) p.e p.d) p.e p.d one ∈ theory M x := by
      ipra_derive []
      exact matEq_trans (matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_zero U p.d)))
        (matMul_id_left p.e p.d one)
    have i0 : integerRect (algCoords (power U p.d zero) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, hU_int]
      exact integer_mul (integer_power zero hU_int) ordP.andE₂.andE₂.andE₁
    have ie : integerRect p.e p.d one ∈ theory M x := by
      ipra_derive [ordP]; exact ordP.andE₂.andE₂.andE₁
    have h0 := embedOver_congr_w103 p ordP i0 ie hu_eq
    have ei0 : integerRect (embedOver p (algCoords (power U p.d zero) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, i0]; exact (embedOver_spec ordP i0).andE₁
    have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
      ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
    have hc := kernelEval_congr_w103 ordE hm pk hdeg ei0 eie h0
    have h1 := kernelEval_unit ordE hm pk hdeg
    ipra_derive [hm, hc, h1]
    exact hc.eqTrans (h1.eqTrans
      ((div_mod_of_lt (Common.pos_of_one_le (le_of_lt hm.andE₁)) hm.andE₁).andE₂.eqSymm.eqTrans
        (congrAp2 remF (pw_zero ω).eqSymm (.eqRefl m))))
  have hstep : ∀ t : PTm 1, ψ.subst (Syn.inst t) ∈ theory M x → ψ.subst (Syn.inst (succ t)) ∈ theory M x := by
    intro t ht
    rw [hsub t] at ht
    rw [hsub (succ t)]
    have it : integerRect (algCoords (power U p.d t) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, hU_int]
      exact integer_mul (integer_power t hU_int) ordP.andE₂.andE₂.andE₁
    have ist : integerRect (algCoords (power U p.d (succ t)) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, hU_int]
      exact integer_mul (integer_power (succ t) hU_int) ordP.andE₂.andE₂.andE₁
    have ipr : integerRect (algMul p.E p.d X (algCoords (power U p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix, it]; exact integer_product ordP.andE₂.andE₁ ix it
    have hstep_eq : matEq (algCoords (power U p.d (succ t)) p.e p.d)
        (algMul p.E p.d X (algCoords (power U p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [hUX]
      exact ipra_chain matEq_trans [
        matMul_congr_left p.e p.d p.d one (matEq_of_eq (power_succ U p.d t)),
        matMul_assoc U (power U p.d t) p.e p.d p.d p.d one,
        matMul_congr_left (algCoords (power U p.d t) p.e p.d) p.d p.d one (matEq_symm hUX)]
    have hemb : matEq (embedOver p (algCoords (power U p.d (succ t)) p.e p.d))
        (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power U p.d t) p.e p.d)))
        p.d one ∈ theory M x := by
      have h1 := embedOver_congr_w103 p ordP ist ipr hstep_eq
      have h2 : matEq (embedOver p (algMul p.E p.d X (algCoords (power U p.d t) p.e p.d)))
          (algMul p.enlarged.E p.d (embedOver p X) (embedOver p (algCoords (power U p.d t) p.e p.d)))
          p.d one ∈ theory M x := by
        ipra_derive [ordP, ix, it]; exact embedOver_mul ordP ix it
      ipra_derive [h1, h2]; exact matEq_trans h1 h2
    have eist : integerRect (embedOver p (algCoords (power U p.d (succ t)) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, ist]; exact (embedOver_spec ordP ist).andE₁
    have eiX : integerRect (embedOver p X) p.d one ∈ theory M x := by
      ipra_derive [ordP, ix]; exact (embedOver_spec ordP ix).andE₁
    have eit : integerRect (embedOver p (algCoords (power U p.d t) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, it]; exact (embedOver_spec ordP it).andE₁
    have eipr : integerRect (algMul p.enlarged.E p.d (embedOver p X)
        (embedOver p (algCoords (power U p.d t) p.e p.d))) p.d one ∈ theory M x := by
      ipra_derive [ordE, eiX, eit]; exact integer_product ordE.andE₂.andE₁ eiX eit
    have hc := kernelEval_congr_w103 ordE hm pk hdeg eist eipr hemb
    have hm_ev := kernelEval_mul ordE hm pk hdeg eiX eit
    ipra_derive [hm, hc, hm_ev, ht]
    have hm_pos := Common.pos_of_one_le (le_of_lt hm.andE₁)
    have hrem_t := (congrAp2 remF ht (.eqRefl m)).eqTrans (rem_idempotent hm_pos)
    exact hc.eqTrans (hm_ev.eqTrans
      ((rem_mul_congr_all (.eqRefl (rem ω m)) hrem_t).eqTrans
        (congrAp2 remF ((mul_comm ω (pw ω t)).eqTrans (pw_succ ω t).eqSymm) (.eqRefl m))))
  have hres := term_induction M x ψ trivial hbase hstep k
  rwa [hsub k] at hres

private theorem rem_eq_one_of_unramified_witnesses {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m U K : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcop : (gcd K m ≐ one) ∈ theory M x)
    (hU_reg : inRegAlg p.E p.e p.d U ∈ theory M x)
    (hU_int : integerRect U p.d p.d ∈ theory M x)
    (hU_per : matEq (power U p.d K) (identityMat p.d) p.d p.d ∈ theory M x)
    (hinv : ∀ j, le one j ∈ theory M x → lt j K ∈ theory M x →
      ∃ R, integerRect R p.d p.d ∈ theory M x ∧
        matEq (matMul (matSub (power U p.d j) (identityMat p.d) p.d p.d) R p.d p.d p.d)
          (scaleMat (natCode K) (identityMat p.d) p.d p.d) p.d p.d ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x := by
  have ordE : orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D ∈ theory M x := by
    ipra_derive [ordP]; exact OrderProgram.enlarged_data (p := p) ordP
  let ω := overEvalW103 p T m (algCoords U p.e p.d)
  have hωK : (rem (pw ω K) m ≐ rem one m) ∈ theory M x := by
    have hpow := overEvalW103_power p K ordP hm pk hdeg hU_reg hU_int
    have iUK : integerRect (algCoords (power U p.d K) p.e p.d) p.d one ∈ theory M x := by
      ipra_derive [ordP, hU_int]
      exact integer_mul (integer_power K hU_int) ordP.andE₂.andE₂.andE₁
    have ie : integerRect p.e p.d one ∈ theory M x := by
      ipra_derive [ordP]; exact ordP.andE₂.andE₂.andE₁
    have hper_col : matEq (algCoords (power U p.d K) p.e p.d) p.e p.d one ∈ theory M x := by
      ipra_derive [hU_per]
      exact matEq_trans (matMul_congr_left p.e p.d p.d one hU_per) (matMul_id_left p.e p.d one)
    have hemb := embedOver_congr_w103 p ordP iUK ie hper_col
    have eiUK : integerRect (embedOver p (algCoords (power U p.d K) p.e p.d)) p.d one ∈ theory M x := by
      ipra_derive [ordP, iUK]; exact (embedOver_spec ordP iUK).andE₁
    have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
      ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
    have hc := kernelEval_congr_w103 ordE hm pk hdeg eiUK eie hemb
    have h1 := kernelEval_unit ordE hm pk hdeg
    ipra_derive [hm, hpow, hc, h1]
    exact hpow.eqSymm.eqTrans (hc.eqTrans (h1.eqTrans
      (div_mod_of_lt (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)) hm.andE₁).andE₂.eqSymm))
  have hcop_ω : (gcd ω m ≐ one) ∈ theory M x := by
    ipra_derive [hm, hK, hωK]
    have hm1 := le_trans Common.one_le_two hm.andE₁
    have h1m := (div_mod_of_lt (Common.pos_of_one_le hm1) hm.andE₁).andE₂
    have hg := Gcd.gcd_dvd_all (Γ := [prime m, le one K, rem (pw ω K) m ≐ rem one m]) ω m
    refine .orE (zero_or_succ (gcd ω m)) ?_ ?_
    · have hm0 := (Division.rem_by_zero m).eqSymm.eqTrans
        ((congrAp2 remF (.eqRefl m) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₂)
      exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hm0 hm1.wk) (zero_le _)))
    · refine .orE (zero_or_succ (pred (gcd ω m))) ?_ ?_
      · exact Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      · let Δ2 := (pred (gcd ω m) ≐ succ (pred (pred (gcd ω m)))) ::
          (gcd ω m ≐ succ (pred (gcd ω m))) ::
          [prime m, le one K, rem (pw ω K) m ≐ rem one m]
        have h2g : Δ2 ⊢[PRAAx] le two (gcd ω m) :=
          le_congr (.eqRefl two) (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)).eqSymm
            ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
        have hgm : Δ2 ⊢[PRAAx] gcd ω m ≐ m := prime_eq_of_dvd hm.wk.wk h2g hg.wk.wk.andE₂
        have hm_dvd_w : Δ2 ⊢[PRAAx] rem ω m ≐ zero :=
          (congrAp2 remF (.eqRefl ω) hgm.eqSymm).eqTrans hg.wk.wk.andE₁
        have hk : Δ2 ⊢[PRAAx] K ≐ succ (pred K) := Common.pos_of_one_le hK.wk.wk
        have h0_pow : Δ2 ⊢[PRAAx] rem (pw ω K) m ≐ zero :=
          (congrAp2 remF ((Combinatorics.BinomialTheorem.congrPw (.eqRefl ω) hk).eqTrans
            (pw_succ ω _)) (.eqRefl m)).eqTrans
            ((rem_mul_congr_all (.eqRefl _) (hm_dvd_w.eqTrans (rem_zero m).eqSymm)).eqTrans
              ((congrAp2 remF (mul_zero _) (.eqRefl m)).eqTrans (rem_zero m)))
        exact .botE _ (succ_ne_zero (h1m.wk.wk.eqSymm.eqTrans (hωK.wk.wk.eqSymm.eqTrans h0_pow)))
  let j := AnalyticNumberTheory.Order.ord ω m
  have hj_dvd_K : dvd j K ∈ theory M x := by
    ipra_derive [hm, hcop_ω, hωK]
    exact order_dvd_of_pow hcop_ω (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)) hωK
  have hj_dvd_phi : dvd j (phi m) ∈ theory M x := by
    ipra_derive [hm, hcop_ω]
    exact order_dvd_totient hcop_ω (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁))
  have hj_one : le one j ∈ theory M x := by
    ipra_derive [hK, hj_dvd_K]
    refine .orE (zero_or_succ j) ?_ ?_
    · have hK0 := (Division.rem_by_zero K).eqSymm.eqTrans
        ((congrAp2 remF (.eqRefl K) Prf.hyp0.eqSymm).eqTrans hj_dvd_K.wk)
      exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hK0 hK.wk) (zero_le _)))
    · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (by
        ipra_le!)
  have hj_cong : (rem (pw ω j) m ≐ rem one m) ∈ theory M x := by
    ipra_derive [hm, hcop_ω]
    exact AnalyticNumberTheory.OrderDivides.pow_of_order_dvd hcop_ω
      (Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)) (dvd_refl j)
  have hj_le_K : le j K ∈ theory M x := by
    ipra_derive [hj_dvd_K, hK]
    exact dvd_le_of_pos hj_dvd_K (Common.pos_of_one_le hK)
  have hj_eq_K : (j ≐ K) ∈ theory M x := by
    rcases Foundations.GeneratedModels.mem_or_iff.mp
        (of_derivation (M := M) (x := x) .nil (lt_or_le j K)) with hlt | hge
    · obtain ⟨R, iR, hmul_eq⟩ := hinv j hj_one hlt
      let A_j := matSub (power U p.d j) (identityMat p.d) p.d p.d
      let a_j := algCoords A_j p.e p.d
      let r_j := algCoords R p.e p.d
      let z_j := algCoords (power U p.d j) p.e p.d
      have iUj : integerRect (power U p.d j) p.d p.d ∈ theory M x := by
        ipra_derive [hU_int]; exact integer_power j hU_int
      have iAj : integerRect A_j p.d p.d ∈ theory M x := by
        ipra_derive [iUj]; exact integer_sub_w103 iUj (integer_identity p.d)
      have iaj : integerRect a_j p.d one ∈ theory M x := by
        ipra_derive [ordP, iAj]; exact integer_mul iAj ordP.andE₂.andE₂.andE₁
      have irj : integerRect r_j p.d one ∈ theory M x := by
        ipra_derive [ordP, iR]; exact integer_mul iR ordP.andE₂.andE₂.andE₁
      have izj : integerRect z_j p.d one ∈ theory M x := by
        ipra_derive [ordP, iUj]; exact integer_mul iUj ordP.andE₂.andE₂.andE₁
      have ie : integerRect p.e p.d one ∈ theory M x := by
        ipra_derive [ordP]; exact ordP.andE₂.andE₂.andE₁
      have ha_add_e : matEq (matAdd a_j p.e p.d one) z_j p.d one ∈ theory M x := by
        ipra_derive []
        have h1 : ([] : List (Fm PTm 1)) ⊢[PRAAx] matEq a_j (matSub z_j p.e p.d one) p.d one :=
          matEq_trans
            (matMul_sub_left (power U p.d j) (identityMat p.d) p.e p.d p.d one)
            (matSub_congr_matEq (matEq_refl z_j p.d one) (matMul_id_left p.e p.d one))
        exact matEq_trans (matAdd_congr_matEq h1 (matEq_refl p.e p.d one))
          (matAdd_sub_self_w103 z_j p.e p.d one)
      have iae_sum : integerRect (matAdd a_j p.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [iaj, ie]; exact integer_add iaj ie
      have hsum_emb := embedOver_congr_w103 p ordP iae_sum izj ha_add_e
      have hsum_add : matEq (embedOver p (matAdd a_j p.e p.d one))
          (matAdd (embedOver p a_j) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ordP, iaj, ie]; exact embedOver_add ordP iaj ie
      have eiaj : integerRect (embedOver p a_j) p.d one ∈ theory M x := by
        ipra_derive [ordP, iaj]; exact (embedOver_spec ordP iaj).andE₁
      have eie : integerRect p.enlarged.e p.d one ∈ theory M x := by
        ipra_derive [ordE]; exact ordE.andE₂.andE₂.andE₁
      have eizj : integerRect (embedOver p z_j) p.d one ∈ theory M x := by
        ipra_derive [ordP, izj]; exact (embedOver_spec ordP izj).andE₁
      have hemb_sum : matEq (matAdd (embedOver p a_j) p.enlarged.e p.d one)
          (embedOver p z_j) p.d one ∈ theory M x := by
        ipra_derive [hsum_add, hsum_emb]; exact matEq_trans (matEq_symm hsum_add) hsum_emb
      have hadd_ev := kernelEval_add ordE hm pk hdeg eiaj eie
      have hsum_ev := kernelEval_congr_w103 ordE hm pk hdeg
        (by ipra_derive [eiaj, eie]; exact integer_add eiaj eie) eizj hemb_sum
      have h1_ev := kernelEval_unit ordE hm pk hdeg
      have hz_ev := overEvalW103_power p j ordP hm pk hdeg hU_reg hU_int
      have ha_zero : (overEvalW103 p T m a_j ≐ zero) ∈ theory M x := by
        have hlt_a := (kernelEval_spec ordE hm pk hdeg eiaj).1
        ipra_derive [hm, hadd_ev, hsum_ev, h1_ev, hz_ev, hj_cong, hlt_a]
        have hm1 := le_trans Common.one_le_two hm.andE₁
        have h1m := (div_mod_of_lt (Common.pos_of_one_le hm1) hm.andE₁).andE₂
        have h_eq1 : _ ⊢[PRAAx] rem (overEvalW103 p T m a_j + one) m ≐ one :=
          (congrAp2 remF (congrAdd (.eqRefl _) h1_ev.eqSymm) (.eqRefl m)).eqTrans
            (hadd_ev.eqSymm.eqTrans (hsum_ev.eqTrans (hz_ev.eqTrans (hj_cong.eqTrans h1m))))
        refine .orE (lt_or_le (overEvalW103 p T m a_j + one) m) ?_ ?_
        · refine (fun hseq => ?_)
            ((div_mod_of_lt (Common.pos_of_one_le hm1.wk) Prf.hyp0).andE₂.eqSymm.eqTrans h_eq1.wk)
          ipra_lc (natEq hseq)
        · exact .botE _ (succ_ne_zero (h_eq1.wk.eqSymm.eqTrans
            ((congrAp2 remF
              (le_antisymm (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
                (.eqRefl m) hlt_a.wk) Prf.hyp0)
              (.eqRefl m)).eqTrans
              (dvd_of_multiple (Common.mul_one_right m).eqSymm))))
      have ha_reg : matEq (regRep p.E p.d a_j) A_j p.d p.d ∈ theory M x := by
        ipra_derive [ordP, hU_reg]
        have hUj_reg := RationalMatrixValuation.regular_power j ordP.andE₁.andE₁.andE₁ hU_reg
        exact matEq_symm (inRegAlg_sub hUj_reg (inRegAlg_id p.E p.e p.d ordP.andE₁.andE₁.andE₁))
      have hprod_eq : matEq (algMul p.E p.d a_j r_j)
          (scaleMat (natCode K) p.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ha_reg, hmul_eq]
        exact ipra_chain matEq_trans [
          matMul_congr_left r_j p.d p.d one ha_reg,
          matEq_symm (matMul_assoc A_j R p.e p.d p.d p.d one),
          matMul_congr_left p.e p.d p.d one hmul_eq,
          scaleMat_mul_right (natCode K) (identityMat p.d) p.e p.d p.d one,
          scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left p.e p.d one)]
      have ipr : integerRect (algMul p.E p.d a_j r_j) p.d one ∈ theory M x := by
        ipra_derive [ordP, iaj, irj]; exact integer_product ordP.andE₂.andE₁ iaj irj
      have isc : integerRect (scaleMat (natCode K) p.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ordP]; exact integer_scale K ordP.andE₂.andE₂.andE₁
      have hemb_p1 := embedOver_congr_w103 p ordP ipr isc hprod_eq
      have hemb_p2 : matEq (embedOver p (algMul p.E p.d a_j r_j))
          (algMul p.enlarged.E p.d (embedOver p a_j) (embedOver p r_j)) p.d one ∈ theory M x := by
        ipra_derive [ordP, iaj, irj]; exact embedOver_mul ordP iaj irj
      have hemb_sc : matEq (embedOver p (scaleMat (natCode K) p.e p.d one))
          (scaleMat (natCode K) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ordP, ie]; exact embedOver_scale K ordP ie
      have eirj : integerRect (embedOver p r_j) p.d one ∈ theory M x := by
        ipra_derive [ordP, irj]; exact (embedOver_spec ordP irj).andE₁
      have eipr : integerRect (algMul p.enlarged.E p.d (embedOver p a_j) (embedOver p r_j))
          p.d one ∈ theory M x := by
        ipra_derive [ordE, eiaj, eirj]; exact integer_product ordE.andE₂.andE₁ eiaj eirj
      have eisc : integerRect (scaleMat (natCode K) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [ordE]; exact integer_scale K ordE.andE₂.andE₂.andE₁
      have hmul_emb : matEq (algMul p.enlarged.E p.d (embedOver p a_j) (embedOver p r_j))
          (scaleMat (natCode K) p.enlarged.e p.d one) p.d one ∈ theory M x := by
        ipra_derive [hemb_p1, hemb_p2, hemb_sc]
        exact matEq_trans (matEq_symm hemb_p2) (matEq_trans hemb_p1 hemb_sc)
      have hcev := kernelEval_congr_w103 ordE hm pk hdeg eipr eisc hmul_emb
      have hmev := kernelEval_mul ordE hm pk hdeg eiaj eirj
      have hsev := kernelEval_natScalar K ordE hm pk hdeg
      have hK_zero : (rem K m ≐ zero) ∈ theory M x := by
        ipra_derive [hm, hcev, hmev, hsev, ha_zero]
        have h1 := hsev.eqSymm.eqTrans (hcev.eqSymm.eqTrans hmev)
        exact h1.eqTrans ((rem_mul_congr_all (congrAp2 remF ha_zero (.eqRefl m)) (.eqRefl _)).eqTrans
          ((congrAp2 remF (zero_mul _) (.eqRefl m)).eqTrans (rem_zero m)))
      ipra_derive [hm, hcop, hK_zero]
      have hm_dvd_1 : _ ⊢[PRAAx] dvd m one :=
        dvd_congr hcop (gcd_greatest_of_dvd hK_zero (dvd_refl m))
      have hm_le_1 : _ ⊢[PRAAx] le m one :=
        dvd_le_of_pos hm_dvd_1 (Common.pos_of_one_le (le_refl one))
      exact .botE _ (lt_irrefl _ _ (lt_of_le_of_lt hm_le_1 hm.andE₁))
    · exact ipra_fact [hj_le_K, hge] => le_antisymm hj_le_K hge
  have hK_dvd_phi : dvd K (phi m) ∈ theory M x := by
    ipra_derive [hj_eq_K, hj_dvd_phi]
    exact (congrAp2 remF (.eqRefl (phi m)) hj_eq_K).eqSymm.eqTrans hj_dvd_phi
  ipra_derive [hm, hK, hK_dvd_phi]
  have hm_pos := Common.pos_of_one_le (le_trans Common.one_le_two hm.andE₁)
  have hphi_eq : _ ⊢[PRAAx] phi m ≐ pred m :=
    (AnalyticNumberTheory.Radical.phi_prime hm).eqTrans
      ((congrMonus hm_pos (.eqRefl one)).eqTrans ((succ_monus_succ _ zero).eqTrans (monus_zero _)))
  have hK_pred : _ ⊢[PRAAx] dvd K (pred m) :=
    (congrAp2 remF hphi_eq.eqSymm (.eqRefl K)).eqTrans hK_dvd_phi
  have hm_eq : _ ⊢[PRAAx] m ≐ one + K * quo (pred m) K :=
    hm_pos.eqTrans ((congrSucc (factor_of_dvd hK_pred)).eqTrans (by ipra_ring))
  exact (congrAp2 remF hm_eq (.eqRefl K)).eqTrans (rem_add_mul one K (quo (pred m) K))

private theorem power_id_w103 {n : ℕ} {Γ : List (Fm PTm n)} (N k : PTm n) :
    Γ ⊢[PRAAx] matEq (power (identityMat N) N k) (identityMat N) N N := by
  ipra_binduct k using [subst_matEq, subst_power, subst_identityMat]
  · exact matEq_of_eq (power_zero (identityMat N) N)
  · ipra_step [ih] using [subst_matEq, subst_power, subst_identityMat]
    ipra_scope j sh Δ
    exact ipra_chain matEq_trans [
      matEq_of_eq (power_succ (identityMat (sh N)) (sh N) j),
      matMul_congr_right (identityMat (sh N)) (sh N) (sh N) (sh N) ih,
      matMul_id_left (identityMat (sh N)) (sh N) (sh N)]

/-- Cutoff-free Frobenius congruence `rem m K ≐ rem one K` on any `OrderProgram`
carrying an `integralCycle` of order `K ≥ 1`, at EVERY unramified prime `gcd K m ≐ one`. -/
theorem rem_eq_one_of_integralCycle_unramified {M : PRAModel} {x : M.V}
    (p : OrderProgram) {T m U K : PTm 1}
    (ordP : orderData p.E p.e p.d p.D ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcop : (gcd K m ≐ one) ∈ theory M x)
    (hcyc : integralCycle p.E p.e U p.d K ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x :=
  rem_eq_one_of_unramified_witnesses p ordP hm pk hdeg hK hcop
    (ipra_fact [hcyc] => hcyc.andE₁)
    (ipra_fact [hcyc] => hcyc.andE₂.andE₁)
    (ipra_fact [hcyc] => hcyc.andE₂.andE₂.andE₁)
    fun j hj1 hjK =>
      ⟨cycleDerivativeInverse (power U p.d j) p.d K,
       ipra_fact [hcyc] => cycleDerivativeInverse_integer K (integer_power j hcyc.andE₂.andE₁),
       ipra_fact [hcyc, hj1, hjK] => integralCycle_sub_mul_derivativeInverse hcyc hj1 hjK⟩

/-- Cutoff-free Frobenius congruence `rem m K ≐ rem one K` on any degree-`N`
block-shift extension `p` over `q` carrying a base `integralCycle q.E q.e U q.d K`,
at EVERY unramified prime `gcd K m ≐ one`. -/
theorem rem_eq_one_of_blockShift_integralCycle_unramified {M : PRAModel} {x : M.V}
    (p q : OrderProgram) {B N T m U K : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcop : (gcd K m ≐ one) ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d K ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x := by
  let y := algCoords U q.e q.d
  let Up := regRep p.E p.d (matMul (inclusion N q.d) y p.d q.d one)
  have hUp_eq : matEq Up (matKron (identityMat N) U N N q.d q.d) p.d p.d ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN, dim, htab, hcyc]
    have h1 := blockShift_firstBlock_regular y hN ord_q.andE₂.andE₂.andE₂.andE₂ dim
      ord_p.andE₁.andE₁ ord_q.andE₁.andE₁ htab
    exact matEq_trans h1 (by
      ipra_rw [dim] using [subst_matEq, subst_matKron, subst_identityMat]
      exact matKron_congr_matEq (matEq_refl (identityMat N) N N) (matEq_symm hcyc.andE₁))
  have hUp_reg : inRegAlg p.E p.e p.d Up ∈ theory M x := by
    ipra_derive [ord_p]; exact inRegAlg_regRep p.E p.e p.d _ ord_p.andE₁.andE₁.andE₁
  have hUp_int : integerRect Up p.d p.d ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN, dim, hcyc]
    have iy := integer_mul hcyc.andE₂.andE₁ ord_q.andE₂.andE₂.andE₁
    exact integer_regular ord_p.andE₂.andE₁ (integer_mul (inclusion_integer hN dim) iy)
  have hpow_kron (k : PTm 1) :
      matEq (power Up p.d k) (matKron (identityMat N) (power U q.d k) N N q.d q.d) p.d p.d
        ∈ theory M x := by
    ipra_derive [hUp_eq, dim]
    have h1 := power_of_matEq k hUp_eq
    refine matEq_trans h1 ?_
    ipra_rw [dim] using [subst_matEq, subst_power, subst_matKron, subst_identityMat]
    exact matEq_trans (power_matKron (identityMat N) U N q.d k)
      (matKron_congr_matEq (power_id_w103 N k) (matEq_refl (power U q.d k) q.d q.d))
  have hUp_per : matEq (power Up p.d K) (identityMat p.d) p.d p.d ∈ theory M x := by
    have hk := hpow_kron K
    ipra_derive [hk, dim, hcyc]
    have hper_kron := matEq_trans
      (matKron_congr_matEq (matEq_refl (identityMat N) N N) hcyc.andE₂.andE₂.andE₁)
      (matKron_id N q.d)
    refine matEq_trans hk ?_
    ipra_rw [dim] using [subst_matEq, subst_matKron, subst_identityMat]
    exact hper_kron
  refine rem_eq_one_of_unramified_witnesses p ord_p hm pk hdeg hK hcop hUp_reg hUp_int hUp_per ?_
  intro j hj1 hjK
  let A_j := matSub (power U q.d j) (identityMat q.d) q.d q.d
  let R_q := cycleDerivativeInverse (power U q.d j) q.d K
  have iR_q : integerRect R_q q.d q.d ∈ theory M x :=
    ipra_fact [hcyc] => cycleDerivativeInverse_integer K (integer_power j hcyc.andE₂.andE₁)
  let R_p := matKron (identityMat N) R_q N N q.d q.d
  have iR_p : integerRect R_p p.d p.d ∈ theory M x := by
    ipra_derive [dim, iR_q]
    have h := integer_kron (integer_identity N) iR_q
    ipra_rw [dim] using [subst_integerRect]
    exact h
  have hmul_eq : matEq (matMul (matSub (power Up p.d j) (identityMat p.d) p.d p.d) R_p p.d p.d p.d)
      (scaleMat (natCode K) (identityMat p.d) p.d p.d) p.d p.d ∈ theory M x := by
    have hk := hpow_kron j
    have hright : matEq (matMul A_j R_q q.d q.d q.d)
        (scaleMat (natCode K) (identityMat q.d) q.d q.d) q.d q.d ∈ theory M x :=
      ipra_fact [hcyc, hj1, hjK] => integralCycle_sub_mul_derivativeInverse hcyc hj1 hjK
    ipra_derive [hk, dim, hright]
    refine matEq_trans
      (matMul_congr_left R_p p.d p.d p.d
        (matSub_congr_matEq hk (matEq_refl (identityMat p.d) p.d p.d))) ?_
    ipra_rw [dim] using [subst_matEq, subst_matMul, subst_matSub, subst_matKron,
      subst_scaleMat, subst_identityMat]
    exact ipra_chain matEq_trans [
      matMul_congr_left R_p (N * q.d) (N * q.d) (N * q.d)
        (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm (matKron_id N q.d))),
      matMul_congr_left R_p (N * q.d) (N * q.d) (N * q.d)
        (matEq_symm (matKron_sub_right (identityMat N) (power U q.d j) (identityMat q.d) N N q.d q.d)),
      RationalKroneckerProduct.matMul_matKron (identityMat N) A_j (identityMat N) R_q
        N N N q.d q.d q.d,
      matKron_congr_matEq (matMul_id_left (identityMat N) N N) hright,
      matKron_scale_right (natCode K) (identityMat N) (identityMat q.d) N N q.d q.d,
      scaleMat_congr_matEq (rationalEq_refl _) (matKron_id N q.d)]
  exact ⟨R_p, iR_p, hmul_eq⟩

/-- Cutoff-free joint Frobenius congruence AND Euler $N$-th power-residue splitting
on any degree-`N` (`N ≥ 2`, `N ∣ K`) block-shift extension `p` over `q`, assuming only
`gcd K m ≐ one` and `gcd a₀ m ≐ one`. -/
theorem blockShift_unramified_joint_frob_and_nthPower_residue {M : PRAModel} {x : M.V}
    (p q : OrderProgram) {B N T m U K a₀ : PTm 1}
    (ord_p : orderData p.E p.e p.d p.D ∈ theory M x)
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (hdvdN : dvd N K ∈ theory M x)
    (dim : (p.d ≐ N * q.d) ∈ theory M x)
    (htab : isBlockShiftTable p.E q.E B N q.d p.d ∈ theory M x)
    (hep : matEq p.e (matMul (inclusion N q.d) q.e p.d q.d one) p.d one ∈ theory M x)
    (hB_col : matEq (matMul B q.e q.d q.d one) (scaleMat (natCode a₀) q.e q.d one) q.d one
      ∈ theory M x)
    (hm : prime m ∈ theory M x)
    (pk : PrimeKernel M x p.enlarged.E p.d m T)
    (hdeg : (kernelDegree p.enlarged.E (identityMat p.d) p.d T m ≐ m) ∈ theory M x)
    (hK : le one K ∈ theory M x)
    (hcopK : (gcd K m ≐ one) ∈ theory M x)
    (hcopa : (gcd a₀ m ≐ one) ∈ theory M x)
    (hcyc : integralCycle q.E q.e U q.d K ∈ theory M x) :
    (rem m K ≐ rem one K) ∈ theory M x ∧
    (rem m N ≐ rem one N) ∈ theory M x ∧
    (rem (pw a₀ (quo (pred m) N)) m ≐ rem one m) ∈ theory M x := by
  have hN1 : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have hfrobK := rem_eq_one_of_blockShift_integralCycle_unramified p q ord_p ord_q hN1 dim htab
    hm pk hdeg hK hcopK hcyc
  have hfrobN : (rem m N ≐ rem one N) ∈ theory M x :=
    ipra_fact [hdvdN, hfrobK] =>
      (rem_rem_of_factor (factor_of_dvd hdvdN)).eqSymm.eqTrans
        ((congrAp2 remF hfrobK (.eqRefl N)).eqTrans (rem_rem_of_factor (factor_of_dvd hdvdN)))
  have iY : integerRect (blockShiftGenerator N q.d p.d q.e) p.d one ∈ theory M x := by
    ipra_derive [ord_q, hN2, dim]
    exact blockShiftGenerator_integer hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim ord_q.andE₂.andE₂.andE₁
  have hroot : matEq
      (algCoords (power (regRep p.E p.d (blockShiftGenerator N q.d p.d q.e)) p.d N) p.e p.d)
      (scaleMat (natCode a₀) p.e p.d one) p.d one ∈ theory M x := by
    ipra_derive [ord_p, ord_q, hN2, dim, htab, hep, hB_col]
    exact blockShiftGenerator_nthPower_scalar hN2 ord_q.andE₂.andE₂.andE₂.andE₂ dim
      ord_p.andE₁.andE₁ ord_q.andE₁.andE₁ htab hep hB_col
  have ⟨hres, _⟩ := euler_nthPower_residue_of_enlarged_root p ord_p hm pk hdeg hN1 hcopa iY hroot hfrobN
  exact ⟨hfrobK, hfrobN, hres⟩

end UnramifiedDegreeOneFrobenius

-- ============================================================================
-- Section 3: Conductor specializations & B₀ := L orbit-locking upgrades
-- ============================================================================

section ConductorUnramifiedSpecializations

private theorem rem_eq_one_of_dvd_w103 {n : ℕ} {Γ : List (Fm PTm n)} {m K r : PTm n}
    (hrK : Γ ⊢[PRAAx] dvd r K) (hremK : Γ ⊢[PRAAx] rem m K ≐ rem one K) :
    Γ ⊢[PRAAx] rem m r ≐ rem one r :=
  (rem_rem_of_factor (factor_of_dvd hrK)).eqSymm.eqTrans
    ((congrAp2 remF hremK (.eqRefl r)).eqTrans (rem_rem_of_factor (factor_of_dvd hrK)))

private theorem gcd_one_of_rem_one_w103 {n : ℕ} {Γ : List (Fm PTm n)} {r m : PTm n}
    (hr1 : Γ ⊢[PRAAx] le one r) (_hm1 : Γ ⊢[PRAAx] le one m)
    (hrem : Γ ⊢[PRAAx] rem m r ≐ rem one r) :
    Γ ⊢[PRAAx] gcd r m ≐ one := by
  have hg := Gcd.gcd_dvd_all (Γ := Γ) r m
  refine .orE (zero_or_succ (gcd r m)) ?_ ?_
  · have hr0 := (Division.rem_by_zero r).eqSymm.eqTrans
      ((congrAp2 remF (.eqRefl r) Prf.hyp0.eqSymm).eqTrans hg.wk.andE₁)
    exact .botE _ (succ_ne_zero (le_antisymm (le_congr (.eqRefl _) hr0 hr1.wk) (zero_le _)))
  · let Δ1 := (gcd r m ≐ succ (pred (gcd r m))) :: Γ
    have hg1 : Δ1 ⊢[PRAAx] gcd r m ≐ succ (pred (gcd r m)) := Prf.hyp0
    have hgr : Δ1 ⊢[PRAAx] dvd (gcd r m) r := hg.wk.andE₁
    have hgm : Δ1 ⊢[PRAAx] dvd (gcd r m) m := hg.wk.andE₂
    have h1g : Δ1 ⊢[PRAAx] dvd (gcd r m) one := by
      have hm_eq : Δ1 ⊢[PRAAx] rem m (gcd r m) ≐ rem one (gcd r m) :=
        (rem_rem_of_factor (factor_of_dvd hgr)).eqSymm.eqTrans
          ((congrAp2 remF hrem.wk (.eqRefl (gcd r m))).eqTrans (rem_rem_of_factor (factor_of_dvd hgr)))
      exact hm_eq.eqSymm.eqTrans hgm
    have hle1 : Δ1 ⊢[PRAAx] le (gcd r m) one :=
      dvd_le_of_pos h1g (Common.pos_of_one_le (le_refl one))
    have hge1 : Δ1 ⊢[PRAAx] le one (gcd r m) :=
      le_congr (.eqRefl one) hg1.eqSymm (by
        ipra_le!)
    exact le_antisymm hle1 hge1

private theorem lt_of_two_add_le_w103 {n : ℕ} {Γ : List (Fm PTm n)} {B m : PTm n}
    (h : Γ ⊢[PRAAx] le (two + B) m) : Γ ⊢[PRAAx] lt B m := by
  unfold lt
  have h1 : Γ ⊢[PRAAx] succ B ≐ one + B :=
    ((add_succ B zero).eqTrans (congrSucc (add_zero B))).eqSymm.eqTrans (add_comm B one)
  have h2 : Γ ⊢[PRAAx] le (one + B) (two + B) :=
    add_le_add_right B Common.one_le_two
  exact le_trans (le_congr h1.eqSymm (.eqRefl (two + B)) h2) h

/-- Cutoff-free degree-1 Frobenius congruence on `(cyclotomicOrder L).enlarged`
for every unramified prime `gcd L m ≐ one` and every divisor `r ∣ L` (`1 ≤ r`). -/
theorem Conductor.cyclotomicOrder_unramified_frob_mod_one {M : PRAModel} {x : M.V} {L r T m : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (pk : PrimeKernel M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d m T)
    (hm : prime m ∈ theory M x)
    (hdeg : (kernelDegree (cyclotomicOrder L).enlarged.E
      (identityMat (cyclotomicOrder L).enlarged.d) (cyclotomicOrder L).enlarged.d T m ≐ m)
      ∈ theory M x)
    (hcopL : (gcd L m ≐ one) ∈ theory M x) :
    (rem m L ≐ rem one L) ∈ theory M x ∧
    (gcd r m ≐ one) ∈ theory M x ∧
    (rem m r ≐ rem one r) ∈ theory M x := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_q := c.cyclotomic_order
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  have hremL := rem_eq_one_of_integralCycle_unramified (cyclotomicOrder L) ord_q hm pk hdeg hL hcopL cyc
  have hremr := ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_w103 hrL hremL
  have hcopr := ipra_fact [hr1, hm, hremr] =>
    gcd_one_of_rem_one_w103 hr1 (le_trans Common.one_le_two hm.andE₁) hremr
  exact ⟨hremL, hcopr, hremr⟩

/-- Cutoff-free degree-1 Frobenius congruence on `(radicalOrder N L A).enlarged`
for every unramified prime `gcd L m ≐ one` and every divisor `r ∣ L` (`1 ≤ r`). -/
theorem Conductor.radicalOrder_unramified_frob_mod_one {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig r T m : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvdN : dvd N L ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (pk : PrimeKernel M x (radicalOrder N L A).enlarged.E (radicalOrder N L A).enlarged.d m T)
    (hm : prime m ∈ theory M x)
    (hdeg : (kernelDegree (radicalOrder N L A).enlarged.E
      (identityMat (radicalOrder N L A).enlarged.d) (radicalOrder N L A).enlarged.d T m ≐ m)
      ∈ theory M x)
    (hcopL : (gcd L m ≐ one) ∈ theory M x) :
    (rem m L ≐ rem one L) ∈ theory M x ∧
    (gcd r m ≐ one) ∈ theory M x ∧
    (rem m r ≐ rem one r) ∈ theory M x := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have ord_q := c.cyclotomic_order
  have ord_p := c.radicalOrder_orderData hL3 hdvdN hN fldΩ hr_a hA_int hA_det hφ hω hresp
    hSig_unit hSig_ζ hSig_ω_pow
  have htab : isBlockShiftTable (radicalOrder N L A).E (cyclotomicOrder L).E
      (op L A) N (phi L) (N * phi L) ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  have hremL := rem_eq_one_of_blockShift_integralCycle_unramified
    (radicalOrder N L A) (cyclotomicOrder L)
    ord_p ord_q hN (of_derivation .nil (.eqRefl _)) htab hm pk hdeg hL hcopL cyc
  have hremr := ipra_fact [hrL, hremL] => rem_eq_one_of_dvd_w103 hrL hremL
  have hcopr := ipra_fact [hr1, hm, hremr] =>
    gcd_one_of_rem_one_w103 hr1 (le_trans Common.one_le_two hm.andE₁) hremr
  exact ⟨hremL, hcopr, hremr⟩

/-- Cutoff-free joint Frobenius congruence and Euler $N$-th power-residue splitting
on `(radicalOrder N L A).enlarged` under only `gcd L m ≐ one` and `gcd a₀ m ≐ one`. -/
theorem Conductor.radicalOrder_unramified_joint_frob_and_nthPower_residue {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig a₀ T m : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvdN : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hA_scalar : matEq (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one)
      (scaleMat (natCode a₀) (stdCol (phi L) zero) (phi L) one) (phi L) one ∈ theory M x)
    (pk : PrimeKernel M x (radicalOrder N L A).enlarged.E (radicalOrder N L A).enlarged.d m T)
    (hm : prime m ∈ theory M x)
    (hdeg : (kernelDegree (radicalOrder N L A).enlarged.E
      (identityMat (radicalOrder N L A).enlarged.d) (radicalOrder N L A).enlarged.d T m ≐ m)
      ∈ theory M x)
    (hcopL : (gcd L m ≐ one) ∈ theory M x)
    (hcopa : (gcd a₀ m ≐ one) ∈ theory M x) :
    (rem m L ≐ rem one L) ∈ theory M x ∧
    (rem m N ≐ rem one N) ∈ theory M x ∧
    (rem (pw a₀ (quo (pred m) N)) m ≐ rem one m) ∈ theory M x := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hN1 : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans Common.one_le_two hN2
  have ord_q := c.cyclotomic_order
  have ord_p := c.radicalOrder_orderData hL3 hdvdN hN1 fldΩ hr_a hA_int hA_det hφ hω hresp
    hSig_unit hSig_ζ hSig_ω_pow
  have htab : isBlockShiftTable (radicalOrder N L A).E (cyclotomicOrder L).E
      (op L A) N (phi L) (N * phi L) ∈ theory M x :=
    ipra_fact [hL] => radicalOrder_isBlockShiftTable N L A hL
  have hep : matEq (radicalOrder N L A).e
      (matMul (inclusion N (phi L)) (cyclotomicOrder L).e (N * phi L) (phi L) one)
      (N * phi L) one ∈ theory M x :=
    ipra_fact [hN1, hL] => radicalOrder_unit_eq_inclusion hN1 hL
  have cyc := c.primitive_cycle (of_derivation .nil (dvd_refl L))
  exact blockShift_unramified_joint_frob_and_nthPower_residue
    (radicalOrder N L A) (cyclotomicOrder L)
    ord_p ord_q hN2 hdvdN (of_derivation .nil (.eqRefl _)) htab hep hA_scalar
    hm pk hdeg hL hcopL hcopa cyc

/-- `htag_one`-free `EulerProjection` at `F₀ := modResidueTag r` (`1 ≤ r`, `r ∣ L`)
with the cutoff lowered all the way down to `B₀ := L`. -/
theorem Conductor.radicalOrder_eulerProjection_modResidueTag_at_L
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r))
    (hr : dvd r k_q ∈ theory M x) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) L N := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  exact c.radicalOrder_eulerProjection hL3 hdvd hN fldΩ hr_a hA_int hA_det hφ hω hresp
    hSig_unit hSig_ζ hSig_ω_pow pres_q t hr fun pk hm hdeg hge => by
      have hcopL := ipra_fact [hm, hL, hge] => coprime_of_pos_lt_prime hm hL (lt_of_two_add_le_w103 hge)
      have ⟨_, hcop, hrem⟩ := c.radicalOrder_unramified_frob_mod_one hL3 hdvd hN fldΩ hr_a
        hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hr1 hrL pk hm hdeg hcopL
      exact ⟨hcop, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩

/-- `htag_one`-free unimodular residue-tag orbit locking at `B₀ := L`. -/
theorem Conductor.radicalOrder_unimodular_orbit_locks_modResidueTag_at_L
    {M : PRAModel} {x : M.V} {N L A Ω aΩ r_a ζ ω Sig k_q r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (iinv : integerRect (kummerLagrangeInv (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L))
      (N * phi L) one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r))
    (hr : dvd r k_q ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans Common.one_le_two hN2
  exact c.radicalOrder_unimodular_orbit_locks_residueTag (B₀ := L)
    hL3 hdvd hN2 fldΩ hr_a hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow iinv pres_q t hr
    (fun pk hm hdeg hge => by
      have hcopL := ipra_fact [hm, hL, hge] => coprime_of_pos_lt_prime hm hL (lt_of_two_add_le_w103 hge)
      have ⟨_, hcop, hrem⟩ := c.radicalOrder_unramified_frob_mod_one hL3 hdvd hN fldΩ hr_a
        hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hr1 hrL pk hm hdeg hcopL
      exact ⟨hcop, by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩)
    ha hb

/-- `htag_one`-free coprime-auxiliary residue-tag orbit locking at `B₀ := L`. -/
theorem Conductor.radicalOrder_coprime_orbit_locks_modResidueTag_at_L
    {M : PRAModel} {x : M.V}
    {N L A Ω aΩ r_a ζ ω Sig α₂ δ₂ q₂ k_q r a b : PTm 1}
    (c : Conductor M x L)
    (hL3 : le (succ two) L ∈ theory M x)
    (hdvd : dvd N L ∈ theory M x)
    (hN2 : le two N ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hr_a : le one r_a ∈ theory M x)
    (hA_int : integerRows A (phi L) zero ∈ theory M x)
    (hA_det : nonzero (determinant (op L A) (phi L)) ∈ theory M x)
    (hφ : (lt one (phi L) ⟶
      matEq (matMul (power (regRep Ω r_a ζ) r_a (phi L)) aΩ r_a r_a one)
        (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L)) (lastPower L) r_a (phi L) one)
        r_a one) ∈ theory M x)
    (hω : matEq (matMul (power (regRep Ω r_a ω) r_a N) aΩ r_a r_a one)
      (matMul (rectKrylov (regRep Ω r_a ζ) aΩ r_a (phi L))
        (matMul (op L A) (stdCol (phi L) zero) (phi L) (phi L) one) r_a (phi L) one)
      r_a one ∈ theory M x)
    (hresp : respects Ω Sig r_a ∈ theory M x)
    (hSig_unit : matEq (matMul Sig aΩ r_a r_a one) aΩ r_a one ∈ theory M x)
    (hSig_ζ : matEq (matMul Sig ζ r_a r_a one) ζ r_a one ∈ theory M x)
    (hSig_ω_pow : matEq (matMul Sig ω r_a r_a one)
      (matMul (power (regRep Ω r_a ζ) r_a (quo L N)) ω r_a r_a one) r_a one ∈ theory M x)
    (hq₂ : le one q₂ ∈ theory M x)
    (hcop : (gcd (kummerLagrangeScale (op L A)
      (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L) (N * phi L)) q₂ ≐ one)
      ∈ theory M x)
    (iα₂ : integerRect α₂ (N * phi L) one ∈ theory M x)
    (iδ₂ : integerRect δ₂ (N * phi L) one ∈ theory M x)
    (hval₂ : let p := radicalOrder N L A
      matEq (algMul p.E p.d δ₂
        (lagrangeProd p.E p.e
          (blockPowerAction (regRep (cyclotomicOrder L).E (phi L) (primitiveCol L N)) N (phi L))
          p.d α₂ (pred N)))
        (scaleMat (natCode q₂) p.e p.d one) p.d one ∈ theory M x)
    (pres_q : ClassPresentations M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.e
      (cyclotomicOrder L).enlarged.d (cyclotomicOrder L).enlarged.D k_q)
    (hr1 : le one r ∈ theory M x)
    (hrL : dvd r L ∈ theory M x)
    (t : NormTag M x (cyclotomicOrder L).enlarged.E (cyclotomicOrder L).enlarged.d r (modResidueTag r))
    (hr : dvd r k_q ∈ theory M x)
    (ha : (cyclotomicOrder L).enlarged.Active M x a)
    (hb : (cyclotomicOrder L).enlarged.Active M x b) :
    let p := radicalOrder N L A
    let q := cyclotomicOrder L
    let U := regRep q.E (phi L) (primitiveCol L N)
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N (phi L))) (projection N (phi L)) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q (modResidueTag r)
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have hL : le one L ∈ theory M x :=
    ipra_fact [hL3] => le_trans (by ipra_le! : _ ⊢[PRAAx] le one (succ two)) hL3
  have hN : le one N ∈ theory M x :=
    ipra_fact [hN2] => le_trans Common.one_le_two hN2
  exact c.radicalOrder_coprime_orbit_locks_residueTag (B₀ := L)
    hL3 hdvd hN2 fldΩ hr_a hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow
    hq₂ hcop iα₂ iδ₂ hval₂ pres_q t hr
    (fun pk hm hdeg hge => by
      have hcopL := ipra_fact [hm, hL, hge] => coprime_of_pos_lt_prime hm hL (lt_of_two_add_le_w103 hge)
      have ⟨_, hcop', hrem⟩ := c.radicalOrder_unramified_frob_mod_one hL3 hdvd hN fldΩ hr_a
        hA_int hA_det hφ hω hresp hSig_unit hSig_ζ hSig_ω_pow hr1 hrL pk hm hdeg hcopL
      exact ⟨hcop', by rwa [inst2_modResidueTag, inst2_modResidueTag]⟩)
    ha hb

end ConductorUnramifiedSpecializations

end LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors
