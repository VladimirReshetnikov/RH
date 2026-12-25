import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.BlockShiftTableConstruction

/-! # Closed-form Kummer Lagrange product, inverse, and internal Galois twist

For any degree-`N` (`N ≥ 2`) block-shift radical table `E` over a commutative base
rational algebra `(F, stdCol h zero, h)` with carry `B ∈ RegAlg F` and cyclic
base operator `U ∈ RegAlg F`, let `θ := block N h one · stdCol h zero` be the
radical generator and `S := blockPowerAction U N h` be the block-diagonal action:

1. **Section 1 (`KummerLagrangeProduct`)**:
   - `diffProd U h k := ∏_{j=1}^k (I_h - U^j)` (`rec2`, `[irreducible]`), with
     `diffProd_zero`, `diffProd_succ`, `diffProd_inRegAlg`, `diffProd_integer`,
     and `diffProd_leftInv_of_freePowers` (left-invertibility for `k < N` under
     `freePowers U h N`).
   - `blockShift_algMul_block_one` and the closed-form Lagrange product identity
     `blockShift_lagrangeProd_theta`:
     `lagrangeProd E (stdCol d zero) S d θ k ≈ block N h k · (diffProd U h k · stdCol h zero)`
     for every `k < N`.
2. **Section 2 (`KummerLagrangeInverse`)**:
   - Explicit rational left inverse `kummerLagrangeInv B U N h` in `E`.
   - `blockShift_lagrangeProd_theta_mul_inv` and table-free
     `blockShiftTable_lagrangeProd_theta_mul_inv`: under `freePowers U h N` and
     `nonzero (determinant B h)`, `algMul E d (kummerLagrangeInv B U N h)
     (lagrangeProd E (stdCol d zero) S d θ (pred N)) ≈ stdCol d zero`.
3. **Section 3 (`InternalKummerTwist`)**:
   - `blockShift_internal_kummer_twist`: proves that `Sig := blockPowerAction U N h`,
     `D := diagBasePower U N h one`, `W := regRep E d θ`, and `J₀ := inclusion N h`
     satisfy all four Kummer twist equations (`Sig · J₀ ≈ J₀`, `D · J₀ ≈ J₀ · U`,
     `D · W ≈ W · D`, `Sig · W ≈ (W · D) · Sig`) directly inside `E`.
   - `blockShiftTable_internal_kummer_twist` (table-free specialization).

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (zeroMat subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (commutes power subst_power power_zero power_succ freePowers freePowers_at)
open LeanProofs.IPRA.Analysis.RationalFirstBlock
  (block subst_block inclusion subst_inclusion)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks
  (integerRect subst_integerRect integer_add integer_identity integer_mul integer_neg integer_power)
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron subst_matKron matMul_matKron matKron_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat matEq subst_matEq matEq_of_eq matEq_refl matEq_symm
   matEq_trans matMul subst_matMul matMul_assoc matMul_congr_left matMul_congr_right
   matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_right matSub subst_matSub matSub_anti matSub_congr_matEq matSub_self)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular (matNeg_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_neg_left matMul_neg_right matNeg_neg)
open LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul subst_algMul inRegAlg subst_inRegAlg inRegAlg_ratInv isCommRatAlg subst_isCommRatAlg
   regRep subst_regRep regRep_algMul regRep_comm regRep_congr_matEq regRep_sub stdCol subst_stdCol)

-- ============================================================================
-- Section 1: Closed-form Kummer Lagrange product
-- ============================================================================

section KummerLagrangeProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem div_mod_self_k {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (quo N N ≐ one) ⋏ (rem N N ≐ zero) :=
  div_mod_unique_at (Common.pos_of_one_le hN)
    (by ipra_ring : Γ ⊢[PRAAx] N ≐ N * one + zero) hN

private theorem stdCol_congr_idx_w (d : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] stdCol d a ≐ stdCol d b :=
  RewriteTactics.eqCongrPairs_of_eq (stdCol (var 1) (var 0))
    ![⟨a, b, hab⟩, ⟨d, d, .eqRefl d⟩]
    (by simp only [subst_stdCol, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])
    (by simp only [subst_stdCol, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one])

private def diffProdStart : PTm 1 := identityMat (sndT (var 0))

private def diffProdNext : PTm 3 :=
  let j := var 0
  let prev := var 1
  let U := fstT (var 2)
  let h := sndT (var 2)
  matMul prev (matSub (identityMat h) (power U h (succ j)) h h) h h h

/-- Base-algebra product `∏_{j=1}^k (I_h - U^j)` of dimension `h × h`. -/
def diffProd (U h k : PTm n) : PTm n :=
  ap2 (rec2 diffProdStart diffProdNext) k (pairT U h)

ipra_subst diffProd [subst_ap2, subst_pairT]

theorem diffProd_zero (U h : PTm n) :
    Γ ⊢[PRAAx] diffProd U h zero ≐ identityMat h := by
  unfold diffProd
  refine (rec2_zero (Γ := Γ) diffProdStart diffProdNext (pairT U h)).eqTrans ?_
  simp only [diffProdStart, subst_identityMat, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [subst_identityMat]

theorem diffProd_succ (U h j : PTm n) :
    Γ ⊢[PRAAx] diffProd U h (succ j) ≐
      matMul (diffProd U h j) (matSub (identityMat h) (power U h (succ j)) h h) h h h := by
  unfold diffProd
  refine (rec2_succ (Γ := Γ) diffProdStart diffProdNext j (pairT U h)).eqTrans ?_
  simp only [diffProdNext, subst_matMul, subst_matSub, subst_identityMat, subst_power,
    subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ipra_pair_simp using [subst_matMul, subst_matSub, subst_identityMat, subst_power]

attribute [irreducible] diffProdStart diffProdNext diffProd

private theorem inRegAlg_sub_k {F e h A B : PTm n}
    (hA : Γ ⊢[PRAAx] inRegAlg F e h A) (hB : Γ ⊢[PRAAx] inRegAlg F e h B) :
    Γ ⊢[PRAAx] inRegAlg F e h (matSub A B h h) := by
  unfold inRegAlg
  have hL : Γ ⊢[PRAAx] matEq (matMul (matSub A B h h) e h h one)
      (matSub (matMul A e h h one) (matMul B e h h one) h one) h one :=
    RationalMatrixTraceAndProjectors.matMul_sub_left (Γ := Γ) A B e h h one
  have hR : Γ ⊢[PRAAx] matEq
      (regRep F h (matSub (matMul A e h h one) (matMul B e h h one) h one))
      (matSub (regRep F h (matMul A e h h one)) (regRep F h (matMul B e h h one)) h h) h h :=
    RationalStarAlgebraTraceForm.regRep_sub F h _ _
  exact ipra_chain matEq_trans [
    matSub_congr_matEq hA hB,
    matEq_symm hR,
    regRep_congr_matEq (matEq_symm hL)]

private theorem inRegAlg_mul_k {F e h A B : PTm n}
    (halg : Γ ⊢[PRAAx] isCommRatAlg F e h)
    (hA : Γ ⊢[PRAAx] inRegAlg F e h A) (hB : Γ ⊢[PRAAx] inRegAlg F e h B) :
    Γ ⊢[PRAAx] inRegAlg F e h (matMul A B h h h) := by
  unfold inRegAlg
  have hvec : Γ ⊢[PRAAx] matEq (matMul (matMul A B h h h) e h h one)
      (algMul F h (matMul A e h h one) (matMul B e h h one)) h one :=
    ipra_chain matEq_trans [
      matMul_assoc A B e h h h one,
      matMul_congr_left (matMul B e h h one) h h one hA]
  exact ipra_chain matEq_trans [
    matMul_congr_matEq hA hB,
    matEq_symm (regRep_algMul F e h _ _ halg.andE₁),
    regRep_congr_matEq (matEq_symm hvec)]
where
  matMul_congr_matEq {A A' B B' M N K : PTm n}
      (hA : Γ ⊢[PRAAx] matEq A A' M N) (hB : Γ ⊢[PRAAx] matEq B B' N K) :
      Γ ⊢[PRAAx] matEq (matMul A B M N K) (matMul A' B' M N K) M K :=
    matEq_trans (matMul_congr_left B M N K hA) (matMul_congr_right A' M N K hB)

private theorem inRegAlg_id_k {F e h : PTm n}
    (halg : Γ ⊢[PRAAx] isCommRatAlg F e h) :
    Γ ⊢[PRAAx] inRegAlg F e h (identityMat h) := by
  unfold inRegAlg
  exact matEq_symm (matEq_trans (regRep_congr_matEq (matMul_id_left e h one))
    (RationalStarAlgebraTraceForm.isRatAlg_leftUnit halg.andE₁))

private theorem inRegAlg_power_k {F e h U : PTm n} (k : PTm n)
    (halg : Γ ⊢[PRAAx] isCommRatAlg F e h)
    (hU : Γ ⊢[PRAAx] inRegAlg F e h U) :
    Γ ⊢[PRAAx] inRegAlg F e h (power U h k) := by
  ipra_binduct k using [subst_inRegAlg, subst_power]
  · have h0 := matEq_of_eq (Γ := Γ) (M := h) (N := h) (power_zero U h)
    exact matEq_trans h0
      (matEq_trans (inRegAlg_id_k halg)
        (regRep_congr_matEq (matMul_congr_left e h h one (matEq_symm h0))))
  · ipra_step [ih] with [halg, hU] using [subst_inRegAlg, subst_isCommRatAlg, subst_power]
    ipra_scope j sh Δ
    have hmul := inRegAlg_mul_k halg hU ih
    have hp := matEq_of_eq (Γ := Δ) (M := sh h) (N := sh h) (power_succ (sh U) (sh h) j)
    exact matEq_trans hp
      (matEq_trans hmul (regRep_congr_matEq (matMul_congr_left (sh e) (sh h) (sh h) one (matEq_symm hp))))

/-- `diffProd U h k` lies in `inRegAlg F e h` whenever `U` does. -/
theorem diffProd_inRegAlg {F e h U : PTm n} (k : PTm n)
    (halg : Γ ⊢[PRAAx] isCommRatAlg F e h)
    (hU : Γ ⊢[PRAAx] inRegAlg F e h U) :
    Γ ⊢[PRAAx] inRegAlg F e h (diffProd U h k) := by
  ipra_binduct k using [subst_inRegAlg, subst_diffProd]
  · have h0 := matEq_of_eq (Γ := Γ) (M := h) (N := h) (diffProd_zero U h)
    exact matEq_trans h0 (matEq_trans (inRegAlg_id_k halg)
      (regRep_congr_matEq (matMul_congr_left e h h one (matEq_symm h0))))
  · ipra_step [ih] with [halg, hU] using [subst_inRegAlg, subst_isCommRatAlg, subst_diffProd]
    ipra_scope j sh Δ
    have hs := matEq_of_eq (Γ := Δ) (M := sh h) (N := sh h) (diffProd_succ (sh U) (sh h) j)
    have hfac := inRegAlg_sub_k (inRegAlg_id_k halg) (inRegAlg_power_k (succ j) halg hU)
    have hmul := inRegAlg_mul_k halg ih hfac
    exact matEq_trans hs (matEq_trans hmul
      (regRep_congr_matEq (matMul_congr_left (sh e) (sh h) (sh h) one (matEq_symm hs))))

/-- `diffProd U h k` is integral whenever `U` is integral. -/
theorem diffProd_integer {U h : PTm n} (k : PTm n)
    (iU : Γ ⊢[PRAAx] integerRect U h h) :
    Γ ⊢[PRAAx] integerRect (diffProd U h k) h h := by
  ipra_binduct k using [subst_integerRect, subst_diffProd]
  · have h0 := integer_identity (Γ := Γ) h
    ipra_rw [(diffProd_zero U h).eqSymm] at h0 using [subst_integerRect]
    exact h0
  · ipra_step [ih] with [iU] using [subst_integerRect, subst_diffProd]
    ipra_scope j sh Δ
    have hsub : Δ ⊢[PRAAx] integerRect
        (matSub (identityMat (sh h)) (power (sh U) (sh h) (succ j)) (sh h) (sh h)) (sh h) (sh h) :=
      integer_add (integer_identity (sh h)) (integer_neg (integer_power (succ j) iU))
    have hmul := integer_mul ih hsub
    ipra_rw [(diffProd_succ (sh U) (sh h) j).eqSymm] at hmul using [subst_integerRect]
    exact hmul

private theorem matInv_of_matSub_neg {A B h : PTm n}
    (hdet : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant (matSub A B h h) h)) :
    Γ ⊢[PRAAx] matEq (matMul (ratInv (matSub B A h h) h) (matSub B A h h) h h h)
      (identityMat h) h h := by
  have hL : Γ ⊢[PRAAx] matEq (matMul (ratInv (matSub A B h h) h) (matSub A B h h) h h h)
      (identityMat h) h h := ratInv_mul_left (matSub A B h h) h hdet
  have hdet' : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant (matSub B A h h) h) := by
    have hanti := matSub_anti (Γ := Γ) A B h h
    have hneg_l : Γ ⊢[PRAAx] matEq
        (matMul (RationalBlockTriangular.matNeg (ratInv (matSub A B h h) h) h h)
          (matSub B A h h) h h h) (identityMat h) h h :=
      ipra_chain matEq_trans [
        matMul_congr_right _ h h h hanti,
        matMul_neg_left _ _ h h h,
        matNeg_congr_matEq (matMul_neg_right _ _ h h h),
        matNeg_neg _ h h,
        hL]
    exact RationalMetricPairing.nonzero_det_of_left_inverse _ _ h hneg_l
  exact ratInv_mul_left (matSub B A h h) h hdet'

/-- Under `freePowers U h N`, `diffProd U h k` is left-invertible for every `k < N`. -/
theorem diffProd_leftInv_of_freePowers {U h N : PTm n} (k : PTm n)
    (hfree : Γ ⊢[PRAAx] freePowers U h N) :
    Γ ⊢[PRAAx] lt k N ⟶
      matEq (matMul (ratInv (diffProd U h k) h) (diffProd U h k) h h h) (identityMat h) h h := by
  have hinv_k : Γ ⊢[PRAAx] lt k N ⟶
      RationalPrimeValuation.nonzero (determinant (diffProd U h k) h) := by
    ipra_binduct k using [subst_lt, subst_diffProd, RationalScalarDeterminantGaussianEmbedding.subst_determinant]
    · refine .impI ?_
      let Γ₀ := lt zero N :: Γ
      have h0 : Γ₀ ⊢[PRAAx] matEq (matMul (identityMat h) (diffProd U h zero) h h h) (identityMat h) h h :=
        matEq_trans (matMul_congr_right (Γ := Γ₀) (identityMat h) h h h (matEq_of_eq (diffProd_zero U h)))
          (matMul_id_left (Γ := Γ₀) (identityMat h) h h)
      exact RationalMetricPairing.nonzero_det_of_left_inverse _ _ h h0
    · ipra_step [ih] with [hfree] using [subst_lt, subst_diffProd,
        RationalCyclicAction.subst_freePowers,
        RationalScalarDeterminantGaussianEmbedding.subst_determinant]
      ipra_enter [hskN] with [ih, hfree] using [subst_lt, subst_diffProd,
        RationalCyclicAction.subst_freePowers,
        RationalScalarDeterminantGaussianEmbedding.subst_determinant]
      ipra_scope j sh Δ
      let U' := sh U; let h' := sh h; let N' := sh N
      have hdj := ih.impE (le_of_lt hskN)
      have hL1 := ratInv_mul_left (diffProd U' h' j) h' hdj
      have hdet_u := freePowers_at hfree (Common.succ_le_succ (zero_le j)) hskN
      have hL2 := matInv_of_matSub_neg hdet_u
      let F1 := diffProd U' h' j
      let F2 := matSub (identityMat h') (power U' h' (succ j)) h' h'
      let I1 := ratInv F1 h'
      let I2 := ratInv F2 h'
      have hprod : Δ ⊢[PRAAx] matEq (matMul (matMul I2 I1 h' h' h') (diffProd U' h' (succ j)) h' h' h')
          (identityMat h') h' h' :=
        ipra_chain matEq_trans [
          matMul_congr_right (matMul I2 I1 h' h' h') h' h' h' (matEq_of_eq (diffProd_succ U' h' j)),
          matMul_assoc I2 I1 (matMul F1 F2 h' h' h') h' h' h' h',
          matMul_congr_right I2 h' h' h'
            (ipra_chain matEq_trans [
              matEq_symm (matMul_assoc I1 F1 F2 h' h' h' h'),
              matMul_congr_left F2 h' h' h' hL1,
              matMul_id_left F2 h' h']),
          hL2]
      exact RationalMetricPairing.nonzero_det_of_left_inverse _ _ h' hprod
  refine .impI ?_
  exact ratInv_mul_left (diffProd U h k) h (hinv_k.wk.impE Prf.hyp0)

/-- `blockPowerAction U N h` acts on a vector in block `s` by applying `U^s`. -/
theorem blockPowerAction_mul_block_vec {U N h d s Y : PTm n}
    (hs : Γ ⊢[PRAAx] lt s N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockPowerAction U N h) (matMul (block N h s) Y d h one) d d one)
      (matMul (block N h s) (matMul (power U h s) Y h h one) d h one) d one :=
  ipra_chain matEq_trans [
    matEq_symm (matMul_assoc (blockPowerAction U N h) (block N h s) Y d d h one),
    matMul_congr_left Y d h one (blockPowerAction_block hs dim),
    matMul_assoc (block N h s) (power U h s) Y d h h one]

/-- `(blockPowerAction U N h)^j` acts on a vector in block `1` by applying `U^j` (`2 ≤ N`). -/
theorem power_blockPowerAction_mul_block_one_vec {U N h d Y : PTm n} (j : PTm n)
    (hN2 : Γ ⊢[PRAAx] le two N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] matEq
      (matMul (power (blockPowerAction U N h) d j) (matMul (block N h one) Y d h one) d d one)
      (matMul (block N h one) (matMul (power U h j) Y h h one) d h one) d one := by
  have h1N : Γ ⊢[PRAAx] lt one N := hN2
  ipra_binduct j using [subst_matEq, subst_matMul, subst_power, subst_blockPowerAction, subst_block]
  · exact ipra_chain matEq_trans [
      matMul_congr_left _ d d one (matEq_of_eq (power_zero _ d)),
      matMul_id_left _ d one,
      matMul_congr_right (block N h one) d h one
        (matEq_symm (matEq_trans (matMul_congr_left Y h h one (matEq_of_eq (power_zero U h)))
          (matMul_id_left Y h one)))]
  · ipra_step [ih] with [hN2, dim] using
      [subst_matEq, subst_matMul, subst_power, subst_blockPowerAction, subst_block]
    ipra_scope k sh Δ
    let U' := sh U; let N' := sh N; let h' := sh h; let d' := sh d; let Y' := sh Y
    let S' := blockPowerAction U' N' h'
    let B1 := block N' h' one
    have h1N' : Δ ⊢[PRAAx] lt one N' := hN2
    exact ipra_chain matEq_trans [
      matMul_congr_left _ d' d' one (matEq_of_eq (power_succ S' d' k)),
      matMul_assoc S' (power S' d' k) (matMul B1 Y' d' h' one) d' d' d' one,
      matMul_congr_right S' d' d' one ih,
      blockPowerAction_mul_block_vec h1N' dim,
      matMul_congr_right B1 d' h' one (ipra_chain matEq_trans [
        matEq_symm (matMul_assoc (power U' h' one) (power U' h' k) Y' h' h' h' one),
        matMul_congr_left Y' h' h' one (ipra_chain matEq_trans [
          matMul_congr_left (power U' h' k) h' h' h' (matEq_of_eq (power_succ U' h' zero)),
          matMul_congr_left (power U' h' k) h' h' h'
            (matEq_trans (matMul_congr_right U' h' h' h' (matEq_of_eq (power_zero U' h')))
              (matMul_id_right U' h' h')),
          matEq_symm (matEq_of_eq (power_succ U' h' k))])])]

/-- Multiplying a block-`s` vector by a block-`1` vector (`s + 1 < N`) adds block indices
without carry. -/
theorem blockShift_algMul_block_one {E F B N h d s Y Z : PTm n}
    (hs : Γ ⊢[PRAAx] lt (succ s) N) (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d) :
    Γ ⊢[PRAAx] matEq
      (algMul E d (matMul (block N h s) Y d h one) (matMul (block N h one) Z d h one))
      (matMul (block N h (succ s)) (matMul (regRep F h Y) Z h h one) d h one) d one := by
  have hsN : Γ ⊢[PRAAx] lt s N := le_of_lt hs
  have h1N : Γ ⊢[PRAAx] lt one N := hN2
  have hstep := RationalBlockShift.step_at
    (blockShift_regRep_block (s := s) Y hsN hh dim halg_p halg_q htab) h1N
  have hdm := Division.div_mod_of_lt (Common.pos_of_one_le (le_trans (le_refl one) (le_of_lt h1N))) hs
  unfold RationalBlockShift.step at hstep
  have hadd : Γ ⊢[PRAAx] s + one ≐ succ s := add_succ s zero |>.eqTrans (congrSucc (add_zero s))
  ipra_rw [hadd, hdm.andE₂, hdm.andE₁] at hstep using
    [subst_matEq, subst_matMul, subst_block, RationalBlockCarry.subst_factor]
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc (regRep E d (matMul (block N h s) Y d h one))
      (block N h one) Z d d h one),
    matMul_congr_left Z d h one hstep,
    matMul_assoc (block N h (succ s)) (factor B (regRep F h Y) h zero) Z d h h one,
    matMul_congr_right (block N h (succ s)) d h one
      (matMul_congr_left Z h h one
        (matEq_trans (matMul_congr_left (regRep F h Y) h h h (matEq_of_eq (power_zero B h)))
          (matMul_id_left (regRep F h Y) h h)))]

/-- Closed-form Kummer Lagrange product on `θ := block N h one · stdCol h zero`:
`lagrangeProd E (stdCol d zero) (blockPowerAction U N h) d θ k ≈ block N h k · (diffProd U h k · e₀)`
for every `k < N` (`2 ≤ N`). -/
theorem blockShift_lagrangeProd_theta {E F B U N h d : PTm n} (k : PTm n)
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U) :
    let θ := matMul (block N h one) (stdCol h zero) d h one
    let S := blockPowerAction U N h
    Γ ⊢[PRAAx] lt k N ⟶
      matEq (lagrangeProd E (stdCol d zero) S d θ k)
        (matMul (block N h k) (matMul (diffProd U h k) (stdCol h zero) h h one) d h one) d one := by
  intro θ S
  dsimp only [θ, S]
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one two) hN2
  ipra_binduct k using [subst_lt, subst_matEq, subst_matMul, subst_lagrangeProd, subst_blockPowerAction,
    subst_block, subst_diffProd, subst_stdCol, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  · refine .impI ?_
    let Γ₀ := lt zero N :: Γ
    have h0 := matEq_of_eq (M := d) (N := one) (lagrangeProd_zero (Γ := Γ₀) E (stdCol d zero)
      (blockPowerAction U N h) d (matMul (block N h one) (stdCol h zero) d h one))
    have hstd : Γ₀ ⊢[PRAAx] matEq (matMul (block N h zero) (stdCol h zero) d h one)
        (stdCol d zero) d one :=
      ipra_chain matEq_trans [
        RationalFirstBlock.block_standard hN.wk dim.wk hh.wk,
        matEq_of_eq (stdCol_congr_idx_w d (by ipra_ring : Γ₀ ⊢[PRAAx] zero * h + zero ≐ zero))]
    exact ipra_chain matEq_trans [
      h0,
      matEq_symm hstd,
      matMul_congr_right (block N h zero) d h one
        (matEq_symm (ipra_chain matEq_trans [
          matMul_congr_left (stdCol h zero) h h one (matEq_of_eq (diffProd_zero U h)),
          matMul_id_left (stdCol h zero) h one]))]
  · ipra_step [ih] with [hN2, hh, dim, halg_p, halg_q, htab, hU] using
      [subst_lt, subst_matEq, subst_matMul, subst_lagrangeProd, subst_blockPowerAction,
       subst_block, subst_diffProd, subst_stdCol, subst_isCommRatAlg, subst_isBlockShiftTable,
       subst_inRegAlg, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_enter [hskN] with [ih, hN2, hh, dim, halg_p, halg_q, htab, hU] using
      [subst_lt, subst_matEq, subst_matMul, subst_lagrangeProd, subst_blockPowerAction,
       subst_block, subst_diffProd, subst_stdCol, subst_isCommRatAlg, subst_isBlockShiftTable,
       subst_inRegAlg, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_scope j sh Δ
    let E' := sh E; let F' := sh F; let B' := sh B; let U' := sh U
    let N' := sh N; let h' := sh h; let d' := sh d
    let e0 := stdCol h' zero
    let B1 := block N' h' one
    let θ' := matMul B1 e0 d' h' one
    let S' := blockPowerAction U' N' h'
    let Dp := diffProd U' h' j
    let Fac := matSub (identityMat h') (power U' h' (succ j)) h' h'
    have hdiff : Δ ⊢[PRAAx] matEq (matSub θ' (matMul (power S' d' (succ j)) θ' d' d' one) d' one)
        (matMul B1 (matMul Fac e0 h' h' one) d' h' one) d' one :=
      ipra_chain matEq_trans [
        matSub_congr_matEq (matEq_refl θ' d' one)
          (power_blockPowerAction_mul_block_one_vec (succ j) hN2 dim),
        matSub_congr_matEq
          (matMul_congr_right B1 d' h' one (matEq_symm (matMul_id_left e0 h' one)))
          (matEq_refl _ d' one),
        matEq_symm (matMul_sub_right B1 (matMul (identityMat h') e0 h' h' one)
          (matMul (power U' h' (succ j)) e0 h' h' one) d' h' one),
        matMul_congr_right B1 d' h' one
          (matEq_symm (RationalMatrixTraceAndProjectors.matMul_sub_left
            (identityMat h') (power U' h' (succ j)) e0 h' h' one))]
    have hreg : Δ ⊢[PRAAx] matEq (regRep F' h' (matMul Dp e0 h' h' one)) Dp h' h' :=
      matEq_symm (diffProd_inRegAlg j halg_q hU)
    exact ipra_chain matEq_trans [
      matEq_of_eq (lagrangeProd_succ E' (stdCol d' zero) S' d' θ' j),
      matMul_congr_left _ d' d' one (regRep_congr_matEq (ih.impE (le_of_lt hskN))),
      matMul_congr_right _ d' d' one hdiff,
      blockShift_algMul_block_one hskN hN2 hh dim halg_p halg_q htab,
      matMul_congr_right (block N' h' (succ j)) d' h' one (ipra_chain matEq_trans [
        matMul_congr_left (matMul Fac e0 h' h' one) h' h' one hreg,
        matEq_symm (matMul_assoc Dp Fac e0 h' h' h' one),
        matMul_congr_left e0 h' h' one (matEq_symm (matEq_of_eq (diffProd_succ U' h' j)))])]

end KummerLagrangeProduct

-- ============================================================================
-- Section 2: Explicit rational inverse of the Kummer Lagrange product
-- ============================================================================

section KummerLagrangeInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Explicit rational left inverse of `lagrangeProd E (stdCol d zero) S d θ (pred N)`
inside a degree-`N` block-shift radical algebra. -/
def kummerLagrangeInv (B U N h d : PTm n) : PTm n :=
  matMul (block N h one)
    (matMul (ratInv B h)
      (matMul (ratInv (diffProd U h (pred N)) h) (stdCol h zero) h h one)
      h h one)
    d h one

ipra_subst kummerLagrangeInv [subst_matMul, subst_block, RationalPositiveDefiniteInverse.subst_ratInv,
  subst_diffProd, subst_stdCol, PTm.subst_pred, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]

/-- In any degree-`N` (`N ≥ 2`) block-shift radical algebra with `freePowers U h N` and
`nonzero (determinant B h)`, `kummerLagrangeInv B U N h d` is an exact left inverse of
`lagrangeProd E (stdCol d zero) (blockPowerAction U N h) d θ (pred N)`. -/
theorem blockShift_lagrangeProd_theta_mul_inv {E F B U N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U)
    (hfree : Γ ⊢[PRAAx] freePowers U h N) :
    let θ := matMul (block N h one) (stdCol h zero) d h one
    let S := blockPowerAction U N h
    Γ ⊢[PRAAx] matEq
      (algMul E d (kummerLagrangeInv B U N h d)
        (lagrangeProd E (stdCol d zero) S d θ (pred N)))
      (stdCol d zero) d one := by
  intro θ S
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one two) hN2
  have h1N : Γ ⊢[PRAAx] lt one N := hN2
  have hNpos : Γ ⊢[PRAAx] N ≐ succ (pred N) := Common.pos_of_one_le hN
  have hpn_lt : Γ ⊢[PRAAx] lt (pred N) N := le_congr (.eqRefl (succ (pred N))) hNpos.eqSymm (le_refl _)
  have hLP := blockShift_lagrangeProd_theta (pred N) hN2 hh dim halg_p halg_q htab hU |>.impE hpn_lt
  have hDinv := diffProd_leftInv_of_freePowers (pred N) hfree |>.impE hpn_lt
  have hBinv := ratInv_mul_left B h hB_det
  let e0 := stdCol h zero
  let Dp := diffProd U h (pred N)
  let Y := matMul (ratInv B h) (matMul (ratInv Dp h) e0 h h one) h h one
  have hstep := RationalBlockShift.step_at
    (blockShift_regRep_block (s := one) Y h1N hh dim halg_p halg_q htab) hpn_lt
  have hsum : Γ ⊢[PRAAx] one + pred N ≐ N :=
    (add_comm one (pred N)).eqTrans ((add_succ (pred N) zero).eqTrans
      ((congrSucc (add_zero (pred N))).eqTrans hNpos.eqSymm))
  have hdm := div_mod_self_k hN
  unfold RationalBlockShift.step at hstep
  ipra_rw [hsum, hdm.andE₂, hdm.andE₁] at hstep using
    [subst_matEq, subst_matMul, subst_block, RationalBlockCarry.subst_factor]
  have hregB : Γ ⊢[PRAAx] matEq (regRep F h (matMul (ratInv B h)
      (matMul (ratInv Dp h) e0 h h one) h h one))
      (matMul (ratInv B h) (ratInv Dp h) h h h) h h := by
    have hBi : Γ ⊢[PRAAx] inRegAlg F e0 h (ratInv B h) :=
      inRegAlg_ratInv halg_q.andE₁ hB hB_det
    have hDi_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant Dp h) :=
      RationalMetricPairing.nonzero_det_of_left_inverse _ _ h hDinv
    have hDi : Γ ⊢[PRAAx] inRegAlg F e0 h (ratInv Dp h) :=
      inRegAlg_ratInv halg_q.andE₁ (diffProd_inRegAlg (pred N) halg_q hU) hDi_det
    have hprod_in := inRegAlg_mul_k halg_q hBi hDi
    exact matEq_trans
      (regRep_congr_matEq (matEq_symm (matMul_assoc (ratInv B h) (ratInv Dp h) e0 h h h one)))
      (matEq_symm hprod_in)
  have hfac_id : Γ ⊢[PRAAx] matEq
      (matMul (factor B (regRep F h Y) h one) (matMul Dp e0 h h one) h h one) e0 h one :=
    ipra_chain matEq_trans [
      matMul_congr_left _ h h one (ipra_chain matEq_trans [
        matMul_congr_left _ h h h (matEq_of_eq (power_succ B h zero)),
        matMul_congr_left _ h h h
          (matEq_trans (matMul_congr_right B h h h (matEq_of_eq (power_zero B h)))
            (matMul_id_right B h h)),
        matMul_congr_right B h h h hregB,
        matEq_symm (matMul_assoc B (ratInv B h) (ratInv Dp h) h h h h),
        matMul_congr_left (ratInv Dp h) h h h
          (RationalPositiveDefiniteInverse.ratInv_mul_right B h hB_det),
        matMul_id_left (ratInv Dp h) h h]),
      matEq_symm (matMul_assoc (ratInv Dp h) Dp e0 h h h one),
      matMul_congr_left e0 h h one hDinv,
      matMul_id_left e0 h one]
  have hstd : Γ ⊢[PRAAx] matEq (matMul (block N h zero) e0 d h one) (stdCol d zero) d one :=
    ipra_chain matEq_trans [
      RationalFirstBlock.block_standard hN dim hh,
      matEq_of_eq (stdCol_congr_idx_w d (by ipra_ring : Γ ⊢[PRAAx] zero * h + zero ≐ zero))]
  exact ipra_chain matEq_trans [
    matMul_congr_right _ d d one hLP,
    matEq_symm (matMul_assoc (regRep E d (kummerLagrangeInv B U N h d))
      (block N h (pred N)) (matMul Dp e0 h h one) d d h one),
    matMul_congr_left (matMul Dp e0 h h one) d h one hstep,
    matMul_assoc (block N h zero) (factor B (regRep F h Y) h one) (matMul Dp e0 h h one) d h h one,
    matMul_congr_right (block N h zero) d h one hfac_id,
    hstd]

/-- Table-free specialization of `blockShift_lagrangeProd_theta_mul_inv` for
`blockShiftTable F B N h`. -/
theorem blockShiftTable_lagrangeProd_theta_mul_inv {F B U N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U)
    (hfree : Γ ⊢[PRAAx] freePowers U h N) :
    let E := blockShiftTable F B N h
    let θ := matMul (block N h one) (stdCol h zero) d h one
    let S := blockPowerAction U N h
    Γ ⊢[PRAAx] matEq
      (algMul E d (kummerLagrangeInv B U N h d)
        (lagrangeProd E (stdCol d zero) S d θ (pred N)))
      (stdCol d zero) d one := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one two) hN2
  have htab := blockShiftTable_isBlockShiftTable (F := F) (B := B) (N := N) (h := h) dim
  have halg_p := blockShiftTable_isCommRatAlg halg_q hN hh dim hB
  exact blockShift_lagrangeProd_theta_mul_inv hN2 hh dim halg_p halg_q htab hB hB_det hU hfree

end KummerLagrangeInverse

-- ============================================================================
-- Section 3: Internal Kummer twist on any block-shift radical algebra
-- ============================================================================

section InternalKummerTwist

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For any degree-`N` (`N ≥ 2`) block-shift radical algebra with `U^N ≈ I_h` and `B, U ∈ RegAlg F`,
`(Sig := blockPowerAction U N h, D := diagBasePower U N h one, W := regRep E d θ, J₀ := inclusion N h)`
satisfies all four internal Kummer twist identities. -/
theorem blockShift_internal_kummer_twist {E F B U N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_p : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U)
    (hUN : Γ ⊢[PRAAx] matEq (power U h N) (identityMat h) h h) :
    let Sig := blockPowerAction U N h
    let D := diagBasePower U N h one
    let W := regRep E d (matMul (block N h one) (stdCol h zero) d h one)
    let J₀ := inclusion N h
    Γ ⊢[PRAAx]
      (matEq (matMul Sig J₀ d d h) J₀ d h ⋏
       matEq (matMul D J₀ d d h) (matMul J₀ U d h h) d h ⋏
       commutes D W d ⋏
       matEq (matMul Sig W d d d) (matMul (matMul W D d d d) Sig d d d) d d) := by
  intro Sig D W J₀
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one two) hN2
  have hSig0 : Γ ⊢[PRAAx] matEq (matMul Sig J₀ d d h) J₀ d h :=
    blockPowerAction_firstBlock hN dim
  have hP1 : Γ ⊢[PRAAx] matEq (power U h one) U h h :=
    matEq_trans (matEq_of_eq (power_succ U h zero))
      (matEq_trans (matMul_congr_right U h h h (matEq_of_eq (power_zero U h)))
        (matMul_id_right U h h))
  have hDJ0 : Γ ⊢[PRAAx] matEq (matMul D J₀ d d h) (matMul J₀ U d h h) d h := by
    have hd := diagBasePower_block (Γ := Γ) U N h one zero
    ipra_rw [dim.eqSymm] at hd using [subst_matEq, subst_matMul, subst_diagBasePower, subst_block, subst_power]
    exact matEq_trans hd (matMul_congr_right J₀ d h h hP1)
  have hBU : Γ ⊢[PRAAx] matEq (matMul B U h h h) (matMul U B h h h) h h := by
    have hc := regRep_comm F (stdCol h zero) h (matMul B (stdCol h zero) h h one)
      (matMul U (stdCol h zero) h h one) halg_q
    exact ipra_chain matEq_trans [
      matEq_trans (matMul_congr_left U h h h hB) (matMul_congr_right _ h h h hU),
      hc,
      matEq_trans (matMul_congr_left _ h h h (matEq_symm hU)) (matMul_congr_right U h h h (matEq_symm hB))]
  have hreg_e0 : Γ ⊢[PRAAx] matEq (regRep F h (stdCol h zero)) (identityMat h) h h :=
    RationalStarAlgebraTraceForm.isRatAlg_leftUnit halg_q.andE₁
  have hD_eq_reg : Γ ⊢[PRAAx] matEq D (regRep E d (matMul J₀ (matMul U (stdCol h zero) h h one) d h one)) d d := by
    have hfr := blockShift_firstBlock_regular (matMul U (stdCol h zero) h h one) hN hh dim halg_p halg_q htab
    have hD_kron : Γ ⊢[PRAAx] matEq D (matKron (identityMat N) U N N h h) d d := by
      apply matEq_of_blockColEq hh dim
      unfold blockColEq
      refine .allI (.impI ?_)
      let Γ₁ := lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ
      have hv : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
      have hdim' : Γ₁ ⊢[PRAAx] Syn.shift d ≐ Syn.shift N * Syn.shift h := by
        have t := dim.shift.wk (ψ := lt (var 0) (Syn.shift N))
        unfold Fm.shift at t; rw [Fm.subst_eq, PTm.subst_mul] at t; exact t
      have hP1' : Γ₁ ⊢[PRAAx] matEq (power (Syn.shift U) (Syn.shift h) one) (Syn.shift U) (Syn.shift h) (Syn.shift h) := by
        have t := hP1.shift.wk (ψ := lt (var 0) (Syn.shift N))
        unfold Fm.shift at t; rw [subst_matEq, subst_power, InductTactics.subst_one] at t; exact t
      have hd := diagBasePower_block (Γ := Γ₁) (Syn.shift U) (Syn.shift N) (Syn.shift h) one (var 0)
      ipra_rw [hdim'.eqSymm] at hd using [subst_matEq, subst_matMul, subst_diagBasePower, subst_block, subst_power]
      have hk := matMul_matKron (Γ := Γ₁) (identityMat (Syn.shift N)) (Syn.shift U)
        (stdCol (Syn.shift N) (var 0)) (identityMat (Syn.shift h)) (Syn.shift N) (Syn.shift N) one
        (Syn.shift h) (Syn.shift h) (Syn.shift h)
      have hr := matMul_matKron (Γ := Γ₁) (stdCol (Syn.shift N) (var 0)) (identityMat (Syn.shift h))
        (identityMat one) (Syn.shift U) (Syn.shift N) one one (Syn.shift h) (Syn.shift h) (Syn.shift h)
      have hs2 := matKron_congr_matEq (matMul_id_left (Γ := Γ₁) (stdCol (Syn.shift N) (var 0)) (Syn.shift N) one)
        (matMul_id_right (Γ := Γ₁) (Syn.shift U) (Syn.shift h) (Syn.shift h))
      have hs3 := matKron_congr_matEq
        (matEq_symm (matMul_id_right (Γ := Γ₁) (stdCol (Syn.shift N) (var 0)) (Syn.shift N) one))
        (matEq_symm (matMul_id_left (Γ := Γ₁) (Syn.shift U) (Syn.shift h) (Syn.shift h)))
      have hchain := matEq_trans hk (matEq_trans hs2 (matEq_trans hs3 (matEq_symm hr)))
      ipra_rw [one_mul (Syn.shift h), hdim'.eqSymm] at hchain using
        [subst_matEq, subst_matMul, subst_matKron, subst_identityMat, subst_stdCol]
      have hk' := matEq_trans hchain
        (matMul_congr_right (Γ := Γ₁) (block (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift d) (Syn.shift h) (Syn.shift h)
          (RationalMetricGraph.kron_one_left (Γ := Γ₁) (Syn.shift U) (Syn.shift h) (Syn.shift h)))
      rw [show Syn.shift D = diagBasePower (Syn.shift U) (Syn.shift N) (Syn.shift h) one by
            simp only [D, Syn.shift, subst_diagBasePower, InductTactics.subst_one],
          show Syn.shift (matKron (identityMat N) U N N h h) =
            matKron (identityMat (Syn.shift N)) (Syn.shift U) (Syn.shift N) (Syn.shift N) (Syn.shift h) (Syn.shift h) by
            simp only [Syn.shift, subst_matKron, subst_identityMat]]
      exact matEq_trans hd (matEq_trans (matMul_congr_right _ _ _ _ hP1') (matEq_symm hk'))
    have hku := matKron_congr_matEq (matEq_refl (Γ := Γ) (identityMat N) N N) hU
    ipra_rw [dim.eqSymm] at hku using [subst_matEq, subst_matKron, subst_identityMat, subst_regRep, subst_matMul]
    exact matEq_trans hD_kron (matEq_trans hku (matEq_symm hfr))
  have hDW : Γ ⊢[PRAAx] commutes D W d :=
    ipra_chain matEq_trans [
      matMul_congr_left W d d d hD_eq_reg,
      regRep_comm E (stdCol d zero) d _ _ halg_p,
      matMul_congr_right W d d d (matEq_symm hD_eq_reg)]
  have hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W d d d) (matMul (matMul W D d d d) Sig d d d) d d := by
    apply matEq_of_blockColEq hh dim
    unfold blockColEq
    refine .allI (.impI ?_)
    let Γ₁ := lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ
    have hv : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    have hdim' : Γ₁ ⊢[PRAAx] Syn.shift d ≐ Syn.shift N * Syn.shift h := by
      have t := dim.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [Fm.subst_eq, PTm.subst_mul] at t; exact t
    have hN' : Γ₁ ⊢[PRAAx] le one (Syn.shift N) := by
      have t := hN.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [subst_le, InductTactics.subst_one] at t; exact t
    have hN2' : Γ₁ ⊢[PRAAx] le two (Syn.shift N) := by
      have t := hN2.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [subst_le, InductTactics.subst_two] at t; exact t
    have hh' : Γ₁ ⊢[PRAAx] le one (Syn.shift h) := by
      have t := hh.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [subst_le, InductTactics.subst_one] at t; exact t
    have halg_p' : Γ₁ ⊢[PRAAx] isCommRatAlg (Syn.shift E) (stdCol (Syn.shift d) zero) (Syn.shift d) := by
      have t := halg_p.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [RationalStarAlgebraTraceForm.subst_isCommRatAlg, subst_stdCol, ConciseIPRA.PTm.subst_zero] at t; exact t
    have halg_q' : Γ₁ ⊢[PRAAx] isCommRatAlg (Syn.shift F) (stdCol (Syn.shift h) zero) (Syn.shift h) := by
      have t := halg_q.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [RationalStarAlgebraTraceForm.subst_isCommRatAlg, subst_stdCol, ConciseIPRA.PTm.subst_zero] at t; exact t
    have htab' : Γ₁ ⊢[PRAAx] isBlockShiftTable (Syn.shift E) (Syn.shift F) (Syn.shift B) (Syn.shift N) (Syn.shift h) (Syn.shift d) := by
      have t := htab.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [subst_isBlockShiftTable] at t; exact t
    have hUN' : Γ₁ ⊢[PRAAx] matEq (power (Syn.shift U) (Syn.shift h) (Syn.shift N)) (identityMat (Syn.shift h)) (Syn.shift h) (Syn.shift h) := by
      have t := hUN.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [subst_matEq, subst_power, subst_identityMat] at t; exact t
    have hBU' : Γ₁ ⊢[PRAAx] matEq (matMul (Syn.shift B) (Syn.shift U) (Syn.shift h) (Syn.shift h) (Syn.shift h))
        (matMul (Syn.shift U) (Syn.shift B) (Syn.shift h) (Syn.shift h) (Syn.shift h)) (Syn.shift h) (Syn.shift h) := by
      have t := hBU.shift.wk (ψ := lt (var 0) (Syn.shift N))
      unfold Fm.shift at t; rw [subst_matEq, subst_matMul, subst_matMul] at t; exact t
    let U' := Syn.shift U; let B' := Syn.shift B; let N' := Syn.shift N
    let h' := Syn.shift h; let d' := Syn.shift d; let v' : PTm (n + 1) := var 0
    let Sig' := blockPowerAction U' N' h'
    let D' := diagBasePower U' N' h' one
    let W' := regRep (Syn.shift E) d' (matMul (block N' h' one) (stdCol h' zero) d' h' one)
    have hWsh := RationalBlockShift.step_at
      (blockShift_regRep_block (s := one) (stdCol h' zero) hN2' hh' hdim' halg_p' halg_q' htab') hv
    unfold RationalBlockShift.step at hWsh
    have hreg_e0' : Γ₁ ⊢[PRAAx] matEq (regRep (Syn.shift F) h' (stdCol h' zero)) (identityMat h') h' h' :=
      RationalStarAlgebraTraceForm.isRatAlg_leftUnit halg_q'.andE₁
    have hP1' : Γ₁ ⊢[PRAAx] matEq (power U' h' one) U' h' h' :=
      matEq_trans (matEq_of_eq (power_succ U' h' zero))
        (matEq_trans (matMul_congr_right U' h' h' h' (matEq_of_eq (power_zero U' h')))
          (matMul_id_right U' h' h'))
    have hrem_lt : Γ₁ ⊢[PRAAx] lt (rem (one + v') N') N' :=
      (div_mod_at (x := one + v') (Common.pos_of_one_le hN')).andE₂
    have hL : Γ₁ ⊢[PRAAx] matEq (matMul (matMul Sig' W' d' d' d') (block N' h' v') d' d' h')
        (matMul (block N' h' (rem (one + v') N'))
          (matMul (power U' h' (rem (one + v') N')) (power B' h' (quo (one + v') N')) h' h' h') d' h' h') d' h' :=
      ipra_chain matEq_trans [
        matMul_assoc Sig' W' (block N' h' v') d' d' d' h',
        matMul_congr_right Sig' d' d' h' hWsh,
        matEq_symm (matMul_assoc Sig' (block N' h' (rem (one + v') N'))
          (factor B' (regRep (Syn.shift F) h' (stdCol h' zero)) h' (quo (one + v') N')) d' d' h' h'),
        matMul_congr_left _ d' h' h' (blockPowerAction_block hrem_lt hdim'),
        matMul_assoc (block N' h' (rem (one + v') N')) (power U' h' (rem (one + v') N')) _ d' h' h' h',
        matMul_congr_right (block N' h' (rem (one + v') N')) d' h' h'
          (matMul_congr_right (power U' h' (rem (one + v') N')) h' h' h'
            (matEq_trans (matMul_congr_right _ h' h' h' hreg_e0') (matMul_id_right _ h' h')))]
    have hDblk : Γ₁ ⊢[PRAAx] matEq (matMul D' (block N' h' v') d' d' h')
        (matMul (block N' h' v') U' d' h' h') d' h' := by
      have hd := diagBasePower_block (Γ := Γ₁) U' N' h' one v'
      ipra_rw [hdim'.eqSymm] at hd using [subst_matEq, subst_matMul, subst_diagBasePower, subst_block, subst_power]
      exact matEq_trans hd (matMul_congr_right (block N' h' v') d' h' h' hP1')
    have hR : Γ₁ ⊢[PRAAx] matEq (matMul (matMul (matMul W' D' d' d' d') Sig' d' d' d') (block N' h' v') d' d' h')
        (matMul (block N' h' (rem (one + v') N'))
          (matMul (power B' h' (quo (one + v') N')) (matMul U' (power U' h' v') h' h' h') h' h' h') d' h' h') d' h' :=
      ipra_chain matEq_trans [
        matMul_assoc (matMul W' D' d' d' d') Sig' (block N' h' v') d' d' d' h',
        matMul_congr_right (matMul W' D' d' d' d') d' d' h' (blockPowerAction_block hv hdim'),
        matEq_symm (matMul_assoc (matMul W' D' d' d' d') (block N' h' v') (power U' h' v') d' d' h' h'),
        matMul_congr_left (power U' h' v') d' h' h' (ipra_chain matEq_trans [
          matMul_assoc W' D' (block N' h' v') d' d' d' h',
          matMul_congr_right W' d' d' h' hDblk,
          matEq_symm (matMul_assoc W' (block N' h' v') U' d' d' h' h'),
          matMul_congr_left U' d' h' h' hWsh,
          matMul_assoc (block N' h' (rem (one + v') N')) _ U' d' h' h' h',
          matMul_congr_right (block N' h' (rem (one + v') N')) d' h' h'
            (matMul_congr_left U' h' h' h'
              (matEq_trans (matMul_congr_right _ h' h' h' hreg_e0') (matMul_id_right _ h' h')))]),
        matMul_assoc (block N' h' (rem (one + v') N'))
          (matMul (power B' h' (quo (one + v') N')) U' h' h' h') (power U' h' v') d' h' h' h',
        matMul_congr_right (block N' h' (rem (one + v') N')) d' h' h'
          (matMul_assoc (power B' h' (quo (one + v') N')) U' (power U' h' v') h' h' h' h')]
    have hpow_eq : Γ₁ ⊢[PRAAx] matEq (power U' h' (rem (one + v') N'))
        (matMul U' (power U' h' v') h' h' h') h' h' := by
      have hsum : Γ₁ ⊢[PRAAx] one + v' ≐ succ v' :=
        (add_comm one v').eqTrans ((add_succ v' zero).eqTrans (congrSucc (add_zero v')))
      have pcongr {Δ₀ : List (Fm PTm (n + 1))} {a b : PTm (n + 1)} (hab : Δ₀ ⊢[PRAAx] a ≐ b) :
          Δ₀ ⊢[PRAAx] power U' h' a ≐ power U' h' b :=
        RewriteTactics.eqCongrPairs_of_eq (power (var 1) (var 2) (var 0))
          ![⟨a, b, hab⟩, ⟨U', U', .eqRefl U'⟩, ⟨h', h', .eqRefl h'⟩]
          (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
          (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
      ipra_cases Order.lt_succ_cases (Common.succ_le_succ hv) as [hlt, heq] with [hN', hUN', hsum]
      · have hr : _ ⊢[PRAAx] rem (one + v') N' ≐ succ v' :=
          (div_mod_unique_at (Common.pos_of_one_le hN')
            (hsum.eqTrans (by ipra_ring : _ ⊢[PRAAx] succ v' ≐ N' * zero + succ v')) hlt).andE₂
        exact matEq_trans (matEq_of_eq (pcongr hr)) (matEq_of_eq (power_succ U' h' v'))
      · have hr : _ ⊢[PRAAx] rem (one + v') N' ≐ zero :=
          (div_mod_unique_at (Common.pos_of_one_le hN')
            ((hsum.eqTrans heq).eqTrans (by ipra_ring : _ ⊢[PRAAx] N' ≐ N' * one + zero)) hN').andE₂
        exact ipra_chain matEq_trans [
          matEq_of_eq (pcongr hr),
          matEq_of_eq (power_zero U' h'),
          matEq_symm hUN',
          matEq_symm (matEq_of_eq (pcongr heq)),
          matEq_of_eq (power_succ U' h' v')]
    have hcomm_Bq : Γ₁ ⊢[PRAAx] matEq
        (matMul (matMul U' (power U' h' v') h' h' h') (power B' h' (quo (one + v') N')) h' h' h')
        (matMul (power B' h' (quo (one + v') N')) (matMul U' (power U' h' v') h' h' h') h' h' h') h' h' := by
      have hps := matEq_of_eq (Γ := Γ₁) (M := h') (N := h') (power_succ U' h' v')
      have hc1 : Γ₁ ⊢[PRAAx] commutes B' (power U' h' (succ v')) h' :=
        RationalCyclicAction.commute_power (succ v') hBU'
      have hc2 : Γ₁ ⊢[PRAAx] commutes (matMul U' (power U' h' v') h' h' h') B' h' :=
        matEq_trans (matMul_congr_left B' h' h' h' (matEq_symm hps))
          (matEq_trans (matEq_symm hc1) (matMul_congr_right B' h' h' h' hps))
      exact RationalCyclicAction.commute_power (quo (one + v') N') hc2
    have hres := matEq_trans hL (matEq_trans
      (matMul_congr_right (block N' h' (rem (one + v') N')) d' h' h'
        (matEq_trans (matMul_congr_left _ h' h' h' hpow_eq) hcomm_Bq))
      (matEq_symm hR))
    rw [show Syn.shift (matMul Sig W d d d) = matMul Sig' W' d' d' d' by
          simp only [Sig, W, Sig', W', U', N', h', d', Syn.shift, subst_matMul, subst_blockPowerAction,
            subst_regRep, subst_block, subst_stdCol, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero],
        show Syn.shift (matMul (matMul W D d d d) Sig d d d) =
          matMul (matMul W' D' d' d' d') Sig' d' d' d' by
          simp only [Sig, D, W, Sig', D', W', U', N', h', d', Syn.shift, subst_matMul,
            subst_blockPowerAction, subst_diagBasePower, subst_regRep, subst_block, subst_stdCol,
            InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]]
    exact hres
  exact ipra_and [hSig0, hDJ0, hDW, hSigW]

/-- Table-free specialization of `blockShift_internal_kummer_twist` for
`blockShiftTable F B N h`. -/
theorem blockShiftTable_internal_kummer_twist {F B U N h d : PTm n}
    (hN2 : Γ ⊢[PRAAx] le two N) (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (halg_q : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hU : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h U)
    (hUN : Γ ⊢[PRAAx] matEq (power U h N) (identityMat h) h h) :
    let E := blockShiftTable F B N h
    let Sig := blockPowerAction U N h
    let D := diagBasePower U N h one
    let W := regRep E d (matMul (block N h one) (stdCol h zero) d h one)
    let J₀ := inclusion N h
    Γ ⊢[PRAAx]
      (matEq (matMul Sig J₀ d d h) J₀ d h ⋏
       matEq (matMul D J₀ d d h) (matMul J₀ U d h h) d h ⋏
       commutes D W d ⋏
       matEq (matMul Sig W d d d) (matMul (matMul W D d d d) Sig d d d) d d) := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one two) hN2
  have htab := blockShiftTable_isBlockShiftTable (F := F) (B := B) (N := N) (h := h) dim
  have halg_p := blockShiftTable_isCommRatAlg halg_q hN hh dim hB
  exact blockShift_internal_kummer_twist hN2 hh dim halg_p halg_q htab hB hU hUN

end InternalKummerTwist

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
