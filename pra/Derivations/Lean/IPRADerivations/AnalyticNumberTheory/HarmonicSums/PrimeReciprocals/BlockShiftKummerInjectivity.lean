import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.CyclicResidueOrbitLocking

/-! # Kummer injectivity for ambient-embedded block-shift radical tables

Eliminates the explicit `(N * h)`-dimensional retraction `L` from
`BlockShiftRadicalAlgebraField` and `CyclicResidueOrbitLocking` using an
ambient Galois twist `Sig` satisfying:

- `Sig · J₀ ≈ J₀` (fixes the embedded base field),
- `D · J₀ ≈ J₀ · U` (represents the base cyclic generator `U` on `Ω`),
- `D · W ≈ W · D` (commutes with multiplication by the radical `W`),
- `Sig · W ≈ (W · D) · Sig` (twists `W` by `D`).

Organized in 4 sections:

1. **Section 1 (`KummerTwistingIntertwining`)**:
   - `power_intertwine_rect`, `sigma_twist_power_base`.
   - `radicalAmbientEmbed_intertwines_blockPowerAction`.
   - `diagBasePower`, `diagBasePower_block`, `rowBlock_diagBasePower`,
     `radicalAmbientEmbed_intertwines_diagBasePower`.
2. **Section 2 (`UpperBlockEliminator`)**:
   - `elimAbove`, `ambientElim` (defined via `rec2`, marked `[irreducible]`).
   - `radicalAmbientEmbed_intertwines_elimAbove`, `rowBlock_elimAbove_kill`,
     `rowBlock_zero_elimAbove_cancel`.
   - `col_decomp_of_higher_zero`, `col_zero_of_all_rowBlocks_zero`,
     `kummer_kernel_firstBlock_zero`.
3. **Section 3 (`DownwardBlockPeeling`)**:
   - `shiftDownSummand`, `shiftDownMat`, `shiftDownMat_block_zero`,
     `shiftDownMat_block_succ`, `rowBlock_shiftDownMat`,
     `rowBlock_zero_power_shiftDown`, `radicalAmbientEmbed_shiftDown_decomp`.
   - `kummer_all_blocks_zero`, `radicalAmbientEmbed_injective_of_kummer_twist`.
4. **Section 4 (`KummerRadicalFieldAndOrders`)**:
   - `ambient_radical_left_inverse`, `ambient_radical_left_inverse_of_nonzero_det`.
   - `blockShift_isRatField_of_kummer_twist`,
     `blockShift_isRatField_of_base_kummer_twist`,
     `blockShift_orderData_of_base_kummer_twist`.
   - `blockShift_kummer_cyclicInclusion`,
     `blockShift_kummer_eulerProjection`,
     `blockShift_kummer_orbit_locks_residueTag`.

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant
  (isRatField subst_isRatField isRatField_zero_or_nonzero_regRep)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd subst_matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
   matNeg matNeg_congr_matEq matMul_zero_left matMul_zero_right zeroMat subst_zeroMat zeroMat_at)
open LeanProofs.IPRA.Analysis.RationalCyclicAction
  (commutes subst_commutes power subst_power power_zero power_succ
   commute_power freePowers integralCycle)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (freePowers_at)
open LeanProofs.IPRA.Analysis.RationalFirstBlock
  (block subst_block inclusion projection)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne scalarZero)
open LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
  (matSum subst_matSum matSum_zero matSum_succ)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerBasis integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalKroneckerProduct
  (matKron subst_matKron matMul_matKron matKron_congr_matEq)
open LeanProofs.IPRA.Analysis.RationalLatticeBox (stdRow subst_stdRow)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat subst_identityMat identityMat_diag matEq subst_matEq matEq_at matEq_of_eq
   matEq_refl matEq_symm matEq_trans matMul subst_matMul matMul_assoc matMul_congr_left
   matMul_congr_right matMul_id_left matMul_id_right)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity
  (matMul_add_left matMul_neg_left)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
  (matMul_sub_left matMul_sub_right matSub subst_matSub matSub_anti matSub_congr_matEq matSub_self)
open LeanProofs.IPRA.Analysis.RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open LeanProofs.IPRA.Analysis.RationalRegularTransport (transportAt subst_transportAt)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (inRegAlg isCommRatAlg subst_isCommRatAlg regRep subst_regRep regRep_comm
   regRep_congr_matEq regRep_stdCol stdCol subst_stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Local shared helpers
-- ============================================================================

section LocalHelpers

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem block_congr_idx_k (N h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] block N h a ≐ block N h b :=
  RewriteTactics.eqCongrPairs_of_eq (block (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem rowBlock_congr_idx_k (N h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rowBlock N h a ≐ rowBlock N h b :=
  RewriteTactics.eqCongrPairs_of_eq (rowBlock (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_rowBlock, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_rowBlock, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem power_congr_exp_k (A m : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] power A m a ≐ power A m b :=
  RewriteTactics.eqCongrPairs_of_eq (power (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨A, A, .eqRefl A⟩, ⟨m, m, .eqRefl m⟩]
    (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem matSum_mul_succ_k (F : PTm 2) (j y m B c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSum F (succ j) y m) B m m c)
      (matAdd (matMul (matSum F j y m) B m m c) (matMul (inst2 F j y) B m m c) m c) m c :=
  matEq_trans (matMul_congr_left B m m c (matSum_succ F j y m))
    (matMul_add_left (matSum F j y m) (inst2 F j y) B m m c)

private theorem power_eq_id_k {A m : PTm n} (k : PTm n)
    (hA : Γ ⊢[PRAAx] matEq A (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (power A m k) (identityMat m) m m := by
  ipra_binduct k using [subst_matEq, subst_power, subst_identityMat]
  · exact matEq_of_eq (power_zero A m)
  · ipra_step [ih] with [hA] using [subst_matEq, subst_power, subst_identityMat]
    exact ipra_chain matEq_trans [
      matEq_of_eq (power_succ _ _ _),
      matMul_congr_left _ _ _ _ hA,
      matMul_id_left _ _ _,
      ih]

private theorem commute_symm_k {A B m : PTm n} (h : Γ ⊢[PRAAx] commutes A B m) :
    Γ ⊢[PRAAx] commutes B A m :=
  matEq_symm h

private theorem matEq_of_matNeg_zero_k {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matSub A B M N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] matEq (matSub B A M N) (zeroMat M N) M N :=
  ipra_chain matEq_trans [
    matSub_anti A B M N,
    matNeg_congr_matEq h,
    matNeg_congr_matEq (matEq_symm (matSub_self (zeroMat M N) M N)),
    matEq_symm (matSub_anti (zeroMat M N) (zeroMat M N) M N),
    matSub_self (zeroMat M N) M N]

end LocalHelpers

-- ============================================================================
-- Section 1: Ambient Galois twisting and operator intertwining
-- ============================================================================

section KummerTwistingIntertwining

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rectangular power intertwining: `D · J₀ ≈ J₀ · U` lifts to `D^k · J₀ ≈ J₀ · U^k`. -/
theorem power_intertwine_rect {D J₀ U r h : PTm n} (k : PTm n)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h) :
    Γ ⊢[PRAAx] matEq (matMul (power D r k) J₀ r r h) (matMul J₀ (power U h k) r h h) r h := by
  ipra_binduct k using [subst_matEq, subst_matMul, subst_power]
  · exact ipra_chain matEq_trans [
      matMul_congr_left J₀ r r h (matEq_of_eq (power_zero D r)),
      matMul_id_left J₀ r h,
      matEq_symm (matMul_id_right J₀ r h),
      matMul_congr_right J₀ r h h (matEq_symm (matEq_of_eq (power_zero U h)))]
  · ipra_step [ih] with [hDJ₀] using [subst_matEq, subst_matMul, subst_power]
    ipra_scope j sh Δ
    let D' := sh D; let J₀' := sh J₀; let U' := sh U; let r' := sh r; let h' := sh h
    exact ipra_chain matEq_trans [
      matMul_congr_left J₀' r' r' h' (matEq_of_eq (power_succ D' r' j)),
      matMul_assoc D' (power D' r' j) J₀' r' r' r' h',
      matMul_congr_right D' r' r' h' ih,
      matEq_symm (matMul_assoc D' J₀' (power U' h' j) r' r' h' h'),
      matMul_congr_left (power U' h' j) r' h' h' hDJ₀,
      matMul_assoc J₀' U' (power U' h' j) r' h' h' h',
      matMul_congr_right J₀' r' h' h' (matEq_symm (matEq_of_eq (power_succ U' h' j)))]

/-- Kummer twist on a single radical block:
`Sig · (W^u · J₀) ≈ (W^u · J₀) · U^u`. -/
theorem sigma_twist_power_base {Sig D W J₀ U r h : PTm n} (u : PTm n)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] matEq (matMul Sig (matMul (power W r u) J₀ r r h) r r h)
      (matMul (matMul (power W r u) J₀ r r h) (power U h u) r h h) r h := by
  ipra_binduct u using [subst_matEq, subst_matMul, subst_power]
  · have hz : Γ ⊢[PRAAx] matEq (matMul (power W r zero) J₀ r r h) J₀ r h :=
      matEq_trans (matMul_congr_left J₀ r r h (matEq_of_eq (power_zero W r)))
        (matMul_id_left J₀ r h)
    exact ipra_chain matEq_trans [
      matMul_congr_right Sig r r h hz,
      hSig₀,
      matEq_symm (matMul_id_right J₀ r h),
      matMul_congr_left (identityMat h) r h h (matEq_symm hz),
      matMul_congr_right (matMul (power W r zero) J₀ r r h) r h h
        (matEq_symm (matEq_of_eq (power_zero U h)))]
  · ipra_step [ih] with [hSig₀, hDJ₀, hDW, hSigW] using [subst_matEq, subst_matMul, subst_power, subst_commutes]
    ipra_scope j sh Δ
    let Sig' := sh Sig; let D' := sh D; let W' := sh W
    let J₀' := sh J₀; let U' := sh U; let r' := sh r; let h' := sh h
    let Wj := power W' r' j
    let Uj := power U' h' j
    let Bj := matMul Wj J₀' r' r' h'
    have hDWj : Δ ⊢[PRAAx] matEq (matMul D' Wj r' r' r') (matMul Wj D' r' r' r') r' r' :=
      commute_power j hDW
    have hDBj : Δ ⊢[PRAAx] matEq (matMul D' Bj r' r' h') (matMul Bj U' r' h' h') r' h' :=
      ipra_chain matEq_trans [
        matEq_symm (matMul_assoc D' Wj J₀' r' r' r' h'),
        matMul_congr_left J₀' r' r' h' hDWj,
        matMul_assoc Wj D' J₀' r' r' r' h',
        matMul_congr_right Wj r' r' h' hDJ₀,
        matEq_symm (matMul_assoc Wj J₀' U' r' r' h' h')]
    have hBs : Δ ⊢[PRAAx] matEq (matMul (power W' r' (succ j)) J₀' r' r' h')
        (matMul W' Bj r' r' h') r' h' :=
      matEq_trans (matMul_congr_left J₀' r' r' h' (matEq_of_eq (power_succ W' r' j)))
        (matMul_assoc W' Wj J₀' r' r' r' h')
    exact ipra_chain matEq_trans [
      matMul_congr_right Sig' r' r' h' hBs,
      matEq_symm (matMul_assoc Sig' W' Bj r' r' r' h'),
      matMul_congr_left Bj r' r' h' hSigW,
      matMul_assoc (matMul W' D' r' r' r') Sig' Bj r' r' r' h',
      matMul_congr_right (matMul W' D' r' r' r') r' r' h' ih,
      matEq_symm (matMul_assoc (matMul W' D' r' r' r') Bj Uj r' r' h' h'),
      matMul_congr_left Uj r' h' h' (matMul_assoc W' D' Bj r' r' r' h'),
      matMul_congr_left Uj r' h' h' (matMul_congr_right W' r' r' h' hDBj),
      matMul_congr_left Uj r' h' h' (matEq_symm (matMul_assoc W' Bj U' r' r' h' h')),
      matMul_assoc (matMul W' Bj r' r' h') U' Uj r' h' h' h',
      matMul_congr_left (matMul U' Uj h' h' h') r' h' h' (matEq_symm hBs),
      matMul_congr_right (matMul (power W' r' (succ j)) J₀' r' r' h') r' h' h'
        (matEq_symm (matEq_of_eq (power_succ U' h' j)))]

private theorem radicalAmbientEmbed_intertwines_blockPowerAction_at
    {Sig D W J₀ U N h r d u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) :
    let J := radicalAmbientEmbed W J₀ N h r d
    let Bu := block N h u
    Γ ⊢[PRAAx] matEq (matMul (matMul Sig J r r d) Bu r d h)
      (matMul (matMul J (blockPowerAction U N h) r d d) Bu r d h) r h := by
  intro J Bu
  have s1 := matMul_assoc (Γ := Γ) Sig J Bu r r d h
  have s2 := matMul_congr_right (Γ := Γ) Sig r r h
    (radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hu dim)
  have s3 := sigma_twist_power_base u hSig₀ hDJ₀ hDW hSigW
  have s4 := matMul_congr_left (Γ := Γ) (power U h u) r h h
    (matEq_symm (radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hu dim))
  have s5 := matMul_assoc (Γ := Γ) J Bu (power U h u) r d h h
  have s6 := matMul_congr_right (Γ := Γ) J r d h
    (matEq_symm (blockPowerAction_block (U := U) hu dim))
  have s7 := matEq_symm (matMul_assoc (Γ := Γ) J (blockPowerAction U N h) Bu r d d h)
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
    (matEq_trans s5 (matEq_trans s6 s7)))))

/-- `radicalAmbientEmbed` intertwines the ambient twist `Sig` with `blockPowerAction U N h`. -/
theorem radicalAmbientEmbed_intertwines_blockPowerAction
    {Sig D W J₀ U N h r d : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) :
    let J := radicalAmbientEmbed W J₀ N h r d
    Γ ⊢[PRAAx] matEq (matMul Sig J r r d)
      (matMul J (blockPowerAction U N h) r d d) r d := by
  intro J
  apply matEq_of_blockColEq hh dim
  unfold blockColEq
  refine .allI (.impI ?_)
  have hdim' : List.map Fm.shift Γ ⊢[PRAAx] Syn.shift d ≐ Syn.shift N * Syn.shift h := by
    have t := dim.shift; unfold Fm.shift at t; rw [Fm.subst_eq, PTm.subst_mul] at t; exact t
  have hSig₀' : List.map Fm.shift Γ ⊢[PRAAx]
      matEq (matMul (Syn.shift Sig) (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift J₀) (Syn.shift r) (Syn.shift h) := by
    have t := hSig₀.shift; unfold Fm.shift at t; rw [subst_matEq, subst_matMul] at t; exact t
  have hDJ₀' : List.map Fm.shift Γ ⊢[PRAAx]
      matEq (matMul (Syn.shift D) (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (matMul (Syn.shift J₀) (Syn.shift U) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (Syn.shift r) (Syn.shift h) := by
    have t := hDJ₀.shift; unfold Fm.shift at t; rw [subst_matEq, subst_matMul, subst_matMul] at t; exact t
  have hDW' : List.map Fm.shift Γ ⊢[PRAAx] commutes (Syn.shift D) (Syn.shift W) (Syn.shift r) := by
    have t := hDW.shift; unfold Fm.shift at t; rw [subst_commutes] at t; exact t
  have hSigW' : List.map Fm.shift Γ ⊢[PRAAx]
      matEq (matMul (Syn.shift Sig) (Syn.shift W) (Syn.shift r) (Syn.shift r) (Syn.shift r))
        (matMul (matMul (Syn.shift W) (Syn.shift D) (Syn.shift r) (Syn.shift r) (Syn.shift r))
          (Syn.shift Sig) (Syn.shift r) (Syn.shift r) (Syn.shift r))
        (Syn.shift r) (Syn.shift r) := by
    have t := hSigW.shift; unfold Fm.shift at t
    rw [subst_matEq, subst_matMul, subst_matMul, subst_matMul] at t; exact t
  have hu : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hres := radicalAmbientEmbed_intertwines_blockPowerAction_at
    hu hdim'.wk hSig₀'.wk hDJ₀'.wk hDW'.wk hSigW'.wk
  rw [show Syn.shift (matMul Sig J r r d) =
        matMul (Syn.shift Sig) (radicalAmbientEmbed (Syn.shift W) (Syn.shift J₀)
          (Syn.shift N) (Syn.shift h) (Syn.shift r) (Syn.shift d))
          (Syn.shift r) (Syn.shift r) (Syn.shift d) by
        simp only [J, Syn.shift, subst_matMul, subst_radicalAmbientEmbed],
      show Syn.shift (matMul J (blockPowerAction U N h) r d d) =
        matMul (radicalAmbientEmbed (Syn.shift W) (Syn.shift J₀)
          (Syn.shift N) (Syn.shift h) (Syn.shift r) (Syn.shift d))
          (blockPowerAction (Syn.shift U) (Syn.shift N) (Syn.shift h))
          (Syn.shift r) (Syn.shift d) (Syn.shift d) by
        simp only [J, Syn.shift, subst_matMul, subst_radicalAmbientEmbed, subst_blockPowerAction]]
  exact hres

/-- Block-diagonal scalar operator `I_N ⊗ U^k` of dimension `(N * h) × (N * h)`. -/
def diagBasePower (U N h k : PTm n) : PTm n :=
  matKron (identityMat N) (power U h k) N N h h

ipra_subst diagBasePower [subst_matKron, subst_identityMat, subst_power]

/-- Evaluating `diagBasePower U N h k` on block `u` multiplies block `u` on the right by `U^k`. -/
theorem diagBasePower_block (U N h k u : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (diagBasePower U N h k) (block N h u) (N * h) (N * h) h)
      (matMul (block N h u) (power U h k) (N * h) h h) (N * h) h := by
  have hL := matMul_matKron (Γ := Γ) (identityMat N) (power U h k) (stdCol N u) (identityMat h)
    N N one h h h
  have hR := matMul_matKron (Γ := Γ) (stdCol N u) (identityMat h) (identityMat one) (power U h k)
    N one one h h h
  have s2 := matKron_congr_matEq (matMul_id_left (Γ := Γ) (stdCol N u) N one)
    (matMul_id_right (Γ := Γ) (power U h k) h h)
  have s3 := matKron_congr_matEq (matEq_symm (matMul_id_right (Γ := Γ) (stdCol N u) N one))
    (matEq_symm (matMul_id_left (Γ := Γ) (power U h k) h h))
  have hchain := matEq_trans hL (matEq_trans s2 (matEq_trans s3 (matEq_symm hR)))
  ipra_rw [one_mul h] at hchain using [subst_matEq, subst_matMul, subst_matKron, subst_identityMat, subst_power, subst_stdCol]
  exact matEq_trans hchain
    (matMul_congr_right (Γ := Γ) (block N h u) (N * h) h h
      (RationalMetricGraph.kron_one_left (Γ := Γ) (power U h k) h h))

attribute [irreducible] diagBasePower

private theorem rowBlock_diagBasePower_at {U N h k u v : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (hv : Γ ⊢[PRAAx] lt v N) :
    let m := N * h
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (rowBlock N h u) (diagBasePower U N h k) h m m) (block N h v) h m h)
      (matMul (matMul (power U h k) (rowBlock N h u) h h m) (block N h v) h m h) h h := by
  intro m
  let Ru := rowBlock N h u
  let Bv := block N h v
  let Uk := power U h k
  have hL : Γ ⊢[PRAAx] matEq
      (matMul (matMul Ru (diagBasePower U N h k) h m m) Bv h m h)
      (matMul (matMul Ru Bv h m h) Uk h h h) h h :=
    matEq_trans (matMul_assoc (Γ := Γ) Ru (diagBasePower U N h k) Bv h m m h)
      (matEq_trans (matMul_congr_right (Γ := Γ) Ru h m h (diagBasePower_block U N h k v))
        (matEq_symm (matMul_assoc (Γ := Γ) Ru Bv Uk h m h h)))
  have hR := matMul_assoc (Γ := Γ) Uk Ru Bv h h m h
  ipra_cases eq_or_ne u v as [heq, hne] with [hu, hv, hL, hR]
  · have hB : _ ⊢[PRAAx] matEq Bv (block N h u) m h :=
      matEq_of_eq (block_congr_idx_k N h heq.eqSymm)
    have s1 := matMul_congr_left (Γ := _) Uk h h h
      (matEq_trans (matMul_congr_right (Γ := _) Ru h m h hB) (rowBlock_block_eq hu (.eqRefl m)))
    have s4 := matMul_congr_right (Γ := _) Uk h h h
      (matEq_trans (matEq_symm (rowBlock_block_eq hu (.eqRefl m)))
        (matMul_congr_right (Γ := _) Ru h m h (matEq_symm hB)))
    exact matEq_trans hL (matEq_trans s1
      (matEq_trans (matMul_id_left Uk h h)
        (matEq_trans (matEq_symm (matMul_id_right Uk h h)) (matEq_trans s4 (matEq_symm hR)))))
  · have s1 := matMul_congr_left (Γ := _) Uk h h h (rowBlock_block_ne hu hv hne (.eqRefl m))
    have s4 := matMul_congr_right (Γ := _) Uk h h h (matEq_symm (rowBlock_block_ne hu hv hne (.eqRefl m)))
    exact matEq_trans hL (matEq_trans s1
      (matEq_trans (matMul_zero_left h h h Uk)
        (matEq_trans (matEq_symm (matMul_zero_right h h h Uk)) (matEq_trans s4 (matEq_symm hR)))))

/-- Reading row block `u` of `diagBasePower U N h k` multiplies row block `u` on the left by `U^k`. -/
theorem rowBlock_diagBasePower {U N h k u : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (hu : Γ ⊢[PRAAx] lt u N) :
    Γ ⊢[PRAAx] matEq
      (matMul (rowBlock N h u) (diagBasePower U N h k) h (N * h) (N * h))
      (matMul (power U h k) (rowBlock N h u) h h (N * h)) h (N * h) := by
  apply matEq_of_blockColEq hh (.eqRefl (N * h))
  unfold blockColEq
  refine .allI (.impI ?_)
  have hu' : List.map Fm.shift Γ ⊢[PRAAx] lt (Syn.shift u) (Syn.shift N) := by
    have t := hu.shift; unfold Fm.shift at t; rw [subst_lt] at t; exact t
  have hv : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hres := rowBlock_diagBasePower_at (U := Syn.shift U) (N := Syn.shift N)
    (h := Syn.shift h) (k := Syn.shift k) hu'.wk hv
  rw [show Syn.shift (matMul (rowBlock N h u) (diagBasePower U N h k) h (N * h) (N * h)) =
        matMul (rowBlock (Syn.shift N) (Syn.shift h) (Syn.shift u))
          (diagBasePower (Syn.shift U) (Syn.shift N) (Syn.shift h) (Syn.shift k))
          (Syn.shift h) (Syn.shift N * Syn.shift h) (Syn.shift N * Syn.shift h) by
        simp only [Syn.shift, subst_matMul, subst_rowBlock, subst_diagBasePower, PTm.subst_mul],
      show Syn.shift (matMul (power U h k) (rowBlock N h u) h h (N * h)) =
        matMul (power (Syn.shift U) (Syn.shift h) (Syn.shift k))
          (rowBlock (Syn.shift N) (Syn.shift h) (Syn.shift u))
          (Syn.shift h) (Syn.shift h) (Syn.shift N * Syn.shift h) by
        simp only [Syn.shift, subst_matMul, subst_power, subst_rowBlock, PTm.subst_mul],
      show Syn.shift (N * h) = Syn.shift N * Syn.shift h by simp only [Syn.shift, PTm.subst_mul]]
  exact hres

private theorem radicalAmbientEmbed_intertwines_diagBasePower_at
    {D W J₀ U N h r k u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r) :
    let m := N * h
    let J := radicalAmbientEmbed W J₀ N h r m
    let Bu := block N h u
    Γ ⊢[PRAAx] matEq (matMul (matMul (power D r k) J r r m) Bu r m h)
      (matMul (matMul J (diagBasePower U N h k) r m m) Bu r m h) r h := by
  intro m J Bu
  let Dk := power D r k
  let Wu := power W r u
  let Uk := power U h k
  have hDkWu : Γ ⊢[PRAAx] matEq (matMul Dk Wu r r r) (matMul Wu Dk r r r) r r :=
    commute_power u (commute_symm_k (commute_power k (commute_symm_k hDW)))
  have s1 := matMul_assoc (Γ := Γ) Dk J Bu r r m h
  have s2 := matMul_congr_right (Γ := Γ) Dk r r h
    (radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hu (.eqRefl m))
  have s3 := matEq_symm (matMul_assoc (Γ := Γ) Dk Wu J₀ r r r h)
  have s4 := matMul_congr_left (Γ := Γ) J₀ r r h hDkWu
  have s5 := matMul_assoc (Γ := Γ) Wu Dk J₀ r r r h
  have s6 := matMul_congr_right (Γ := Γ) Wu r r h (power_intertwine_rect k hDJ₀)
  have s7 := matEq_symm (matMul_assoc (Γ := Γ) Wu J₀ Uk r r h h)
  have s8 := matMul_congr_left (Γ := Γ) Uk r h h
    (matEq_symm (radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hu (.eqRefl m)))
  have s9 := matMul_assoc (Γ := Γ) J Bu Uk r m h h
  have s10 := matMul_congr_right (Γ := Γ) J r m h (matEq_symm (diagBasePower_block U N h k u))
  have s11 := matEq_symm (matMul_assoc (Γ := Γ) J (diagBasePower U N h k) Bu r m m h)
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
    (matEq_trans s5 (matEq_trans s6 (matEq_trans s7 (matEq_trans s8
      (matEq_trans s9 (matEq_trans s10 s11)))))))))

/-- `radicalAmbientEmbed` intertwines `D^k` with `diagBasePower U N h k`. -/
theorem radicalAmbientEmbed_intertwines_diagBasePower
    {D W J₀ U N h r k : PTm n}
    (hh : Γ ⊢[PRAAx] le one h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r) :
    let J := radicalAmbientEmbed W J₀ N h r (N * h)
    Γ ⊢[PRAAx] matEq (matMul (power D r k) J r r (N * h))
      (matMul J (diagBasePower U N h k) r (N * h) (N * h)) r (N * h) := by
  intro J
  apply matEq_of_blockColEq hh (.eqRefl (N * h))
  unfold blockColEq
  refine .allI (.impI ?_)
  have hDJ₀' : List.map Fm.shift Γ ⊢[PRAAx]
      matEq (matMul (Syn.shift D) (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (matMul (Syn.shift J₀) (Syn.shift U) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (Syn.shift r) (Syn.shift h) := by
    have t := hDJ₀.shift; unfold Fm.shift at t; rw [subst_matEq, subst_matMul, subst_matMul] at t; exact t
  have hDW' : List.map Fm.shift Γ ⊢[PRAAx] commutes (Syn.shift D) (Syn.shift W) (Syn.shift r) := by
    have t := hDW.shift; unfold Fm.shift at t; rw [subst_commutes] at t; exact t
  have hu : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hres := radicalAmbientEmbed_intertwines_diagBasePower_at
    (D := Syn.shift D) (W := Syn.shift W) (J₀ := Syn.shift J₀) (U := Syn.shift U)
    (N := Syn.shift N) (h := Syn.shift h) (r := Syn.shift r) (k := Syn.shift k)
    hu hDJ₀'.wk hDW'.wk
  rw [show Syn.shift (matMul (power D r k) J r r (N * h)) =
        matMul (power (Syn.shift D) (Syn.shift r) (Syn.shift k))
          (radicalAmbientEmbed (Syn.shift W) (Syn.shift J₀) (Syn.shift N) (Syn.shift h)
            (Syn.shift r) (Syn.shift N * Syn.shift h))
          (Syn.shift r) (Syn.shift r) (Syn.shift N * Syn.shift h) by
        simp only [J, Syn.shift, subst_matMul, subst_power, subst_radicalAmbientEmbed, PTm.subst_mul],
      show Syn.shift (matMul J (diagBasePower U N h k) r (N * h) (N * h)) =
        matMul (radicalAmbientEmbed (Syn.shift W) (Syn.shift J₀) (Syn.shift N) (Syn.shift h)
            (Syn.shift r) (Syn.shift N * Syn.shift h))
          (diagBasePower (Syn.shift U) (Syn.shift N) (Syn.shift h) (Syn.shift k))
          (Syn.shift r) (Syn.shift N * Syn.shift h) (Syn.shift N * Syn.shift h) by
        simp only [J, Syn.shift, subst_matMul, subst_diagBasePower, subst_radicalAmbientEmbed, PTm.subst_mul],
      show Syn.shift (N * h) = Syn.shift N * Syn.shift h by simp only [Syn.shift, PTm.subst_mul]]
  exact hres

end KummerTwistingIntertwining

-- ============================================================================
-- Section 2: Upper-block eliminator and block-0 kernel vanishing
-- ============================================================================

section UpperBlockEliminator

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def elimAboveStart : PTm 1 :=
  let N := fstT (sndT (var 0))
  let h := sndT (sndT (var 0))
  identityMat (N * h)

private def elimAboveNext : PTm 3 :=
  let j := var 0
  let prev := var 1
  let U := fstT (var 2)
  let N := fstT (sndT (var 2))
  let h := sndT (sndT (var 2))
  let m := N * h
  matMul (matSub (blockPowerAction U N h) (diagBasePower U N h (succ j)) m m) prev m m m

/-- Upper-block eliminator `∏_{j=1}^{m} (S - I_N ⊗ U^j)` on dimension `N * h`. -/
def elimAbove (U N h m : PTm n) : PTm n :=
  ap2 (rec2 elimAboveStart elimAboveNext) m (pairT U (pairT N h))

ipra_subst elimAbove [subst_ap2, subst_pairT]

theorem elimAbove_zero (U N h : PTm n) :
    Γ ⊢[PRAAx] elimAbove U N h zero ≐ identityMat (N * h) := by
  unfold elimAbove
  refine (rec2_zero (Γ := Γ) elimAboveStart elimAboveNext (pairT U (pairT N h))).eqTrans ?_
  simp only [elimAboveStart, subst_identityMat, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [subst_identityMat]

theorem elimAbove_succ (U N h j : PTm n) :
    Γ ⊢[PRAAx] elimAbove U N h (succ j) ≐
      matMul (matSub (blockPowerAction U N h) (diagBasePower U N h (succ j)) (N * h) (N * h))
        (elimAbove U N h j) (N * h) (N * h) (N * h) := by
  unfold elimAbove
  refine (rec2_succ (Γ := Γ) elimAboveStart elimAboveNext j (pairT U (pairT N h))).eqTrans ?_
  simp only [elimAboveNext, subst_matMul, subst_matSub, subst_blockPowerAction, subst_diagBasePower,
    PTm.subst_succ, PTm.subst_mul, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_pair_simp using [subst_matMul, subst_matSub, subst_blockPowerAction, subst_diagBasePower]

attribute [irreducible] elimAboveStart elimAboveNext elimAbove

private def ambientElimStart : PTm 1 :=
  identityMat (sndT (sndT (var 0)))

private def ambientElimNext : PTm 3 :=
  let j := var 0
  let prev := var 1
  let Sig := fstT (var 2)
  let D := fstT (sndT (var 2))
  let r := sndT (sndT (var 2))
  matMul (matSub Sig (power D r (succ j)) r r) prev r r r

/-- Ambient eliminator `∏_{j=1}^{m} (Sig - D^j)` on dimension `r`. -/
def ambientElim (Sig D r m : PTm n) : PTm n :=
  ap2 (rec2 ambientElimStart ambientElimNext) m (pairT Sig (pairT D r))

ipra_subst ambientElim [subst_ap2, subst_pairT]

theorem ambientElim_zero (Sig D r : PTm n) :
    Γ ⊢[PRAAx] ambientElim Sig D r zero ≐ identityMat r := by
  unfold ambientElim
  refine (rec2_zero (Γ := Γ) ambientElimStart ambientElimNext (pairT Sig (pairT D r))).eqTrans ?_
  simp only [ambientElimStart, subst_identityMat, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [subst_identityMat]

theorem ambientElim_succ (Sig D r j : PTm n) :
    Γ ⊢[PRAAx] ambientElim Sig D r (succ j) ≐
      matMul (matSub Sig (power D r (succ j)) r r) (ambientElim Sig D r j) r r r := by
  unfold ambientElim
  refine (rec2_succ (Γ := Γ) ambientElimStart ambientElimNext j (pairT Sig (pairT D r))).eqTrans ?_
  simp only [ambientElimNext, subst_matMul, subst_matSub, subst_power,
    PTm.subst_succ, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_pair_simp using [subst_matMul, subst_matSub, subst_power]

attribute [irreducible] ambientElimStart ambientElimNext ambientElim

/-- `radicalAmbientEmbed` intertwines `ambientElim` with `elimAbove`. -/
theorem radicalAmbientEmbed_intertwines_elimAbove
    {Sig D W J₀ U N h r : PTm n} (m : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) :
    let J := radicalAmbientEmbed W J₀ N h r (N * h)
    Γ ⊢[PRAAx] matEq (matMul (ambientElim Sig D r m) J r r (N * h))
      (matMul J (elimAbove U N h m) r (N * h) (N * h)) r (N * h) := by
  intro J
  dsimp only [J]
  ipra_binduct m using [subst_matEq, subst_matMul, subst_ambientElim, subst_elimAbove,
    subst_radicalAmbientEmbed, PTm.subst_mul]
  · have b1 := matMul_congr_left (Γ := Γ) J r r (N * h) (matEq_of_eq (ambientElim_zero Sig D r))
    have b2 := matMul_id_left (Γ := Γ) J r (N * h)
    have b3 := matEq_symm (matMul_id_right (Γ := Γ) J r (N * h))
    have b4 := matMul_congr_right (Γ := Γ) J r (N * h) (N * h)
      (matEq_symm (matEq_of_eq (elimAbove_zero U N h)))
    exact matEq_trans b1 (matEq_trans b2 (matEq_trans b3 b4))
  · ipra_step [ih] with [hh, hSig₀, hDJ₀, hDW, hSigW] using
      [subst_matEq, subst_matMul, subst_ambientElim, subst_elimAbove,
       subst_radicalAmbientEmbed, subst_commutes, PTm.subst_mul]
    ipra_scope j sh Δ
    let Sig' := sh Sig; let D' := sh D; let W' := sh W
    let J₀' := sh J₀; let U' := sh U; let N' := sh N
    let h' := sh h; let r' := sh r; let m' := N' * h'
    let J' := radicalAmbientEmbed W' J₀' N' h' r' m'
    let Afac := matSub Sig' (power D' r' (succ j)) r' r'
    let Bfac := matSub (blockPowerAction U' N' h') (diagBasePower U' N' h' (succ j)) m' m'
    let AE := ambientElim Sig' D' r' j
    let EE := elimAbove U' N' h' j
    have hS := radicalAmbientEmbed_intertwines_blockPowerAction
      (Sig := Sig') (D := D') (W := W') (J₀ := J₀') (U := U') (N := N') (h := h') (r := r') (d := m')
      hh (.eqRefl m') hSig₀ hDJ₀ hDW hSigW
    have hDk := radicalAmbientEmbed_intertwines_diagBasePower
      (D := D') (W := W') (J₀ := J₀') (U := U') (N := N') (h := h') (r := r') (k := succ j)
      hh hDJ₀ hDW
    have f1 := matMul_sub_left (Γ := Δ) Sig' (power D' r' (succ j)) J' r' r' m'
    have f2 := matSub_congr_matEq hS hDk
    have f3 := matEq_symm (matMul_sub_right (Γ := Δ) J'
      (blockPowerAction U' N' h') (diagBasePower U' N' h' (succ j)) r' m' m')
    have hfac : Δ ⊢[PRAAx] matEq (matMul Afac J' r' r' m') (matMul J' Bfac r' m' m') r' m' :=
      matEq_trans f1 (matEq_trans f2 f3)
    have s1 := matMul_congr_left (Γ := Δ) J' r' r' m' (matEq_of_eq (ambientElim_succ Sig' D' r' j))
    have s2 := matMul_assoc (Γ := Δ) Afac AE J' r' r' r' m'
    have s3 := matMul_congr_right (Γ := Δ) Afac r' r' m' ih
    have s4 := matEq_symm (matMul_assoc (Γ := Δ) Afac J' EE r' r' m' m')
    have s5 := matMul_congr_left (Γ := Δ) EE r' m' m' hfac
    have s6 := matMul_assoc (Γ := Δ) J' Bfac EE r' m' m' m'
    have s7 := matMul_congr_right (Γ := Δ) J' r' m' m'
      (matEq_symm (matEq_of_eq (elimAbove_succ U' N' h' j)))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
      (matEq_trans s5 (matEq_trans s6 s7)))))

/-- `elimAbove U N h m` annihilates every row block `u` with `1 ≤ u ≤ m < N`. -/
theorem rowBlock_elimAbove_kill {U N h u : PTm n} (m : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hu1 : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] lt m N ⟶ le u m ⟶
      matEq (matMul (rowBlock N h u) (elimAbove U N h m) h (N * h) (N * h))
        (zeroMat h (N * h)) h (N * h) := by
  ipra_binduct m using [subst_lt, subst_le, subst_matEq, subst_matMul, subst_rowBlock,
    subst_elimAbove, subst_zeroMat, PTm.subst_mul]
  · ipra_enter [_h0, hu0] with [hu1] using [subst_lt, subst_le]
    exact lt_zero_absurd _ (le_trans hu1 hu0)
  · ipra_step [ih] with [hh, hu1] using [subst_lt, subst_le, subst_matEq, subst_matMul,
      subst_rowBlock, subst_elimAbove, subst_zeroMat, PTm.subst_mul]
    ipra_enter [hsmN, husm] with [ih, hh, hu1] using [subst_lt, subst_le, subst_matEq, subst_matMul,
      subst_rowBlock, subst_elimAbove, subst_zeroMat, PTm.subst_mul]
    ipra_scope j sh Δ
    let U' := sh U; let N' := sh N; let h' := sh h; let u' := sh u; let m' := N' * h'
    let Ru := rowBlock N' h' u'
    let S := blockPowerAction U' N' h'
    let Ds := diagBasePower U' N' h' (succ j)
    let Ej := elimAbove U' N' h' j
    have huN : Δ ⊢[PRAAx] lt u' N' := lt_of_le_of_lt husm hsmN
    have hfac : Δ ⊢[PRAAx] matEq
        (matMul Ru (matSub S Ds m' m') h' m' m')
        (matMul (matSub (power U' h' u') (power U' h' (succ j)) h' h') Ru h' h' m')
        h' m' :=
      ipra_chain matEq_trans [
        matMul_sub_right Ru S Ds h' m' m',
        matSub_congr_matEq
          (rowBlock_blockPowerAction huN hh (.eqRefl m'))
          (rowBlock_diagBasePower hh huN),
        matEq_symm (matMul_sub_left (power U' h' u') (power U' h' (succ j)) Ru h' h' m')]
    have hstep := ipra_chain matEq_trans [
      matMul_congr_right Ru h' m' m' (matEq_of_eq (elimAbove_succ U' N' h' j)),
      matEq_symm (matMul_assoc Ru (matSub S Ds m' m') Ej h' m' m' m'),
      matMul_congr_left Ej h' m' m' hfac,
      matMul_assoc (matSub (power U' h' u') (power U' h' (succ j)) h' h') Ru Ej h' h' m' m']
    ipra_cases lt_succ_cases (Common.succ_le_succ husm) as [huj, heq] with [ih, hsmN, hstep]
    · have hjN : _ ⊢[PRAAx] lt j N' := le_of_lt hsmN
      exact ipra_chain matEq_trans [
        hstep,
        matMul_congr_right _ h' h' m' ((ih.impE hjN).impE (Common.le_of_lt_succ huj)),
        matMul_zero_right h' h' m' _]
    · have hpu : _ ⊢[PRAAx] matEq (power U' h' u') (power U' h' (succ j)) h' h' :=
        matEq_of_eq (power_congr_exp_k U' h' heq)
      exact ipra_chain matEq_trans [
        hstep,
        matMul_congr_left (matMul Ru Ej h' m' m') h' h' m'
          (matEq_trans (matSub_congr_matEq hpu (matEq_refl _ h' h'))
            (matSub_self (power U' h' (succ j)) h' h')),
        matMul_zero_left h' h' m' _]

/-- Under `freePowers U h N`, `elimAbove U N h m` (`m < N`) is injective on block `0`. -/
theorem rowBlock_zero_elimAbove_cancel {U N h Y : PTm n} (m : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hN : Γ ⊢[PRAAx] le one N)
    (hfree : Γ ⊢[PRAAx] freePowers U h N) :
    Γ ⊢[PRAAx] lt m N ⟶
      matEq (matMul (rowBlock N h zero) (matMul (elimAbove U N h m) Y (N * h) (N * h) one)
        h (N * h) one) (zeroMat h one) h one ⟶
      matEq (matMul (rowBlock N h zero) Y h (N * h) one) (zeroMat h one) h one := by
  ipra_binduct m using [subst_lt, subst_matEq, subst_matMul, subst_rowBlock,
    subst_elimAbove, subst_zeroMat, PTm.subst_mul, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  · refine .impI (.impI ?_)
    let Γ₀ := matEq (matMul (rowBlock N h zero)
        (matMul (elimAbove U N h zero) Y (N * h) (N * h) one) h (N * h) one)
        (zeroMat h one) h one :: lt zero N :: Γ
    have hz : Γ₀ ⊢[PRAAx] matEq (matMul (rowBlock N h zero)
        (matMul (elimAbove U N h zero) Y (N * h) (N * h) one) h (N * h) one)
        (zeroMat h one) h one := Prf.hyp0
    have hE0 : Γ₀ ⊢[PRAAx] matEq (matMul (elimAbove U N h zero) Y (N * h) (N * h) one) Y (N * h) one :=
      matEq_trans (matMul_congr_left (Γ := Γ₀) Y (N * h) (N * h) one (matEq_of_eq (elimAbove_zero U N h)))
        (matMul_id_left (Γ := Γ₀) Y (N * h) one)
    exact matEq_trans (matMul_congr_right (Γ := Γ₀) (rowBlock N h zero) h (N * h) one (matEq_symm hE0)) hz
  · ipra_step [ih] with [hh, hN, hfree] using [subst_lt, subst_matEq, subst_matMul,
      subst_rowBlock, subst_elimAbove, subst_zeroMat, PTm.subst_mul, RationalCyclicAction.subst_freePowers,
      InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_enter [hsmN, hz] with [ih, hh, hN, hfree] using [subst_lt, subst_matEq, subst_matMul,
      subst_rowBlock, subst_elimAbove, subst_zeroMat, PTm.subst_mul, RationalCyclicAction.subst_freePowers,
      InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_scope j sh Δ
    let U' := sh U; let N' := sh N; let h' := sh h; let Y' := sh Y; let m' := N' * h'
    let R0 := rowBlock N' h' zero
    let S := blockPowerAction U' N' h'
    let Ds := diagBasePower U' N' h' (succ j)
    let EjY := matMul (elimAbove U' N' h' j) Y' m' m' one
    let V := matMul R0 EjY h' m' one
    let Us := power U' h' (succ j)
    have h0N : Δ ⊢[PRAAx] lt zero N' := hN
    have hjN : Δ ⊢[PRAAx] lt j N' := le_of_lt hsmN
    have hfac : Δ ⊢[PRAAx] matEq
        (matMul R0 (matSub S Ds m' m') h' m' m')
        (matMul (matSub (identityMat h') Us h' h') R0 h' h' m') h' m' :=
      ipra_chain matEq_trans [
        matMul_sub_right R0 S Ds h' m' m',
        matSub_congr_matEq
          (matEq_trans (rowBlock_blockPowerAction h0N hh (.eqRefl m'))
            (matMul_congr_left R0 h' h' m' (matEq_of_eq (power_zero U' h'))))
          (rowBlock_diagBasePower hh h0N),
        matEq_symm (matMul_sub_left (identityMat h') Us R0 h' h' m')]
    have hIV : Δ ⊢[PRAAx] matEq (matMul (matSub (identityMat h') Us h' h') V h' h' one)
        (zeroMat h' one) h' one :=
      ipra_chain matEq_trans [
        matEq_symm (matMul_assoc (matSub (identityMat h') Us h' h') R0 EjY h' h' m' one),
        matMul_congr_left EjY h' m' one (matEq_symm hfac),
        matMul_assoc R0 (matSub S Ds m' m') EjY h' m' m' one,
        matMul_congr_right R0 h' m' one
          (matEq_symm (matMul_assoc (matSub S Ds m' m') (elimAbove U' N' h' j) Y' m' m' m' one)),
        matMul_congr_right R0 h' m' one
          (matMul_congr_left Y' m' m' one (matEq_symm (matEq_of_eq (elimAbove_succ U' N' h' j)))),
        hz]
    have hUV : Δ ⊢[PRAAx] matEq (matMul (matSub Us (identityMat h') h' h') V h' h' one)
        (zeroMat h' one) h' one :=
      matEq_trans (matMul_sub_left (Γ := Δ) Us (identityMat h') V h' h' one)
        (matEq_of_matNeg_zero_k
          (matEq_trans (matEq_symm (matMul_sub_left (Γ := Δ) (identityMat h') Us V h' h' one)) hIV))
    have hdet := freePowers_at hfree (Common.succ_le_succ (zero_le j)) hsmN
    have hV0 : Δ ⊢[PRAAx] matEq V (zeroMat h' one) h' one :=
      ipra_chain matEq_trans [
        matEq_symm (matMul_id_left V h' one),
        matMul_congr_left V h' h' one (matEq_symm (ratInv_mul_left _ h' hdet)),
        matMul_assoc _ _ V h' h' h' one,
        matMul_congr_right _ h' h' one hUV,
        matMul_zero_right h' h' one _]
    exact (ih.impE hjN).impE hV0

private theorem inst2_blockPower_id (N h u : PTm n) :
    Γ ⊢[PRAAx] matEq
      (inst2 blockPowerSummand u (pairT N (pairT h (identityMat h))))
      (matMul (block N h u) (rowBlock N h u) (N * h) h (N * h)) (N * h) (N * h) := by
  have hev : Γ ⊢[PRAAx] inst2 blockPowerSummand u (pairT N (pairT h (identityMat h))) ≐
      matKron (matMul (stdCol N u) (stdRow N u) N one N)
        (power (identityMat h) h u) N N h h := by
    change Γ ⊢[PRAAx] Syn.subst ![u, pairT N (pairT h (identityMat h))] blockPowerSummand ≐ _
    simp only [blockPowerSummand, subst_matKron, subst_matMul, subst_stdCol, subst_stdRow,
      subst_power, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, InductTactics.subst_one]
    ipra_pair_simp using [subst_matKron, subst_matMul, subst_stdCol, subst_stdRow, subst_power]
  have hmul := matMul_matKron (Γ := Γ) (stdCol N u) (identityMat h) (stdRow N u) (identityMat h)
    N one N h h h
  ipra_rw [one_mul h] at hmul using [subst_matEq, subst_matMul, subst_block, subst_rowBlock,
    subst_matKron, subst_stdCol, subst_stdRow, subst_identityMat]
  exact ipra_chain matEq_trans [
    matEq_of_eq hev,
    matKron_congr_matEq (matEq_refl _ N N)
      (matEq_trans (power_eq_id_k u (matEq_refl (identityMat h) h h))
        (matEq_symm (matMul_id_left (identityMat h) h h))),
    matEq_symm hmul]

private theorem id_block_sum_eq_identity {N h : PTm n} (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq
      (matSum blockPowerSummand N (pairT N (pairT h (identityMat h))) (N * h))
      (identityMat (N * h)) (N * h) (N * h) := by
  apply matEq_of_blockColEq hh (.eqRefl (N * h))
  unfold blockColEq
  refine .allI (.impI ?_)
  have hu : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hb := blockPowerAction_block (U := identityMat (Syn.shift h))
    (N := Syn.shift N) (h := Syn.shift h) (d := Syn.shift N * Syn.shift h) (u := var 0)
    hu (.eqRefl _)
  have hres := ipra_chain matEq_trans [
    hb,
    matMul_congr_right _ _ _ _ (power_eq_id_k (var 0) (matEq_refl _ _ _)),
    matMul_id_right _ _ _,
    matEq_symm (matMul_id_left _ _ _)]
  rw [show Syn.shift (matSum blockPowerSummand N (pairT N (pairT h (identityMat h))) (N * h)) =
        blockPowerAction (identityMat (Syn.shift h)) (Syn.shift N) (Syn.shift h) by
        unfold blockPowerAction
        simp only [Syn.shift, subst_matSum, subst_pairT, subst_identityMat, PTm.subst_mul],
      show Syn.shift (identityMat (N * h)) = identityMat (Syn.shift N * Syn.shift h) by
        simp only [Syn.shift, subst_identityMat, PTm.subst_mul],
      show Syn.shift (N * h) = Syn.shift N * Syn.shift h by simp only [Syn.shift, PTm.subst_mul]]
  exact hres

private def higherBlocksZero (N h Z : PTm n) : Fm PTm n :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift Z)
      (Syn.shift h) (Syn.shift N * Syn.shift h) one)
      (zeroMat (Syn.shift h) one) (Syn.shift h) one)

ipra_subst higherBlocksZero [subst_matEq, subst_matMul, subst_rowBlock, subst_zeroMat,
  InductTactics.subst_one, PTm.subst_mul, Syn.subst_shift, Syn.shift_subst]

private def allBlocksZero (N h X : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift X)
      (Syn.shift h) (Syn.shift N * Syn.shift h) one)
      (zeroMat (Syn.shift h) one) (Syn.shift h) one)

ipra_subst allBlocksZero [subst_matEq, subst_matMul, subst_rowBlock, subst_zeroMat,
  InductTactics.subst_one, PTm.subst_mul, Syn.subst_shift, Syn.shift_subst]

private theorem higherBlocksZero_mk {N h Z : PTm n}
    (hz : Γ ⊢[PRAAx] Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift Z)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one)) :
    Γ ⊢[PRAAx] higherBlocksZero N h Z := hz

private theorem allBlocksZero_mk {N h X : PTm n}
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift X)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one)) :
    Γ ⊢[PRAAx] allBlocksZero N h X := hz

private theorem higherBlocksZero_at {N h Z j : PTm n}
    (hz : Γ ⊢[PRAAx] higherBlocksZero N h Z)
    (hj1 : Γ ⊢[PRAAx] le one j) (hjN : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h j) Z h (N * h) one) (zeroMat h one) h one := by
  have hall := hz.allE j
  simp only [Fm.subst_imp, subst_le, subst_lt, subst_matEq, subst_matMul,
    subst_rowBlock, subst_zeroMat, PTm.subst_mul, Syn.subst_inst_shift, Syn.subst_var,
    InductTactics.subst_one, Syn.inst_zero] at hall
  exact (hall.impE hj1).impE hjN

private theorem allBlocksZero_at {N h X j : PTm n}
    (hz : Γ ⊢[PRAAx] allBlocksZero N h X) (hjN : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h j) X h (N * h) one) (zeroMat h one) h one := by
  have hall := hz.allE j
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul,
    subst_rowBlock, subst_zeroMat, PTm.subst_mul, Syn.subst_inst_shift, Syn.subst_var,
    InductTactics.subst_one, Syn.inst_zero] at hall
  exact hall.impE hjN

attribute [irreducible] higherBlocksZero allBlocksZero

/-- Column decomposition when every higher row block `1 ≤ j < N` vanishes on `Z`. -/
theorem col_decomp_of_higher_zero {N h Z : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (hzero : Γ ⊢[PRAAx] Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift Z)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one)) :
    let m := N * h
    Γ ⊢[PRAAx] matEq Z
      (matMul (block N h zero) (matMul (rowBlock N h zero) Z h m one) m h one) m one := by
  intro m
  have hzero' := higherBlocksZero_mk hzero
  have hpref (k : PTm n) :
      let pid := pairT N (pairT h (identityMat h))
      Γ ⊢[PRAAx] le k N ⟶
        ((k ≐ zero ⟶ matEq (matMul (matSum blockPowerSummand k pid m) Z m m one)
            (zeroMat m one) m one) ⋏
         (le one k ⟶ matEq (matMul (matSum blockPowerSummand k pid m) Z m m one)
            (matMul (block N h zero) (matMul (rowBlock N h zero) Z h m one) m h one) m one)) := by
    dsimp only [m]
    ipra_binduct k using [subst_le, subst_matEq, subst_matMul, subst_matSum, subst_zeroMat,
      subst_block, subst_rowBlock, subst_pairT, subst_identityMat, PTm.subst_mul,
      InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    · refine .impI ?_
      refine .andI (.impI ?_) (.impI (lt_zero_absurd _ Prf.hyp0))
      exact matEq_trans
        (matMul_congr_left Z m m one (matSum_zero blockPowerSummand _ m))
        (matMul_zero_left m m one Z)
    · ipra_step [ih] with [hzero'] using [subst_le, subst_matEq, subst_matMul, subst_matSum,
        subst_zeroMat, subst_block, subst_rowBlock, subst_pairT, subst_identityMat, PTm.subst_mul,
        subst_higherBlocksZero, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
      ipra_enter [hsk] with [ih, hzero'] using [subst_le, subst_matEq, subst_matMul, subst_matSum,
        subst_zeroMat, subst_block, subst_rowBlock, subst_pairT, subst_identityMat, PTm.subst_mul,
        subst_higherBlocksZero, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
      ipra_scope j sh Δ
      let N' := sh N; let h' := sh h; let Z' := sh Z; let m' := N' * h'
      let pid' := pairT N' (pairT h' (identityMat h'))
      have hk : Δ ⊢[PRAAx] lt j N' := hsk
      have hih := ih.impE (le_of_lt hk)
      have hstep := matSum_mul_succ_k (Γ := Δ) blockPowerSummand j pid' m' Z' one
      have hterm := matEq_trans
        (matMul_congr_left (Γ := Δ) Z' m' m' one (inst2_blockPower_id (Γ := Δ) N' h' j))
        (matMul_assoc (Γ := Δ) (block N' h' j) (rowBlock N' h' j) Z' m' h' m' one)
      refine .andI (.impI (.botE _ (succ_ne_zero Prf.hyp0))) (.impI ?_)
      have hih' := hih.wk (ψ := le one (succ j))
      have hk' := hk.wk (ψ := le one (succ j))
      have hzero'' := hzero'.wk (ψ := le one (succ j))
      have hstep' := hstep.wk (ψ := le one (succ j))
      have hterm' := hterm.wk (ψ := le one (succ j))
      ipra_rcases zero_or_succ j as hj0 | hjpos with [hih', hk', hzero'', hstep', hterm']
      · have hB0 := matEq_of_eq (M := m') (N := h') (block_congr_idx_k N' h' hj0)
        have hR0 := matEq_of_eq (M := h') (N := m') (rowBlock_congr_idx_k N' h' hj0)
        have hterm0 := ipra_chain matEq_trans [
          hterm',
          matMul_congr_left _ m' h' one hB0,
          matMul_congr_right (block N' h' zero) m' h' one
            (matMul_congr_left Z' h' m' one hR0)]
        exact ipra_chain matEq_trans [
          hstep',
          matAdd_congr_matEq (hih'.andE₁.impE hj0) hterm0,
          matAdd_zero_left _ m' one]
      · have hj1 : _ ⊢[PRAAx] le one j :=
          le_congr (.eqRefl one) hjpos.eqSymm (Common.succ_le_succ (zero_le (pred j)))
        have hkill := higherBlocksZero_at hzero'' hj1 hk'
        exact ipra_chain matEq_trans [
          hstep',
          matAdd_congr_matEq (hih'.andE₂.impE hj1)
            (matEq_trans hterm'
              (matEq_trans (matMul_congr_right (block N' h' j) m' h' one hkill)
                (matMul_zero_right m' h' one (block N' h' j)))),
          matAdd_zero_right _ m' one]
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_id_left Z m one),
    matMul_congr_left Z m m one (matEq_symm (id_block_sum_eq_identity hh)),
    ((hpref N).impE (le_refl N)).andE₂.impE hN]

/-- A column vector `X` whose row blocks all vanish is zero. -/
theorem col_zero_of_all_rowBlocks_zero {N h X : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (hzero : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift X)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one)) :
    Γ ⊢[PRAAx] matEq X (zeroMat (N * h) one) (N * h) one := by
  have hz' := allBlocksZero_mk hzero
  have hhi : Γ ⊢[PRAAx] Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift X)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one) := by
    refine .allI (.impI (.impI ?_))
    have hzs : List.map Fm.shift Γ ⊢[PRAAx] allBlocksZero (Syn.shift N) (Syn.shift h) (Syn.shift X) := by
      have t := hz'.shift; unfold Fm.shift at t; rw [subst_allBlocksZero] at t; exact t
    have hi : (lt (var 0) (Syn.shift N) :: le one (var 0) :: List.map Fm.shift Γ) ⊢[PRAAx]
        lt (var 0) (Syn.shift N) := Prf.hyp0
    exact allBlocksZero_at hzs.wk.wk hi
  have h0 : Γ ⊢[PRAAx] matEq (matMul (rowBlock N h zero) X h (N * h) one) (zeroMat h one) h one :=
    allBlocksZero_at hz' hN
  exact ipra_chain matEq_trans [
    col_decomp_of_higher_zero hN hh hhi,
    matMul_congr_right (block N h zero) (N * h) h one h0,
    matMul_zero_right (N * h) h one (block N h zero)]

/-- Core Kummer step: any vector `Y` in `ker(radicalAmbientEmbed W J₀ N h r (N * h))`
has vanishing zeroth block `rowBlock N h zero · Y ≈ 0`. -/
theorem kummer_kernel_firstBlock_zero {Sig D W J₀ U L₀ N h r Y : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r)
    (hJY : Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r (N * h)) Y r (N * h) one)
      (zeroMat r one) r one) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h zero) Y h (N * h) one) (zeroMat h one) h one := by
  let m := N * h
  let pn := pred N
  let J := radicalAmbientEmbed W J₀ N h r m
  let Em := elimAbove U N h pn
  let Z := matMul Em Y m m one
  have hNpos : Γ ⊢[PRAAx] N ≐ succ pn := Common.pos_of_one_le hN
  have hpn_lt : Γ ⊢[PRAAx] lt pn N := le_congr (.eqRefl (succ pn)) hNpos.eqSymm (le_refl (succ pn))
  have hJZ : Γ ⊢[PRAAx] matEq (matMul J Z r m one) (zeroMat r one) r one :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_assoc J Em Y r m m one),
      matMul_congr_left Y r m one
        (matEq_symm (radicalAmbientEmbed_intertwines_elimAbove pn hh hSig₀ hDJ₀ hDW hSigW)),
      matMul_assoc (ambientElim Sig D r pn) J Y r r m one,
      matMul_congr_right (ambientElim Sig D r pn) r r one hJY,
      matMul_zero_right r r one (ambientElim Sig D r pn)]
  have hhi : Γ ⊢[PRAAx] Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift Z)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one) := by
    refine .allI (.impI (.impI ?_))
    have hh' := hh.shift; unfold Fm.shift at hh'; rw [subst_le, InductTactics.subst_one] at hh'
    have hpn_lt' := hpn_lt.shift; unfold Fm.shift at hpn_lt'; rw [subst_lt] at hpn_lt'
    have hNpos' := hNpos.shift; unfold Fm.shift at hNpos'; rw [Fm.subst_eq, PTm.subst_succ] at hNpos'
    let Γ₁ := lt (var 0) (Syn.shift N) :: le one (var 0) :: List.map Fm.shift Γ
    have hu1 : Γ₁ ⊢[PRAAx] le one (var 0) := Prf.hyp0.wk
    have huN : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    have hupn : Γ₁ ⊢[PRAAx] le (var 0) (Syn.shift pn) :=
      Common.le_of_lt_succ (le_congr (.eqRefl (succ (var 0))) hNpos'.wk.wk huN)
    have hkill := (rowBlock_elimAbove_kill (U := Syn.shift U) (N := Syn.shift N)
      (h := Syn.shift h) (u := var 0) (Syn.shift pn) hh'.wk.wk hu1).impE hpn_lt'.wk.wk |>.impE hupn
    have hZ_eq : Syn.shift Z = matMul (elimAbove (Syn.shift U) (Syn.shift N) (Syn.shift h) (Syn.shift pn))
        (Syn.shift Y) (Syn.shift N * Syn.shift h) (Syn.shift N * Syn.shift h) one := by
      simp only [Z, Em, m, Syn.shift, subst_matMul, subst_elimAbove, PTm.subst_mul, InductTactics.subst_one]
    rw [hZ_eq]
    exact ipra_chain matEq_trans [
      matEq_symm (matMul_assoc (rowBlock (Syn.shift N) (Syn.shift h) (var 0))
        (elimAbove (Syn.shift U) (Syn.shift N) (Syn.shift h) (Syn.shift pn)) (Syn.shift Y)
        (Syn.shift h) (Syn.shift N * Syn.shift h) (Syn.shift N * Syn.shift h) one),
      matMul_congr_left (Syn.shift Y) (Syn.shift h) (Syn.shift N * Syn.shift h) one hkill,
      matMul_zero_left (Syn.shift h) (Syn.shift N * Syn.shift h) one (Syn.shift Y)]
  have hZdec := col_decomp_of_higher_zero hN hh hhi
  have hJ0_Z : Γ ⊢[PRAAx] matEq (matMul J (block N h zero) r m h) J₀ r h :=
    ipra_chain matEq_trans [
      radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hN (.eqRefl m),
      matMul_congr_left J₀ r r h (matEq_of_eq (power_zero W r)),
      matMul_id_left J₀ r h]
  have hR0Z : Γ ⊢[PRAAx] matEq (matMul (rowBlock N h zero) Z h m one) (zeroMat h one) h one := by
    have hJ0_mul : Γ ⊢[PRAAx] matEq
        (matMul J₀ (matMul (rowBlock N h zero) Z h m one) r h one) (zeroMat r one) r one :=
      ipra_chain matEq_trans [
        matMul_congr_left (matMul (rowBlock N h zero) Z h m one) r h one (matEq_symm hJ0_Z),
        matMul_assoc J (block N h zero) (matMul (rowBlock N h zero) Z h m one) r m h one,
        matMul_congr_right J r m one (matEq_symm hZdec),
        hJZ]
    exact ipra_chain matEq_trans [
      matEq_symm (matMul_id_left _ h one),
      matMul_congr_left _ h h one (matEq_symm left₀),
      matMul_assoc L₀ J₀ _ h r h one,
      matMul_congr_right L₀ h r one hJ0_mul,
      matMul_zero_right h r one L₀]
  exact ((rowBlock_zero_elimAbove_cancel pn hh hN hfree).impE hpn_lt).impE hR0Z

end UpperBlockEliminator

-- ============================================================================
-- Section 3: Downward block shift and full kernel vanishing
-- ============================================================================

section DownwardBlockPeeling

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def shiftDownSummand : PTm 2 :=
  let v := var 0
  let N := fstT (var 1)
  let h := sndT (var 1)
  let m := N * h
  matMul (block N h v) (rowBlock N h (succ v)) m h m

private theorem inst2_shiftDownSummand (N h v : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftDownSummand v (pairT N h) ≐
      matMul (block N h v) (rowBlock N h (succ v)) (N * h) h (N * h) := by
  change Γ ⊢[PRAAx] Syn.subst ![v, pairT N h] shiftDownSummand ≐ _
  simp only [shiftDownSummand, subst_matMul, subst_block, subst_rowBlock, subst_fstT,
    subst_sndT, PTm.subst_succ, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [subst_matMul, subst_block, subst_rowBlock]

attribute [irreducible] shiftDownSummand

/-- Downward block-shift matrix `∑_{v < pred N} block N h v · rowBlock N h (succ v)`. -/
def shiftDownMat (N h : PTm n) : PTm n :=
  matSum shiftDownSummand (pred N) (pairT N h) (N * h)

ipra_subst shiftDownMat [subst_matSum, subst_pairT]

private theorem shiftDownMat_partial {N h u : PTm n} (k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) :
    let m := N * h
    Γ ⊢[PRAAx] le k (pred N) ⟶
      ((u ≐ zero ⟶ matEq (matMul (matSum shiftDownSummand k (pairT N h) m) (block N h u) m m h)
          (zeroMat m h) m h) ⋏
       (le (succ k) u ⟶ matEq (matMul (matSum shiftDownSummand k (pairT N h) m) (block N h u) m m h)
          (zeroMat m h) m h) ⋏
       (le one u ⟶ lt u (succ k) ⟶
          matEq (matMul (matSum shiftDownSummand k (pairT N h) m) (block N h u) m m h)
            (block N h (pred u)) m h)) := by
  dsimp only
  ipra_binduct k using [subst_le, subst_lt, subst_matEq, subst_matMul, subst_matSum,
    subst_block, subst_zeroMat, subst_pairT, PTm.subst_mul, PTm.subst_pred, PTm.subst_succ,
    InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  · refine .impI ?_
    have hz : Γ ⊢[PRAAx] matEq (matMul (matSum shiftDownSummand zero (pairT N h) (N * h))
        (block N h u) (N * h) (N * h) h) (zeroMat (N * h) h) (N * h) h :=
      matEq_trans (matMul_congr_left _ _ _ _ (matSum_zero shiftDownSummand _ _))
        (matMul_zero_left _ _ _ _)
    exact .andI (.impI hz.wk.wk) (.andI (.impI hz.wk.wk) (.impI (.impI (by
      let Γ₂ := lt u (succ zero) :: le one u :: le zero (pred N) :: Γ
      have hu1 : Γ₂ ⊢[PRAAx] le one u := Prf.hyp0.wk
      have hult : Γ₂ ⊢[PRAAx] lt u one := Prf.hyp0
      exact lt_irrefl one _ (lt_of_le_of_lt hu1 hult)))))
  · ipra_step [ih] with [hu] using [subst_le, subst_lt, subst_matEq, subst_matMul, subst_matSum,
      subst_block, subst_zeroMat, subst_pairT, PTm.subst_mul, PTm.subst_pred, PTm.subst_succ,
      InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_enter [hsk] with [ih, hu] using [subst_le, subst_lt, subst_matEq, subst_matMul, subst_matSum,
      subst_block, subst_zeroMat, subst_pairT, PTm.subst_mul, PTm.subst_pred, PTm.subst_succ,
      InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_scope j sh Δ
    let N' := sh N; let h' := sh h; let u' := sh u; let m' := N' * h'
    let Bu := block N' h' u'
    let Bjs := block N' h' j
    let Rjs := rowBlock N' h' (succ j)
    have hlt_j : Δ ⊢[PRAAx] lt j (pred N') := hsk
    have hsjN : Δ ⊢[PRAAx] lt (succ j) N' :=
      le_trans (Common.succ_le_succ hlt_j) (by
        have hp : Δ ⊢[PRAAx] le (succ (pred N')) N' := by
          refine .orE (zero_or_succ N') ?_ ?_
          · exact .botE _ (lt_zero_absurd _ (le_congr (.eqRefl (succ j)) ((congrPred Prf.hyp0).eqTrans pred_zero) hlt_j.wk))
          · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl _)
        exact hp)
    have hih := ih.impE (le_of_lt hlt_j)
    have hstep := matSum_mul_succ_k (Γ := Δ) shiftDownSummand j (pairT N' h') m' Bu h'
    have hterm_eq : Δ ⊢[PRAAx] matEq (matMul (inst2 shiftDownSummand j (pairT N' h')) Bu m' m' h')
        (matMul Bjs (matMul Rjs Bu h' m' h') m' h' h') m' h' :=
      matEq_trans (matMul_congr_left Bu m' m' h' (matEq_of_eq (inst2_shiftDownSummand N' h' j)))
        (matMul_assoc Bjs Rjs Bu m' h' m' h')
    refine .andI ?_ (.andI ?_ ?_)
    · refine .impI ?_
      have hu0 : ((u' ≐ zero) :: Δ) ⊢[PRAAx] u' ≐ zero := Prf.hyp0
      have hne : _ ⊢[PRAAx] neg (succ j ≐ u') :=
        .impI (succ_ne_zero (Prf.hyp0.eqTrans hu0.wk))
      exact ipra_chain matEq_trans [
        hstep.wk,
        matAdd_congr_matEq (hih.wk.andE₁.impE hu0)
          (ipra_chain matEq_trans [
            hterm_eq.wk,
            matMul_congr_right Bjs m' h' h' (rowBlock_block_ne hsjN.wk hu.wk hne (.eqRefl m')),
            matMul_zero_right m' h' h' Bjs]),
        matAdd_zero_right _ m' h']
    · refine .impI ?_
      have hge : (le (succ (succ j)) u' :: Δ) ⊢[PRAAx] le (succ (succ j)) u' := Prf.hyp0
      have hne : _ ⊢[PRAAx] neg (succ j ≐ u') :=
        Common.ne_of_lt (lt_of_lt_of_le (le_refl (succ (succ j))) hge)
      exact ipra_chain matEq_trans [
        hstep.wk,
        matAdd_congr_matEq (hih.wk.andE₂.andE₁.impE (le_of_lt hge))
          (ipra_chain matEq_trans [
            hterm_eq.wk,
            matMul_congr_right Bjs m' h' h' (rowBlock_block_ne hsjN.wk hu.wk hne (.eqRefl m')),
            matMul_zero_right m' h' h' Bjs]),
        matAdd_zero_right _ m' h']
    · refine .impI (.impI ?_)
      have hu1 : (lt u' (succ (succ j)) :: le one u' :: Δ) ⊢[PRAAx] le one u' := Prf.hyp1
      have hult : (lt u' (succ (succ j)) :: le one u' :: Δ) ⊢[PRAAx] lt u' (succ (succ j)) := Prf.hyp0
      have hstep1 := hstep.wk (ψ := le one u').wk (ψ := lt u' (succ (succ j)))
      have hterm1 := hterm_eq.wk (ψ := le one u').wk (ψ := lt u' (succ (succ j)))
      have hih1 := hih.wk (ψ := le one u').wk (ψ := lt u' (succ (succ j)))
      have hsjN1 := hsjN.wk (ψ := le one u').wk (ψ := lt u' (succ (succ j)))
      have hu1N := hu.wk (ψ := le one u').wk (ψ := lt u' (succ (succ j)))
      ipra_cases lt_succ_cases hult as [hlt, heq] with [hih1, hsjN1, hu1N, hstep1, hterm1, hu1]
      · have hne : _ ⊢[PRAAx] neg (succ j ≐ u') := Order.ne_symm (Common.ne_of_lt hlt)
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq ((hih1.andE₂.andE₂.impE hu1).impE hlt)
            (ipra_chain matEq_trans [
              hterm1,
              matMul_congr_right Bjs m' h' h' (rowBlock_block_ne hsjN1 hu1N hne (.eqRefl m')),
              matMul_zero_right m' h' h' Bjs]),
          matAdd_zero_right _ m' h']
      · have hBs : _ ⊢[PRAAx] matEq Bu (block N' h' (succ j)) m' h' :=
          matEq_of_eq (block_congr_idx_k N' h' heq)
        have hpred : _ ⊢[PRAAx] j ≐ pred u' :=
          (pred_succ j).eqSymm.eqTrans (congrPred heq.eqSymm)
        have hterm_eq' := ipra_chain matEq_trans [
          hterm1,
          matMul_congr_right Bjs m' h' h'
            (matEq_trans (matMul_congr_right Rjs h' m' h' hBs)
              (rowBlock_block_eq hsjN1 (.eqRefl m'))),
          matMul_id_right Bjs m' h',
          matEq_of_eq (block_congr_idx_k N' h' hpred)]
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq ((hih1.andE₂.andE₁).impE (le_congr (.eqRefl (succ j)) heq.eqSymm (le_refl (succ j)))) hterm_eq',
          matAdd_zero_left _ m' h']

/-- `shiftDownMat N h` annihilates `block N h zero`. -/
theorem shiftDownMat_block_zero {N h : PTm n} (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (matMul (shiftDownMat N h) (block N h zero) (N * h) (N * h) h)
      (zeroMat (N * h) h) (N * h) h :=
  ((shiftDownMat_partial (N := N) (h := h) (u := zero) (pred N) hN).impE
    (le_refl (pred N))).andE₁.impE (.eqRefl zero)

/-- `shiftDownMat N h` maps `block N h (succ v)` to `block N h v` for `succ v < N`. -/
theorem shiftDownMat_block_succ {N h v : PTm n}
    (hv : Γ ⊢[PRAAx] lt (succ v) N) :
    Γ ⊢[PRAAx] matEq (matMul (shiftDownMat N h) (block N h (succ v)) (N * h) (N * h) h)
      (block N h v) (N * h) h := by
  have hNpos : Γ ⊢[PRAAx] N ≐ succ (pred N) :=
    Common.pos_of_one_le (le_trans (Common.succ_le_succ (zero_le (succ v))) hv)
  have h1 := (((shiftDownMat_partial (N := N) (h := h) (u := succ v) (pred N) hv).impE
    (le_refl (pred N))).andE₂.andE₂.impE (Common.succ_le_succ (zero_le v))).impE
    (le_congr (.eqRefl _) hNpos hv)
  exact matEq_trans h1 (matEq_of_eq (block_congr_idx_k N h (pred_succ v)))

attribute [irreducible] shiftDownMat

private theorem rowBlock_shiftDownMat_at {N h u w : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] lt (succ u) N)
    (huN : Γ ⊢[PRAAx] lt u N) (hw : Γ ⊢[PRAAx] lt w N) :
    let m := N * h
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (rowBlock N h u) (shiftDownMat N h) h m m) (block N h w) h m h)
      (matMul (rowBlock N h (succ u)) (block N h w) h m h) h h := by
  intro m
  let Ru := rowBlock N h u
  let Rsu := rowBlock N h (succ u)
  let Bw := block N h w
  have hL := matMul_assoc (Γ := Γ) Ru (shiftDownMat N h) Bw h m m h
  ipra_rcases zero_or_succ w as hw0 | hwpos with [hN, hu, huN, hw, hL]
  · have hB0 : _ ⊢[PRAAx] matEq Bw (block N h zero) m h :=
      matEq_of_eq (block_congr_idx_k N h hw0)
    have hne : _ ⊢[PRAAx] neg (succ u ≐ w) :=
      .impI (succ_ne_zero (Prf.hyp0.eqTrans hw0.wk))
    exact ipra_chain matEq_trans [
      hL,
      matMul_congr_right Ru h m h
        (matEq_trans (matMul_congr_right (shiftDownMat N h) m m h hB0)
          (shiftDownMat_block_zero (h := h) hN)),
      matMul_zero_right h m h Ru,
      matEq_symm (rowBlock_block_ne hu hw hne (.eqRefl m))]
  · let v := pred w
    have hsv_eq : _ ⊢[PRAAx] succ v ≐ w := hwpos.eqSymm
    have hBv : _ ⊢[PRAAx] matEq Bw (block N h (succ v)) m h :=
      matEq_of_eq (block_congr_idx_k N h hwpos)
    have hsvN : _ ⊢[PRAAx] lt (succ v) N := le_congr (congrSucc hsv_eq.eqSymm) (.eqRefl N) hw
    have hvN : _ ⊢[PRAAx] lt v N := le_of_lt hsvN
    have hshift : _ ⊢[PRAAx] matEq (matMul Ru (matMul (shiftDownMat N h) Bw m m h) h m h)
        (matMul Ru (block N h v) h m h) h h :=
      matMul_congr_right Ru h m h
        (matEq_trans (matMul_congr_right (shiftDownMat N h) m m h hBv)
          (shiftDownMat_block_succ (h := h) hsvN))
    ipra_cases eq_or_ne u v as [heq, hne] with [hL, hshift, hu, huN, hw, hsv_eq, hvN]
    · have hB_u : _ ⊢[PRAAx] matEq (block N h v) (block N h u) m h :=
        matEq_of_eq (block_congr_idx_k N h heq.eqSymm)
      have hB_su : _ ⊢[PRAAx] matEq Bw (block N h (succ u)) m h :=
        matEq_of_eq (block_congr_idx_k N h (hsv_eq.eqSymm.eqTrans (congrSucc heq.eqSymm)))
      exact ipra_chain matEq_trans [
        hL,
        hshift,
        matMul_congr_right Ru h m h hB_u,
        rowBlock_block_eq huN (.eqRefl m),
        matEq_symm (rowBlock_block_eq hu (.eqRefl m)),
        matMul_congr_right Rsu h m h (matEq_symm hB_su)]
    · have hne_s : _ ⊢[PRAAx] neg (succ u ≐ w) :=
        .impI (hne.wk.impE (by
          have h1 : _ ⊢[PRAAx] succ u ≐ succ v := Prf.hyp0.eqTrans hsv_eq.wk.eqSymm
          exact (pred_succ u).eqSymm.eqTrans ((congrPred h1).eqTrans (pred_succ v))))
      exact ipra_chain matEq_trans [
        hL,
        hshift,
        rowBlock_block_ne huN hvN hne (.eqRefl m),
        matEq_symm (rowBlock_block_ne hu hw hne_s (.eqRefl m))]

/-- Reading row block `u` of `shiftDownMat N h` yields `rowBlock N h (succ u)` when `succ u < N`. -/
theorem rowBlock_shiftDownMat {N h u : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (hu : Γ ⊢[PRAAx] lt (succ u) N) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h u) (shiftDownMat N h) h (N * h) (N * h))
      (rowBlock N h (succ u)) h (N * h) := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (Common.succ_le_succ (zero_le u)) (le_of_lt hu)
  have huN : Γ ⊢[PRAAx] lt u N := le_of_lt hu
  apply matEq_of_blockColEq hh (.eqRefl (N * h))
  unfold blockColEq
  refine .allI (.impI ?_)
  have hN' : List.map Fm.shift Γ ⊢[PRAAx] le one (Syn.shift N) := by
    have t := hN.shift; unfold Fm.shift at t; rw [subst_le, InductTactics.subst_one] at t; exact t
  have hu' : List.map Fm.shift Γ ⊢[PRAAx] lt (succ (Syn.shift u)) (Syn.shift N) := by
    have t := hu.shift; unfold Fm.shift at t; rw [subst_lt, PTm.subst_succ] at t; exact t
  have huN' : List.map Fm.shift Γ ⊢[PRAAx] lt (Syn.shift u) (Syn.shift N) := by
    have t := huN.shift; unfold Fm.shift at t; rw [subst_lt] at t; exact t
  have hw : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hres := rowBlock_shiftDownMat_at (h := Syn.shift h) hN'.wk hu'.wk huN'.wk hw
  rw [show Syn.shift (matMul (rowBlock N h u) (shiftDownMat N h) h (N * h) (N * h)) =
        matMul (rowBlock (Syn.shift N) (Syn.shift h) (Syn.shift u))
          (shiftDownMat (Syn.shift N) (Syn.shift h))
          (Syn.shift h) (Syn.shift N * Syn.shift h) (Syn.shift N * Syn.shift h) by
        simp only [Syn.shift, subst_matMul, subst_rowBlock, subst_shiftDownMat, PTm.subst_mul],
      show Syn.shift (rowBlock N h (succ u)) =
        rowBlock (Syn.shift N) (Syn.shift h) (succ (Syn.shift u)) by
        simp only [Syn.shift, subst_rowBlock, PTm.subst_succ],
      show Syn.shift (N * h) = Syn.shift N * Syn.shift h by simp only [Syn.shift, PTm.subst_mul]]
  exact hres

/-- Reading row block `0` of `(shiftDownMat N h)^u` yields `rowBlock N h u` for `u < N`. -/
theorem rowBlock_zero_power_shiftDown {N h : PTm n} (u : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] lt u N ⟶
      matEq (matMul (rowBlock N h zero) (power (shiftDownMat N h) (N * h) u) h (N * h) (N * h))
        (rowBlock N h u) h (N * h) := by
  ipra_binduct u using [subst_lt, subst_matEq, subst_matMul, subst_rowBlock,
    subst_power, subst_shiftDownMat, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
  · refine .impI ?_
    exact matEq_trans
      (matMul_congr_right _ _ _ _ (matEq_of_eq (power_zero (shiftDownMat N h) (N * h))))
      (matMul_id_right (rowBlock N h zero) h (N * h))
  · ipra_step [ih] with [hh] using [subst_lt, subst_matEq, subst_matMul, subst_rowBlock,
      subst_power, subst_shiftDownMat, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
    ipra_enter [hsuN] with [ih, hh] using [subst_lt, subst_matEq, subst_matMul, subst_rowBlock,
      subst_power, subst_shiftDownMat, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
    ipra_scope j sh Δ
    let N' := sh N; let h' := sh h; let m' := N' * h'
    let M := shiftDownMat N' h'
    have hjN : Δ ⊢[PRAAx] lt j N' := le_of_lt hsuN
    have hcomm : Δ ⊢[PRAAx] matEq (matMul M (power M m' j) m' m' m')
        (matMul (power M m' j) M m' m' m') m' m' :=
      commute_power j (matEq_refl (matMul M M m' m' m') m' m')
    exact ipra_chain matEq_trans [
      matMul_congr_right (rowBlock N' h' zero) h' m' m' (matEq_of_eq (power_succ M m' j)),
      matMul_congr_right (rowBlock N' h' zero) h' m' m' hcomm,
      matEq_symm (matMul_assoc (rowBlock N' h' zero) (power M m' j) M h' m' m' m'),
      matMul_congr_left M h' m' m' (ih.impE hjN),
      rowBlock_shiftDownMat hh hsuN]

private theorem radicalAmbientEmbed_shiftDown_decomp_at {W J₀ N h r u : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hu : Γ ⊢[PRAAx] lt u N) :
    let m := N * h
    let J := radicalAmbientEmbed W J₀ N h r m
    let Bu := block N h u
    Γ ⊢[PRAAx] matEq (matMul J Bu r m h)
      (matMul (matAdd (matMul J₀ (rowBlock N h zero) r h m)
        (matMul W (matMul J (shiftDownMat N h) r m m) r r m) r m) Bu r m h) r h := by
  intro m J Bu
  let R0 := rowBlock N h zero
  let M := shiftDownMat N h
  have hR := matMul_add_left (Γ := Γ) (matMul J₀ R0 r h m)
    (matMul W (matMul J M r m m) r r m) Bu r m h
  ipra_rcases zero_or_succ u as hu0 | hupos with [hN, hu, hR]
  · have hB0 : _ ⊢[PRAAx] matEq Bu (block N h zero) m h :=
      matEq_of_eq (block_congr_idx_k N h hu0)
    have hL : _ ⊢[PRAAx] matEq (matMul J Bu r m h) J₀ r h :=
      ipra_chain matEq_trans [
        radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hu (.eqRefl m),
        matMul_congr_left J₀ r r h
          (matEq_trans (matEq_of_eq (power_congr_exp_k W r hu0))
            (matEq_of_eq (power_zero W r))),
        matMul_id_left J₀ r h]
    have hR1 : _ ⊢[PRAAx] matEq (matMul (matMul J₀ R0 r h m) Bu r m h) J₀ r h :=
      ipra_chain matEq_trans [
        matMul_assoc J₀ R0 Bu r h m h,
        matMul_congr_right J₀ r h h
          (matEq_trans (matMul_congr_right R0 h m h hB0)
            (rowBlock_block_eq hN (.eqRefl m))),
        matMul_id_right J₀ r h]
    have hR2 : _ ⊢[PRAAx] matEq
        (matMul (matMul W (matMul J M r m m) r r m) Bu r m h)
        (zeroMat r h) r h :=
      ipra_chain matEq_trans [
        matMul_assoc W (matMul J M r m m) Bu r r m h,
        matMul_congr_right W r r h
          (ipra_chain matEq_trans [
            matMul_assoc J M Bu r m m h,
            matMul_congr_right J r m h
              (matEq_trans (matMul_congr_right M m m h hB0)
                (shiftDownMat_block_zero (h := h) hN)),
            matMul_zero_right r m h J]),
        matMul_zero_right r r h W]
    exact ipra_chain matEq_trans [
      hL,
      matEq_symm (matAdd_zero_right J₀ r h),
      matAdd_congr_matEq (matEq_symm hR1) (matEq_symm hR2),
      matEq_symm hR]
  · let v := pred u
    have hsv_eq : _ ⊢[PRAAx] succ v ≐ u := hupos.eqSymm
    have hBv : _ ⊢[PRAAx] matEq Bu (block N h (succ v)) m h :=
      matEq_of_eq (block_congr_idx_k N h hupos)
    have hsvN : _ ⊢[PRAAx] lt (succ v) N := le_congr (congrSucc hsv_eq.eqSymm) (.eqRefl N) hu
    have hvN : _ ⊢[PRAAx] lt v N := le_of_lt hsvN
    have hne : _ ⊢[PRAAx] neg (zero ≐ u) :=
      .impI (succ_ne_zero (hupos.wk.eqSymm.eqTrans Prf.hyp0.eqSymm))
    have hR1 : _ ⊢[PRAAx] matEq (matMul (matMul J₀ R0 r h m) Bu r m h)
        (zeroMat r h) r h :=
      ipra_chain matEq_trans [
        matMul_assoc J₀ R0 Bu r h m h,
        matMul_congr_right J₀ r h h (rowBlock_block_ne hN hu hne (.eqRefl m)),
        matMul_zero_right r h h J₀]
    have hR2 : _ ⊢[PRAAx] matEq
        (matMul (matMul W (matMul J M r m m) r r m) Bu r m h)
        (matMul (power W r u) J₀ r r h) r h :=
      ipra_chain matEq_trans [
        matMul_assoc W (matMul J M r m m) Bu r r m h,
        matMul_congr_right W r r h
          (ipra_chain matEq_trans [
            matMul_assoc J M Bu r m m h,
            matMul_congr_right J r m h
              (matEq_trans (matMul_congr_right M m m h hBv)
                (shiftDownMat_block_succ (h := h) hsvN)),
            radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hvN (.eqRefl m)]),
        matEq_symm (matMul_assoc W (power W r v) J₀ r r r h),
        matMul_congr_left J₀ r r h
          (matEq_trans (matEq_symm (matEq_of_eq (power_succ W r v)))
            (matEq_of_eq (power_congr_exp_k W r hsv_eq)))]
    exact ipra_chain matEq_trans [
      radicalAmbientEmbed_block (W := W) (J₀ := J₀) (r := r) hu (.eqRefl m),
      matEq_symm (matAdd_zero_left _ r h),
      matAdd_congr_matEq (matEq_symm hR1) (matEq_symm hR2),
      matEq_symm hR]

/-- Fundamental radical peeling decomposition:
`J ≈ J₀ · rowBlock₀ + W · (J · shiftDownMat)`. -/
theorem radicalAmbientEmbed_shiftDown_decomp {W J₀ N h r : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h) :
    let m := N * h
    let J := radicalAmbientEmbed W J₀ N h r m
    Γ ⊢[PRAAx] matEq J
      (matAdd (matMul J₀ (rowBlock N h zero) r h m)
        (matMul W (matMul J (shiftDownMat N h) r m m) r r m) r m) r m := by
  intro m J
  apply matEq_of_blockColEq hh (.eqRefl m)
  unfold blockColEq
  refine .allI (.impI ?_)
  have hN' : List.map Fm.shift Γ ⊢[PRAAx] le one (Syn.shift N) := by
    have t := hN.shift; unfold Fm.shift at t; rw [subst_le, InductTactics.subst_one] at t; exact t
  have hu : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hres := radicalAmbientEmbed_shiftDown_decomp_at
    (W := Syn.shift W) (J₀ := Syn.shift J₀) (N := Syn.shift N) (h := Syn.shift h) (r := Syn.shift r) hN'.wk hu
  rw [show Syn.shift J = radicalAmbientEmbed (Syn.shift W) (Syn.shift J₀)
        (Syn.shift N) (Syn.shift h) (Syn.shift r) (Syn.shift N * Syn.shift h) by
        simp only [J, m, Syn.shift, subst_radicalAmbientEmbed, PTm.subst_mul],
      show Syn.shift (matAdd (matMul J₀ (rowBlock N h zero) r h m)
        (matMul W (matMul J (shiftDownMat N h) r m m) r r m) r m) =
        matAdd (matMul (Syn.shift J₀) (rowBlock (Syn.shift N) (Syn.shift h) zero)
            (Syn.shift r) (Syn.shift h) (Syn.shift N * Syn.shift h))
          (matMul (Syn.shift W)
            (matMul (radicalAmbientEmbed (Syn.shift W) (Syn.shift J₀)
              (Syn.shift N) (Syn.shift h) (Syn.shift r) (Syn.shift N * Syn.shift h))
              (shiftDownMat (Syn.shift N) (Syn.shift h))
              (Syn.shift r) (Syn.shift N * Syn.shift h) (Syn.shift N * Syn.shift h))
            (Syn.shift r) (Syn.shift r) (Syn.shift N * Syn.shift h))
          (Syn.shift r) (Syn.shift N * Syn.shift h) by
        simp only [J, m, Syn.shift, subst_matAdd, subst_matMul, subst_rowBlock,
          subst_shiftDownMat, subst_radicalAmbientEmbed, PTm.subst_mul, ConciseIPRA.PTm.subst_zero],
      show Syn.shift m = Syn.shift N * Syn.shift h by simp only [m, Syn.shift, PTm.subst_mul]]
  exact hres

private def kummerTwistData (Sig D W W_inv J₀ U L₀ N h r : PTm n) : Fm PTm n :=
  le one N ⋏ le one h ⋏ freePowers U h N ⋏
  matEq (matMul L₀ J₀ h r h) (identityMat h) h h ⋏
  matEq (matMul W_inv W r r r) (identityMat r) r r ⋏
  matEq (matMul Sig J₀ r r h) J₀ r h ⋏
  matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h ⋏
  commutes D W r ⋏
  matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r

ipra_subst kummerTwistData [subst_le, RationalCyclicAction.subst_freePowers,
  subst_matEq, subst_matMul, subst_identityMat, subst_commutes, InductTactics.subst_one]

private theorem kummerTwistData_mk {Sig D W W_inv J₀ U L₀ N h r : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (leftW : Γ ⊢[PRAAx] matEq (matMul W_inv W r r r) (identityMat r) r r)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] kummerTwistData Sig D W W_inv J₀ U L₀ N h r :=
  ipra_and [hN, hh, hfree, left₀, leftW, hSig₀, hDJ₀, hDW, hSigW]

private theorem kummerTwistData_firstBlock_zero {Sig D W W_inv J₀ U L₀ N h r Y : PTm n}
    (hkt : Γ ⊢[PRAAx] kummerTwistData Sig D W W_inv J₀ U L₀ N h r)
    (hJY : Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r (N * h)) Y r (N * h) one)
      (zeroMat r one) r one) :
    Γ ⊢[PRAAx] matEq (matMul (rowBlock N h zero) Y h (N * h) one) (zeroMat h one) h one :=
  kummer_kernel_firstBlock_zero
    hkt.andE₁
    hkt.andE₂.andE₁
    hkt.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
    hJY

private theorem kummerTwistData_peel_step {Sig D W W_inv J₀ U L₀ N h r X j : PTm n}
    (hkt : Γ ⊢[PRAAx] kummerTwistData Sig D W W_inv J₀ U L₀ N h r)
    (hsuN : Γ ⊢[PRAAx] lt (succ j) N)
    (hJYj : Γ ⊢[PRAAx] matEq
      (matMul (radicalAmbientEmbed W J₀ N h r (N * h))
        (matMul (power (shiftDownMat N h) (N * h) j) X (N * h) (N * h) one) r (N * h) one)
      (zeroMat r one) r one) :
    let m := N * h
    let J := radicalAmbientEmbed W J₀ N h r m
    let M := shiftDownMat N h
    Γ ⊢[PRAAx]
      (matEq (matMul J (matMul (power M m (succ j)) X m m one) r m one) (zeroMat r one) r one ⋏
       matEq (matMul (rowBlock N h (succ j)) X h m one) (zeroMat h one) h one) := by
  intro m J M
  have hN := hkt.andE₁
  have hh := hkt.andE₂.andE₁
  have leftW := hkt.andE₂.andE₂.andE₂.andE₂.andE₁
  let Yj := matMul (power M m j) X m m one
  let Ysj := matMul (power M m (succ j)) X m m one
  have hR0Yj : Γ ⊢[PRAAx] matEq (matMul (rowBlock N h zero) Yj h m one) (zeroMat h one) h one :=
    kummerTwistData_firstBlock_zero hkt hJYj
  have hYsj_eq : Γ ⊢[PRAAx] matEq Ysj (matMul M Yj m m one) m one :=
    ipra_chain matEq_trans [
      matMul_congr_left X m m one (matEq_of_eq (power_succ M m j)),
      matMul_assoc M (power M m j) X m m m one]
  have hW_zero : Γ ⊢[PRAAx] matEq (matMul W (matMul J Ysj r m one) r r one)
      (zeroMat r one) r one :=
    ipra_chain matEq_trans [
      matEq_symm (matAdd_zero_left _ r one),
      matAdd_congr_matEq
        (matEq_symm (ipra_chain matEq_trans [
          matMul_congr_right J₀ r h one hR0Yj,
          matMul_zero_right r h one J₀]))
        (matMul_congr_right W r r one (matMul_congr_right J r m one hYsj_eq)),
      matAdd_congr_matEq
        (matEq_symm (matMul_assoc J₀ (rowBlock N h zero) Yj r h m one))
        (matMul_congr_right W r r one (matEq_symm (matMul_assoc J M Yj r m m one))),
      matAdd_congr_matEq (matEq_refl _ r one)
        (matEq_symm (matMul_assoc W (matMul J M r m m) Yj r r m one)),
      matEq_symm (matMul_add_left _ _ Yj r m one),
      matMul_congr_left Yj r m one (matEq_symm (radicalAmbientEmbed_shiftDown_decomp hN hh)),
      hJYj]
  have hJYsj : Γ ⊢[PRAAx] matEq (matMul J Ysj r m one) (zeroMat r one) r one :=
    ipra_chain matEq_trans [
      matEq_symm (matMul_id_left _ r one),
      matMul_congr_left _ r r one (matEq_symm leftW),
      matMul_assoc W_inv W _ r r r one,
      matMul_congr_right W_inv r r one hW_zero,
      matMul_zero_right r r one W_inv]
  have hR0Ysj : Γ ⊢[PRAAx] matEq (matMul (rowBlock N h zero) Ysj h m one) (zeroMat h one) h one :=
    kummerTwistData_firstBlock_zero hkt hJYsj
  have hRsjX : Γ ⊢[PRAAx] matEq (matMul (rowBlock N h (succ j)) X h m one) (zeroMat h one) h one :=
    ipra_chain matEq_trans [
      matMul_congr_left X h m one (matEq_symm (rowBlock_zero_power_shiftDown (succ j) hh |>.impE hsuN)),
      matMul_assoc (rowBlock N h zero) (power M m (succ j)) X h m m one,
      hR0Ysj]
  exact .andI hJYsj hRsjX

private theorem kummerTwistData_elim {Sig D W W_inv J₀ U L₀ N h r : PTm n} {φ : Fm PTm n}
    (hkt : Γ ⊢[PRAAx] kummerTwistData Sig D W W_inv J₀ U L₀ N h r)
    (k : (hN : Γ ⊢[PRAAx] le one N) → (hh : Γ ⊢[PRAAx] le one h) →
      (hfree : Γ ⊢[PRAAx] freePowers U h N) →
      (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h) →
      (leftW : Γ ⊢[PRAAx] matEq (matMul W_inv W r r r) (identityMat r) r r) →
      (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h) →
      (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h) →
      (hDW : Γ ⊢[PRAAx] commutes D W r) →
      (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) →
      Γ ⊢[PRAAx] φ) : Γ ⊢[PRAAx] φ :=
  k hkt.andE₁ hkt.andE₂.andE₁ hkt.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₁ hkt.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hkt.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

attribute [irreducible] kummerTwistData

/-- Iterative peeling: under a Kummer twist and left inverses `L₀ · J₀ ≈ I_h` and
`W_inv · W ≈ I_r`, every row block `u < N` of any vector in `ker(J)` vanishes. -/
theorem kummer_all_blocks_zero {Sig D W W_inv J₀ U L₀ N h r X : PTm n} (u : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (leftW : Γ ⊢[PRAAx] matEq (matMul W_inv W r r r) (identityMat r) r r)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r)
    (hJX : Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r (N * h)) X r (N * h) one)
      (zeroMat r one) r one) :
    let m := N * h
    let J := radicalAmbientEmbed W J₀ N h r m
    let M := shiftDownMat N h
    Γ ⊢[PRAAx] lt u N ⟶
      (matEq (matMul J (matMul (power M m u) X m m one) r m one) (zeroMat r one) r one ⋏
       matEq (matMul (rowBlock N h u) X h m one) (zeroMat h one) h one) := by
  intro m J M
  have hkt := kummerTwistData_mk hN hh hfree left₀ leftW hSig₀ hDJ₀ hDW hSigW
  dsimp only [J, M, m]
  ipra_binduct u using [subst_lt, subst_matEq, subst_matMul, subst_radicalAmbientEmbed,
    subst_power, subst_shiftDownMat, subst_rowBlock, subst_zeroMat, PTm.subst_mul,
    InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
  · refine .impI ?_
    let Γ₀ := lt zero N :: Γ
    have h0_eq : Γ₀ ⊢[PRAAx] matEq (matMul (power M m zero) X m m one) X m one :=
      matEq_trans (matMul_congr_left (Γ := Γ₀) X m m one (matEq_of_eq (power_zero (Γ := Γ₀) M m)))
        (matMul_id_left (Γ := Γ₀) X m one)
    have hJ0 := matEq_trans (matMul_congr_right (Γ := Γ₀) J r m one h0_eq) hJX.wk
    have hR0 := kummerTwistData_firstBlock_zero (hkt.wk (ψ := lt zero N)) (hJX.wk (ψ := lt zero N))
    exact .andI hJ0 hR0
  · ipra_step [ih] with [hkt] using
      [subst_lt, subst_matEq, subst_matMul, subst_radicalAmbientEmbed,
       subst_power, subst_shiftDownMat, subst_rowBlock, subst_zeroMat, PTm.subst_mul,
       subst_kummerTwistData, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_enter [hsuN] with [ih, hkt] using
      [subst_lt, subst_matEq, subst_matMul, subst_radicalAmbientEmbed,
       subst_power, subst_shiftDownMat, subst_rowBlock, subst_zeroMat, PTm.subst_mul,
       subst_kummerTwistData, InductTactics.subst_one, ConciseIPRA.PTm.subst_zero]
    ipra_scope j sh Δ
    have hjN : Δ ⊢[PRAAx] lt j (sh N) := le_of_lt hsuN
    exact kummerTwistData_peel_step hkt hsuN (ih.impE hjN).andE₁

/-- Full kernel injectivity of `radicalAmbientEmbed W J₀ N h r d` (`d ≐ N * h`)
from a Kummer twist and left inverses `L₀ · J₀ ≈ I_h` and `W_inv · W ≈ I_r`. -/
theorem radicalAmbientEmbed_injective_of_kummer_twist
    {Sig D W W_inv J₀ U L₀ N h r d X : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (leftW : Γ ⊢[PRAAx] matEq (matMul W_inv W r r r) (identityMat r) r r)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D W r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig W r r r) (matMul (matMul W D r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r d) X r d one)
      (zeroMat r one) r one ⟶ vecZero X d := by
  have hkt := kummerTwistData_mk hN hh hfree left₀ leftW hSig₀ hDJ₀ hDW hSigW
  refine .impI ?_
  let Γ₁ := matEq (matMul (radicalAmbientEmbed W J₀ N h r d) X r d one) (zeroMat r one) r one :: Γ
  have hJX : Γ₁ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r (N * h)) X r (N * h) one)
      (zeroMat r one) r one := by
    have h0 : Γ₁ ⊢[PRAAx] matEq (matMul (radicalAmbientEmbed W J₀ N h r d) X r d one)
        (zeroMat r one) r one := Prf.hyp0
    ipra_rw [dim.wk] at h0 using [subst_matEq, subst_matMul, subst_radicalAmbientEmbed, subst_zeroMat]
    exact h0
  have hall : Γ₁ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (matMul (rowBlock (Syn.shift N) (Syn.shift h) (var 0)) (Syn.shift X)
        (Syn.shift h) (Syn.shift N * Syn.shift h) one)
        (zeroMat (Syn.shift h) one) (Syn.shift h) one) := by
    refine .allI (.impI ?_)
    have hkt' := (hkt.wk (ψ := matEq (matMul (radicalAmbientEmbed W J₀ N h r d) X r d one) (zeroMat r one) r one)).shift; unfold Fm.shift at hkt'; rw [subst_kummerTwistData] at hkt'
    have hJX' := hJX.shift; unfold Fm.shift at hJX'
    rw [subst_matEq, subst_matMul, subst_radicalAmbientEmbed, subst_zeroMat,
      InductTactics.subst_one, PTm.subst_mul] at hJX'
    have hkt1 := hkt'.wk (ψ := lt (var 0) (Syn.shift N))
    have hJX1 := hJX'.wk (ψ := lt (var 0) (Syn.shift N))
    have hu : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ₁) ⊢[PRAAx]
        lt (var 0) (Syn.shift N) := Prf.hyp0
    exact kummerTwistData_elim hkt1 fun hN1 hh1 hfr1 l01 lW1 hS01 hDJ1 hDW1 hSW1 =>
      (kummer_all_blocks_zero (var 0) hN1 hh1 hfr1 l01 lW1 hS01 hDJ1 hDW1 hSW1 hJX1
        |>.impE hu).andE₂
  have hX0 := col_zero_of_all_rowBlocks_zero hN.wk hh.wk hall
  ipra_rw [dim.wk.eqSymm] at hX0 using [subst_matEq, subst_zeroMat]
  unfold vecZero
  refine .allI (.impI ?_)
  have hX0' := hX0.shift.wk (ψ := lt (var 0) (Syn.shift d)); unfold Fm.shift at hX0'
  rw [subst_matEq, subst_zeroMat, InductTactics.subst_one] at hX0'
  let Γ₂ := lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ₁
  have hi : Γ₂ ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have he := matEq_at hX0' hi (le_refl one)
  have hz := zeroMat_at (Syn.shift d) one (var 0) zero hi (le_refl one)
  exact RationalDivision.rationalEq_trans he (RationalDivision.rationalEq_of_eq hz)

end DownwardBlockPeeling

-- ============================================================================
-- Section 4: Automatic invertibility of W and public packaging
-- ============================================================================

section KummerRadicalFieldAndOrders

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- When `W = regRep Ω r ω` satisfies `W^N · J₀ ≈ J₀ · B` with left-invertible `J₀` and `B`
inside a rational field `Ω` (`N ≥ 1`, `h ≥ 1`), `W` is automatically left-invertible. -/
theorem ambient_radical_left_inverse {Ω aΩ r ω J₀ L₀ B B_inv N h : PTm n}
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (leftB : Γ ⊢[PRAAx] matEq (matMul B_inv B h h h) (identityMat h) h h)
    (hroot : Γ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h) :
    Γ ⊢[PRAAx] matEq (matMul (ratInv (regRep Ω r ω) r) (regRep Ω r ω) r r r)
      (identityMat r) r r := by
  let W := regRep Ω r ω
  refine .orE (isRatField_zero_or_nonzero_regRep fldΩ ω) ?_ (ratInv_mul_left W r Prf.hyp0)
  let Γ₁ := matEq W (zeroMat r r) r r :: Γ
  have hz : Γ₁ ⊢[PRAAx] matEq W (zeroMat r r) r r := Prf.hyp0
  have hNpos : Γ₁ ⊢[PRAAx] N ≐ succ (pred N) := Common.pos_of_one_le hN.wk
  have hpow0 : Γ₁ ⊢[PRAAx] matEq (power W r N) (zeroMat r r) r r :=
    ipra_chain matEq_trans [
      matEq_of_eq (power_congr_exp_k W r hNpos),
      matEq_of_eq (power_succ W r (pred N)),
      matMul_congr_left (power W r (pred N)) r r r hz,
      matMul_zero_left r r r (power W r (pred N))]
  have hJB0 : Γ₁ ⊢[PRAAx] matEq (matMul J₀ B r h h) (zeroMat r h) r h :=
    ipra_chain matEq_trans [
      matEq_symm hroot.wk,
      matMul_congr_left J₀ r r h hpow0,
      matMul_zero_left r r h J₀]
  have hI0 : Γ₁ ⊢[PRAAx] matEq (identityMat h) (zeroMat h h) h h :=
    ipra_chain matEq_trans [
      matEq_symm leftB.wk,
      matMul_congr_right B_inv h h h
        (ipra_chain matEq_trans [
          matEq_symm (matMul_id_left B h h),
          matMul_congr_left B h h h (matEq_symm left₀.wk),
          matMul_assoc L₀ J₀ B h r h h,
          matMul_congr_right L₀ h r h hJB0,
          matMul_zero_right h r h L₀]),
      matMul_zero_right h h h B_inv]
  have h10 : Γ₁ ⊢[PRAAx] RationalArgmin.rationalEq (scalarOne : PTm n) scalarZero :=
    RationalDivision.rationalEq_trans
      (RationalDivision.rationalEq_of_eq (identityMat_diag h zero zero hh.wk hh.wk (.eqRefl zero)).eqSymm)
      (RationalDivision.rationalEq_trans (matEq_at hI0 hh.wk hh.wk)
        (RationalDivision.rationalEq_of_eq (zeroMat_at h h zero zero hh.wk hh.wk)))
  exact RationalNonzero.not_nonzero_of_rationalEq_zero h10
    RationalRepresentationOrder.scalar_one_nonzero

/-- Convenience corollary of `ambient_radical_left_inverse` from `nonzero (determinant B h)`. -/
theorem ambient_radical_left_inverse_of_nonzero_det {Ω aΩ r ω J₀ L₀ B N h : PTm n}
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hroot : Γ ⊢[PRAAx] matEq (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h) :
    Γ ⊢[PRAAx] matEq (matMul (ratInv (regRep Ω r ω) r) (regRep Ω r ω) r r r)
      (identityMat r) r r :=
  ambient_radical_left_inverse fldΩ hN hh left₀ (ratInv_mul_left B h hB_det) hroot

/-- `isRatField` for a block-shift radical table from a Kummer twist `(Sig, D, U)`
(eliminating any explicit `(N * h)`-dimensional retraction `L`). -/
theorem blockShift_isRatField_of_kummer_twist
    {E F B N h d Ω aΩ r J₀ L₀ ω Sig D U : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (hfree : Γ ⊢[PRAAx] freePowers U h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hDJ₀ : Γ ⊢[PRAAx] matEq (matMul D J₀ r r h) (matMul J₀ U r h h) r h)
    (hDW : Γ ⊢[PRAAx] commutes D (regRep Ω r ω) r)
    (hSigW : Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) D r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] isRatField E (stdCol d zero) d := by
  have leftW := ambient_radical_left_inverse_of_nonzero_det fldΩ hN hh left₀ hB_det hroot
  exact blockShift_isRatField_of_ambient_injective commF fldΩ hN hh dim htab hB hbase hroot
    (fun X => radicalAmbientEmbed_injective_of_kummer_twist
      hN hh dim hfree left₀ leftW hSig₀ hDJ₀ hDW hSigW)

private def baseIntertwinesK (J₀ F Ω r h : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
      (matMul (regRep (Syn.shift Ω) (Syn.shift r)
        (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
        (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
      (Syn.shift r) (Syn.shift h))

ipra_subst baseIntertwinesK
  [subst_matEq, subst_matMul, subst_entry, subst_regRep, subst_stdCol,
   InductTactics.subst_one, Syn.subst_shift, Syn.shift_subst]

private theorem baseIntertwinesK_at {J₀ F Ω r h j : PTm n}
    (hbi : Γ ⊢[PRAAx] baseIntertwinesK J₀ F Ω r h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] matEq (matMul J₀ (entry F j) r h h)
      (matMul (regRep Ω r (matMul J₀ (stdCol h j) r h one)) J₀ r r h) r h := by
  have hall := hbi.allE j
  simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry,
    subst_regRep, subst_stdCol, Syn.subst_inst_shift, Syn.subst_var, InductTactics.subst_one] at hall
  exact hall.impE hj

private theorem base_transport_of_hbase {F Ω J₀ h r : PTm n}
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      transportAt (Syn.shift F) (Syn.shift Ω) (Syn.shift J₀) (Syn.shift J₀)
        (Syn.shift h) (Syn.shift r) (stdCol (Syn.shift h) (var 0))) := by
  have hbi : Γ ⊢[PRAAx] baseIntertwinesK J₀ F Ω r h := hbase
  refine .allI (.impI ?_)
  have hbs : List.map Fm.shift Γ ⊢[PRAAx]
      baseIntertwinesK (Syn.shift J₀) (Syn.shift F) (Syn.shift Ω) (Syn.shift r) (Syn.shift h) := by
    have t := hbi.shift; unfold Fm.shift at t; rw [subst_baseIntertwinesK] at t; exact t
  have hi : (lt (var 0) (Syn.shift h) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift h) := Prf.hyp0
  have hrep := regRep_stdCol (Syn.shift F) (Syn.shift h) (var 0) hi
  unfold transportAt
  exact matEq_trans (matMul_congr_right (Syn.shift J₀) (Syn.shift r) (Syn.shift h) (Syn.shift h) hrep)
    (baseIntertwinesK_at hbs.wk hi)

/-- Base-element specialization: derives `D · J₀ ≈ J₀ · U` and `D · W ≈ W · D` automatically
for `U := regRep F h u₀` and `D := regRep Ω r (J₀ · u₀)`. -/
theorem blockShift_isRatField_of_base_kummer_twist
    {E F B N h d Ω aΩ r J₀ L₀ ω Sig u₀ : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (hfree : Γ ⊢[PRAAx] freePowers (regRep F h u₀) h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hSigω : Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r (matMul J₀ u₀ r h one)) r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] isRatField E (stdCol d zero) d := by
  have htr := transportAt_of_basis commF fldΩ.andE₁ (base_transport_of_hbase hbase) u₀
  have hDJ₀ : Γ ⊢[PRAAx] matEq
      (matMul (regRep Ω r (matMul J₀ u₀ r h one)) J₀ r r h)
      (matMul J₀ (regRep F h u₀) r h h) r h := matEq_symm htr
  have hDW : Γ ⊢[PRAAx] commutes (regRep Ω r (matMul J₀ u₀ r h one)) (regRep Ω r ω) r :=
    regRep_comm Ω aΩ r (matMul J₀ u₀ r h one) ω fldΩ.andE₁
  exact blockShift_isRatField_of_kummer_twist commF fldΩ hN hh dim htab hB hB_det hbase hroot
    hfree left₀ hSig₀ hDJ₀ hDW hSigω

/-- Full `orderData E (stdCol d zero) d (basisBound E d)` from a base-element Kummer twist. -/
theorem blockShift_orderData_of_base_kummer_twist
    {E F B N h d Ω aΩ r J₀ L₀ ω Sig u₀ : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (htab : Γ ⊢[PRAAx] isBlockShiftTable E F B N h d)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (iF : Γ ⊢[PRAAx] integerBasis F h)
    (iB : Γ ⊢[PRAAx] integerRect B h h)
    (wf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift d) (Syn.shift d)))
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (hfree : Γ ⊢[PRAAx] freePowers (regRep F h u₀) h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hSigω : Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r (matMul J₀ u₀ r h one)) r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] orderData E (stdCol d zero) d (basisBound E d) :=
  have hd : Γ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) dim.eqSymm (Common.one_le_mul N h hN hh)
  ipra_and [
    blockShift_isRatField_of_base_kummer_twist commF fldΩ hN hh dim htab hB hB_det hbase hroot
      hfree left₀ hSig₀ hSigω,
    blockShift_integerBasis hN hh dim htab iF iB wf,
    integer_stdCol d zero hd,
    basis_bound E d,
    hd]

private theorem commAlg_stdCol_of_unit_k {E e d : PTm n}
    (h0 : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (huq : Γ ⊢[PRAAx] matEq e (stdCol d zero) d one) :
    Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d := by
  refine RationalCommutingBasis.algebra (.allI (.impI ?_)) h0.andE₂
  have h0' := h0.shift; unfold Fm.shift at h0'
  rw [subst_isCommRatAlg] at h0'
  have huq' : List.map Fm.shift Γ ⊢[PRAAx] matEq (Syn.shift e) (Syn.shift (stdCol d zero)) (Syn.shift d) one := by
    have h := huq.shift; unfold Fm.shift at h
    rw [subst_matEq, InductTactics.subst_one] at h
    exact h
  have hi : (lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ) ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have hat := RationalStarAlgebraTraceForm.isRatAlg_rightUnit_at h0'.andE₁.wk hi
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm huq'.wk)) hat

/-- End-to-end `CyclicInclusion` for a block-shift radical table using only a base retraction
`L₀ · J₀ ≈ I_{q.d}` and an ambient Kummer twist `Sig` (no `(N * q.d)`-dimensional retraction `L`). -/
theorem blockShift_kummer_cyclicInclusion
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ : PTm 1}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x) :
    let p := blockShiftOrderProgram E (N * q.d)
    let U := regRep q.E q.d u₀
    CyclicInclusion M x p q (blockPowerAction U N q.d) (projection N q.d) (inclusion N q.d) N := by
  intro p U
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * q.d))
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x := by
    have hh : le one q.d ∈ theory M x :=
      ipra_fact [ord_q] => ord_q.andE₂.andE₂.andE₂.andE₂
    have commF : isCommRatAlg q.E (stdCol q.d zero) q.d ∈ theory M x :=
      ipra_fact [ord_q, unit_q] => commAlg_stdCol_of_unit_k ord_q.andE₁.andE₁ unit_q
    have hB' : inRegAlg q.E (stdCol q.d zero) q.d B ∈ theory M x :=
      ipra_fact [hB, unit_q] =>
        matEq_trans hB (regRep_congr_matEq (matMul_congr_right B q.d q.d one unit_q))
    have hfree : freePowers (regRep q.E q.d u₀) q.d N ∈ theory M x :=
      ipra_fact [hcyc] => hcyc.andE₂.andE₂.andE₂
    have iF : integerBasis q.E q.d ∈ theory M x :=
      ipra_fact [ord_q] => ord_q.andE₂.andE₁
    have hfld : isRatField p.E p.e p.d ∈ theory M x :=
      ipra_fact [commF, fldΩ, hN, hh, htab, hB', hB_det, hbase, hroot, hfree, left₀, hSig₀, hSigω] =>
        blockShift_isRatField_of_base_kummer_twist commF fldΩ hN hh (.eqRefl (N * q.d))
          htab hB' hB_det hbase hroot hfree left₀ hSig₀ hSigω
    have hib : integerBasis p.E p.d ∈ theory M x :=
      ipra_fact [hN, hh, htab, iF, iB, wf] =>
        blockShift_integerBasis hN hh (.eqRefl (N * q.d)) htab iF iB wf
    exact ipra_fact [hfld, hib, hN, hh] =>
      have hd := Common.one_le_mul N q.d hN hh
      ipra_and [hfld, hib, integer_stdCol (N * q.d) zero hd, basis_bound E (N * q.d), hd]
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (matEq_refl _ _ _)
  exact blockShift_cyclicInclusion ord_p ord_q hN dim unit_p unit_q htab hB hcyc

/-- End-to-end `EulerProjection` for a Kummer-twisted block-shift radical table
(requiring no explicit `(N * q.d)`-dimensional retraction `L`). -/
theorem blockShift_kummer_eulerProjection
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let p := blockShiftOrderProgram E (N * q.d)
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  intro p U k_p ν W F G
  have c := blockShift_kummer_cyclicInclusion ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω
  have orig : matEq (matMul (blockPowerAction U N q.d) (inclusion N q.d) p.d p.d q.d)
      (inclusion N q.d) p.d q.d ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * q.d))
  exact cyclic_residueOrbit_eulerProjection c orig pres_q t hr htag_one

/-- End-to-end orbit locking for a Kummer-twisted block-shift radical table
given `N ≤ (maximalCyclicQuotient ...).card` (no explicit retraction `L` required). -/
theorem blockShift_kummer_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ k_q r B₀ a b : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      RationalMatrixAlgebra.wellFormedRect
        (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (hlow : le N (maximalCyclicQuotient (blockShiftOrderProgram E (N * q.d)) q
      (blockPowerAction (regRep q.E q.d u₀) N q.d) (projection N q.d) N).card ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := blockShiftOrderProgram E (N * q.d)
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro p U k_p ν W F G
  have c := blockShift_kummer_cyclicInclusion ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω
  have orig : matEq (matMul (blockPowerAction U N q.d) (inclusion N q.d) p.d p.d q.d)
      (inclusion N q.d) p.d q.d ∈ theory M x :=
    ipra_fact [hN] => blockPowerAction_firstBlock hN (.eqRefl (N * q.d))
  have hmax := c.maximalCyclicQuotient_card_eq orig hlow
  exact cyclic_orbit_locks_residueTag c orig pres_q t hr htag_one hmax ha hb

end KummerRadicalFieldAndOrders

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
