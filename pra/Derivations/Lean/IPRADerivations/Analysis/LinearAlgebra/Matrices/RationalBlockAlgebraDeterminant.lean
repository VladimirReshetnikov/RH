import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Primitive-Recursive Block-Algebra Determinants, Field Dichotomy, and Hermitian Pullbacks

General rational linear algebra module (outside `GRH/`) developing finite-dimensional
block-matrix algebra and determinant reduction over rational commutative algebras and fields:

1. **Section 0 — Primitive-Recursive Zero Test, Field Dichotomy, Pivot Search, and Commutation**:
   - `isNonzero q`: decidable primitive-recursive test `isLt zero (zabs (numeratorOf q))`
     matching the predicate `nonzero q`.
   - `isRatField E uAlg h`: finite-dimensional commutative rational field predicate
     (`isCommRatAlg E uAlg h` together with zero-or-invertible dichotomy in `regRep E h`).
   - `firstBlockPivot A rem h`: primitive-recursive bounded search for the least block row
     `p < rem` with invertible `(p, 0)` block `blk A p zero h`.
   - `inRegAlg_iff_comm_basis`: characterization of the regular-representation subalgebra as the
     commutant of the regular-representation basis matrices `E_k`.
2. **Section 1 — Block-Algebra Matrices `isBlockAlgMat`, Closure Laws, and `isBlockHermitian`**:
   - Closure under `zeroMat`, `identityMat`, `matAdd`, `scaleMat`, `matNeg`, `matSub`,
     `matKron`, `blockSwapMat`, arbitrary `matMul` (via `blkProdSum`), `blockSchur`, `ratInv`,
     and `starAdjoint`.
   - `isBlockAlgMat_iff_comm_blockBasis`: global block-basis commutation criterion
     `A · (I_v ⊗ E_k) = (I_u ⊗ E_k) · A`.
   - `isBlockHermitian`: block `∗`-Hermitian matrices over `isStarAlg E uAlg C h`, symmetry of
     `traceForm (basisTraceGram E C h) G v h`, pullback invariance `isBlockHermitian_pullback`,
     and `K`-linearity of the trace-form metric projector (`metricProjector_traceForm_eq_starAdjoint`,
     `isBlockAlgMat_metricProjector_traceForm`).
3. **Section 2 — Iterated Block Schur Elimination (`blockAlgDet`) and Master Norm-Determinant Theorem**:
   - Defines `blockElimStep`, `blockElimState`, `blockElimMat`, `blockElimAcc`, `blockAlgDet`, and
     `blockAlgDetCoords`.
   - Proves the master loop invariant `blockElimState_inv` over `isRatField E uAlg h`, yielding:
     `blockAlgDet_inRegAlg`, `determinant_eq_blockAlgDet`,
     `determinant_eq_algNorm_blockAlgDet`, and `val_determinant_eq_val_algNorm`
     (`det_Q(A) = N_{K/Q}(det_K A)` and `v_p(det_Q A) = v_p(N_{K/Q}(det_K A))`).
4. **Section 3 — Trace-Form Norm-Determinant, Kronecker Power, and `∗`-Adjoint Corollaries**:
   - `determinant_traceForm_blockAlgMat`, `val_determinant_traceForm_blockAlgMat`,
     `determinant_traceForm_gram_blockAlgMat`, `val_determinant_traceForm_gram_blockAlgMat`,
     `traceForm_pullback_blockHermitian`, `determinant_blockAlgMat_matKron`,
     `determinant_starAdjoint`, and `algNorm_blockAlgDet_starAdjoint`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant

open_ipra
open LeanProofs.IPRA (one two)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalHorner (qzero qadd subst_qzero subst_qadd canonical)
open GaussianRationalSyntheticDivision (qadd_congr qzero_canonical)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ sum_congr_bounded)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed subst_scalarZero subst_scalarOne
    embed_congr embed_equal embed_eq_iff embed_zero embed_one embed_add embed_multiply embed_canonical)
open RationalArithmetic
  (add multiply negative recode subst_add subst_multiply subst_negative subst_recode)
open RationalAlgebra
  (add_congr multiply_congr negative_congr add_commutative add_associative
    multiply_commutative multiply_associative multiply_add multiply_negative negative_involution)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision
  (divide subtract subst_subtract rationalEq_of_eq rationalEq_refl rationalEq_symm
    rationalEq_trans rationalEq_recode rationalEq_add_congr rationalEq_multiply_congr
    rationalEq_negative_congr rationalEq_zero_of_zabs_eq_zero
    add_zero_left add_zero_right subtract_self
    multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open RationalLocalExceptional
  (matMul_add_right matMul_add_left matNeg_eq_scaleMat matMul_neg_left matMul_neg_right)
open RationalLocalInversion
  (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq determinant_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalMatrixAlgebra
  (isEq subst_isEq isLt subst_isLt condVal subst_condVal
    isEq_congr isEq_cases isEq_of_eq eq_of_isEq_one ne_of_isEq_zero isEq_of_ne isEq_self
    isLt_congr isLt_of_lt isLt_of_le isLt_cases
    condVal_congr condVal_one condVal_zero cell_congr
    identityMat subst_identityMat
    matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
    matMul subst_matMul matMul_congr matMul_congr_left matMul_congr_right
    matMul_assoc matMul_id_left matMul_id_right subst_up_shift
    determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at matNeg subst_matNeg matNeg_congr_matEq
    matAdd subst_matAdd matAdd_at matAdd_congr_matEq
    matMul_zero_left matMul_zero_right transpose_identityMat determinant_transpose)
open RationalElementaryMatrices
  (swapIdx subst_swapIdx swapIdx_congr swapIdx_r swapIdx_lt)
open RationalDeterminantGramMatrix
  (gramMatrix subst_gramMatrix determinant_gram)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_right ratInv_mul_left ratInv_congr_matEq
    ratInv_matMul symmetric_to_matEq_transpose symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric subst_symmetric)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_congr_matEq
    metricGram subst_metricGram metricProjector subst_metricProjector metricGram_symmetric)
open RationalKroneckerProduct
  (matKron subst_matKron matKron_congr_matEq matKron_id
    matKron_scale_left matKron_scale_right
    transpose_matKron matMul_matKron metricGram_matKron gramMatrix_matKron
    determinant_matKron ratInv_matKron determinant_zero matMul_congr_matEq)
open RationalBlockSchur
  (blockSwapMat subst_blockSwapMat blockSwapMat_invol determinant_blockSwapMat_eq
    determinant_blockSwapMat_ne blockSchur subst_blockSchur
    blk subst_blk blk_congr blk_at blk_congr_matEq matEq_of_blk
    blk_zeroMat blk_identityMat_diag blk_identityMat_off
    blk_matAdd blk_matNeg blk_matSub blk_scaleMat blk_matKron
    blk_blockSwap_left blk_blockSchur determinant_blockSchur_succ
    determinant_zero_first_block_col_succ
    blkMulData subst_blkMulData blkMulBody blkMulBody_at blk_matMul_cell
    determinant_zeroMat)
open RationalStarAlgebraTraceForm
  (colOfMat subst_colOfMat colOfMat_congr colOfMat_at colOfMat_congr_matEq
    stdCol subst_stdCol stdCol_diag stdCol_off matMul_stdCol
    regRep subst_regRep regRep_congr regRep_congr_matEq regRep_stdCol
    algCoords subst_algCoords algMul subst_algMul algNorm subst_algNorm
    inRegAlg subst_inRegAlg isRatAlg subst_isRatAlg isCommRatAlg subst_isCommRatAlg
    isRatAlg_rightUnit_at isRatAlg_leftUnit
    algCoords_regRep regRep_comm
    inRegAlg_congr_matEq inRegAlg_regRep inRegAlg_zero inRegAlg_id
    inRegAlg_add inRegAlg_scale inRegAlg_neg inRegAlg_sub inRegAlg_mul inRegAlg_ratInv
    algNorm_mul algNorm_scale algNorm_neg
    algStar subst_algStar algStar_congr isStarAlg subst_isStarAlg algStar_invol
    basisTraceGram subst_basisTraceGram basisTraceGram_symmetric basisTraceGram_adjoint_regRep
    blockMetric subst_blockMetric traceForm subst_traceForm
    starAdjoint subst_starAdjoint
    blk_mul_blockMetric_left blk_mul_blockMetric_right blk_traceForm
    blockMetric_mul_starAdjoint blk_starAdjoint blk_starAdjoint_regRep
    traceForm_symmetric_of_hermitian traceForm_pullback_starAdjoint
    determinant_blockMetric determinant_traceForm determinant_traceForm_gram)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalPrimeValuation
  (nonzero subst_nonzero value subst_value congr_value value_multiply value_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Helpers, Decidable `isNonzero`, `isRatField`, Pivot Search, and Commutation -/

private theorem up_var_zero {k l : ℕ} (σ : Fin k → PTm l) : Syn.up σ 0 = var 0 := by
  simp only [Syn.up_zero]

private theorem up2_var_one {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up (Syn.up σ) 1 = var 1 := by
  have hk : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  have hl : Fin.succ (0 : Fin (l + 1)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [hk, Syn.up_succ, Syn.up_zero, Syn.shift, Syn.subst_var, hl]

private theorem fin_succ_zero_eq_one {k : ℕ} :
    (Fin.succ (0 : Fin (k + 1))) = (1 : Fin (k + 2)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt])

private theorem subst_up2_shift2 {l : ℕ} (σ : Fin n → PTm l) (t : PTm n) :
    Syn.subst (Syn.up (Syn.up σ)) (Syn.shift (Syn.shift t)) =
      Syn.shift (Syn.shift (Syn.subst σ t)) := by
  rw [subst_up_shift, subst_up_shift]

private theorem up_inst_var_one {k : ℕ} (t : PTm k) :
    Syn.up (Syn.inst t) 1 = Syn.shift t := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1, Syn.up_succ, Syn.inst_zero]

private theorem up_repl_var_one {k : ℕ} (t : PTm (k + 1)) :
    Syn.up (Syn.repl t) 1 = Syn.shift t := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp [Nat.mod_eq_of_lt])
  rw [h1, Syn.up_succ, Syn.repl_zero]

@[simp] private theorem subst_one {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem shift_zero : Syn.shift (zero : PTm n) = zero := PTm.subst_zero _

private theorem shift_succ (t : PTm n) : Syn.shift (succ t) = succ (Syn.shift t) :=
  PTm.subst_succ _ t

private theorem subst_succ_eq_shift (t : PTm n) :
    Syn.subst (fun i => var i.succ) t = Syn.shift t := rfl

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  LeanProofs.IPRA.zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_ne_symm {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] neg (b ≐ a) :=
  .impI (h.wk.impE Prf.hyp0.eqSymm)

private theorem zero_ne_one : Γ ⊢[PRAAx] neg ((zero : PTm n) ≐ one) :=
  .impI (lt_irrefl zero _ (le_congr (.eqRefl one) Prf.hyp0.eqSymm (le_refl one)))

private theorem zero_lt_succ (a : PTm n) : Γ ⊢[PRAAx] lt zero (succ a) :=
  Order.zero_lt_of_eq_succ (.eqRefl (succ a))

private theorem ratEq_mul_one_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarOne x) x :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left x)) (rationalEq_recode x)

private theorem ratEq_mul_one_right (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply x scalarOne) x :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right x)) (rationalEq_recode x)

private theorem ratEq_mul_zero_left (x : PTm n) {y : PTm n}
    (hy : Γ ⊢[PRAAx] rationalEq y scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply y x) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr hy (rationalEq_refl x))
    (rationalEq_of_eq (multiply_zero_left x))

private theorem ratEq_mul_zero_right (x : PTm n) {y : PTm n}
    (hy : Γ ⊢[PRAAx] rationalEq y scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl x) hy)
    (rationalEq_of_eq (multiply_zero_right x))

private theorem rationalEq_multiply_assoc (a b c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply a b) c) (multiply a (multiply b c)) :=
  rationalEq_of_eq (multiply_associative a b c)

private theorem nonzero_power {a : PTm n} (k : PTm n) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero (power a k) :=
  (value_power two a k prime_two ha).andE₁

private theorem nonzero_multiply {a b : PTm n}
    (ha : Γ ⊢[PRAAx] nonzero a) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] nonzero (multiply a b) :=
  (value_multiply two a b prime_two ha hb).andE₁

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  (RationalPrimeValuation.value_of_representation two scalarOne one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl one) (Foundations.GapDecision.zabs_ofNat one).eqSymm (le_refl one))
    (le_refl one)
    (LeanProofs.IPRA.Analysis.RationalIntegerNormalization.normalize_preserves_value
      (ZT.ofNat one) one (le_refl one))).andE₁

private theorem power_congr_rat {a b : PTm n} (k : PTm n) (hab : Γ ⊢[PRAAx] rationalEq a b) :
    Γ ⊢[PRAAx] rationalEq (power a k) (power b k) := by
  have all : Γ ⊢[PRAAx] .all (rationalEq (power (Syn.shift a) (var 0)) (power (Syn.shift b) (var 0))) := by
    ipra_qfind [subst_rationalEq, subst_power]
    · exact rationalEq_of_eq ((power_zero a).eqTrans (power_zero b).eqSymm)
    · let Δ := rationalEq (power (Syn.shift a) (var 0)) (power (Syn.shift b) (var 0)) :: Γ.map Fm.shift
      have ha : Δ ⊢[PRAAx] _ := power_succ (Γ := Δ) (Syn.shift a) (var 0)
      have hb : Δ ⊢[PRAAx] _ := power_succ (Γ := Δ) (Syn.shift b) (var 0)
      have hab₁ : Δ ⊢[PRAAx] rationalEq (Syn.shift a) (Syn.shift b) := by
        simpa only [Δ, Fm.shift, subst_rationalEq, Syn.shift] using hab.shift.wk
      exact rationalEq_trans (rationalEq_of_eq ha)
        (rationalEq_trans (rationalEq_multiply_congr Prf.hyp0 hab₁) (rationalEq_of_eq hb.eqSymm))
  simpa only [subst_rationalEq, subst_power, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k

private theorem ratEq_power_one (m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (power (scalarOne : PTm n) m) scalarOne := by
  have all : Γ ⊢[PRAAx] .all (rationalEq (power scalarOne (var 0)) scalarOne) := by
    ipra_qfind [subst_rationalEq, subst_power, subst_scalarOne]
    · exact rationalEq_of_eq (power_zero scalarOne)
    · have hp := power_succ (Γ := (rationalEq (power scalarOne (var 0)) scalarOne :: Γ.map Fm.shift))
        scalarOne (var 0)
      exact rationalEq_trans (rationalEq_of_eq hp)
        (rationalEq_trans (rationalEq_multiply_congr Prf.hyp0 (rationalEq_refl scalarOne))
          (ratEq_mul_one_left scalarOne))
  simpa only [subst_rationalEq, subst_power, subst_scalarOne, Syn.subst_var, Syn.inst_zero] using all.allE m

private theorem zabs_numerator_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] zabs (numeratorOf a) ≐ zabs (numeratorOf b) := by
  refine Foundations.GapDecision.zabs_congr ?_
  simp only [numeratorOf, ZT.toZ]
  rw [natEq (congrFst (congrFst h)), natEq (congrSnd (congrFst h))]

private theorem eq_of_rationalEq_code {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rationalEq a b :=
  rationalEq_of_eq h

private theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  matEq_congr (.eqRefl A) h (.eqRefl M) (.eqRefl N) (matEq_refl A M N)

private theorem zeroMat_congr {M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] zeroMat M N ≐ zeroMat M' N' := by
  ipra_congr (zeroMat (var 0) (var 1) : PTm 2) with [hM, hN]

private theorem forall_lt_lt (u v : PTm n) (P : Fm PTm (n + 2))
    (h : (lt (var 0) (Syn.shift (Syn.shift v)) :: lt (var 1) (Syn.shift (Syn.shift u)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] P) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift u) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶ P)) := by
  refine .allI (.impI (.allI (.impI ?_)))
  simpa only [Fm.shift, List.map_cons, List.map_map, Function.comp_apply, subst_lt,
    Syn.subst_var, fin_succ_zero_eq_one, subst_succ_eq_shift] using h

/-! ### Bounded Syntax & Bounded Induction Helpers -/

private def rationalEqSyntax (a b : PTm n) : BFm n :=
  .eq (RationalArgmin.left a b) (RationalArgmin.left b a)

private theorem formula_rationalEqSyntax (a b : PTm n) :
    formula (rationalEqSyntax a b) = rationalEq a b := rfl

private def matEqSyntax (A B M N : PTm n) : BFm n :=
  .all M (.all (Syn.shift N)
    (rationalEqSyntax (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0)) (var 0))
      (cell (Syn.shift (Syn.shift B)) (Syn.shift (var 0)) (var 0))))

private theorem formula_matEqSyntax (A B M N : PTm n) :
    formula (matEqSyntax A B M N) = matEq A B M N := rfl

private def inRegAlgSyntax (E uAlg h X : PTm n) : BFm n :=
  matEqSyntax X (regRep E h (algCoords X uAlg h)) h h

private theorem formula_inRegAlgSyntax (E uAlg h X : PTm n) :
    formula (inRegAlgSyntax E uAlg h X) = inRegAlg E uAlg h X := rfl

private theorem binduct_upto (N : PTm n) (A : BFm (n + 1))
    (h0 : Γ ⊢[PRAAx] (formula A).subst (Syn.inst zero))
    (hs : (lt (var 0) (Syn.shift N) :: formula A :: Γ.map Fm.shift) ⊢[PRAAx]
      (formula A).subst (repl (succ (var 0)))) :
    Γ ⊢[PRAAx] (formula A).subst (Syn.inst N) := by
  let inv : BFm (n + 1) := .imp (.le (var 0) (Syn.shift N)) A
  have hb : Γ ⊢[PRAAx] (formula inv).subst (Syn.inst zero) := by
    simpa only [inv, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.impI h0.wk
  have hstep : formula inv :: Γ.map Fm.shift ⊢[PRAAx] (formula inv).subst (repl (succ (var 0))) := by
    simp only [inv, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus,
      PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := le (succ (var 0)) (Syn.shift N) ::
      (monus (var 0) (Syn.shift N) ≐ zero ⟶ formula A) :: Γ.map Fm.shift
    have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    have hih : Δ ⊢[PRAAx] formula A := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
    have hImpl : Γ.map Fm.shift ⊢[PRAAx]
        formula A ⟶ lt (var 0) (Syn.shift N) ⟶ (formula A).subst (repl (succ (var 0))) :=
      .impI (.impI hs)
    exact .impE (.impE hImpl.wk.wk hih) hlt
  have hAll := Foundations.BoundedSyntaxInduction.induction_at inv N hb hstep
  simp only [inv, formula, BFm.le, Fm.subst_imp, Fm.subst_eq, PTm.subst_monus,
    PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hAll
  exact hAll.impE (le_refl N)

/-! ### Decidable Nonzero Test `isNonzero` -/

/-- Decidable `0/1` test for `nonzero q`: `isLt zero (zabs (numeratorOf q))`. -/
def isNonzero (q : PTm n) : PTm n := isLt zero (zabs (numeratorOf q))

ipra_subst isNonzero [subst_isLt, PTm.subst_zero, subst_zabs, subst_numeratorOf]

theorem isNonzero_congr {q q' : PTm n} (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] isNonzero q ≐ isNonzero q' :=
  isLt_congr (.eqRefl zero) (zabs_numerator_congr h)

theorem isNonzero_one_of_nonzero {q : PTm n} (h : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] isNonzero q ≐ one :=
  isLt_of_lt h

theorem isNonzero_zero_of_zabs_zero {q : PTm n} (h : Γ ⊢[PRAAx] zabs (numeratorOf q) ≐ zero) :
    Γ ⊢[PRAAx] isNonzero q ≐ zero :=
  isLt_of_le (le_congr h.eqSymm (.eqRefl zero) (le_refl zero))

theorem nonzero_of_isNonzero_one {q : PTm n} (h : Γ ⊢[PRAAx] isNonzero q ≐ one) :
    Γ ⊢[PRAAx] nonzero q := by
  refine .orE (zero_or_succ (zabs (numeratorOf q))) ?_ ?_
  · have h0 := isNonzero_zero_of_zabs_zero (Γ := ((zabs (numeratorOf q) ≐ zero) :: Γ)) Prf.hyp0
    exact .botE _ (zero_ne_one.impE (h0.eqSymm.eqTrans h.wk))
  · exact Order.zero_lt_of_eq_succ Prf.hyp0

theorem rationalEq_zero_of_isNonzero_zero {q : PTm n} (h : Γ ⊢[PRAAx] isNonzero q ≐ zero) :
    Γ ⊢[PRAAx] rationalEq q scalarZero := by
  refine .orE (zero_or_succ (zabs (numeratorOf q))) ?_ ?_
  · exact rationalEq_zero_of_zabs_eq_zero Prf.hyp0
  · have hlt : ((zabs (numeratorOf q) ≐ succ (pred (zabs (numeratorOf q)))) :: Γ) ⊢[PRAAx]
        nonzero q := Order.zero_lt_of_eq_succ Prf.hyp0
    have h1 := isNonzero_one_of_nonzero hlt
    exact .botE _ (zero_ne_one.impE (h.wk.eqSymm.eqTrans h1))

theorem isNonzero_cases (q : PTm n) :
    Γ ⊢[PRAAx] (isNonzero q ≐ zero) ⋎ (isNonzero q ≐ one) :=
  isLt_cases zero (zabs (numeratorOf q))

/-! ### Finite-Dimensional Commutative Rational Field Predicate `isRatField` -/

/-- Predicate asserting that `(E, uAlg, h)` presents a finite-dimensional commutative rational field:
every `L(x)` is either `zeroMat h h` or has nonzero algebra norm `det(L(x))`. -/
def isRatField (E uAlg h : PTm n) : Fm PTm n :=
  isCommRatAlg E uAlg h ⋏
    .all (matEq (regRep (Syn.shift E) (Syn.shift h) (var 0))
          (zeroMat (Syn.shift h) (Syn.shift h)) (Syn.shift h) (Syn.shift h) ⋎
      nonzero (algNorm (Syn.shift E) (Syn.shift h) (var 0)))

@[simp] theorem subst_isRatField {l : ℕ} (σ : Fin n → PTm l) (E uAlg h : PTm n) :
    Fm.subst (isRatField E uAlg h) σ =
      isRatField (Syn.subst σ E) (Syn.subst σ uAlg) (Syn.subst σ h) := by
  simp only [isRatField, Fm.subst_and, subst_isCommRatAlg, Fm.subst_all, Fm.subst_or,
    subst_matEq, subst_regRep, subst_zeroMat, subst_nonzero, subst_algNorm,
    Syn.subst_var, up_var_zero, subst_up_shift]

theorem isRatField_comm {E uAlg h : PTm n} (hF : Γ ⊢[PRAAx] isRatField E uAlg h) :
    Γ ⊢[PRAAx] isCommRatAlg E uAlg h :=
  hF.andE₁

theorem isRatField_zero_or_nonzero_regRep {E uAlg h : PTm n}
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h) (x : PTm n) :
    Γ ⊢[PRAAx] matEq (regRep E h x) (zeroMat h h) h h ⋎ nonzero (determinant (regRep E h x) h) := by
  have h1 := hF.andE₂.allE x
  simp only [Fm.subst_or, subst_matEq, subst_regRep, subst_zeroMat, subst_nonzero,
    subst_algNorm, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h1
  unfold algNorm at h1
  exact h1

theorem isRatField_zero_or_nonzero_inRegAlg {E uAlg h X : PTm n}
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h) (hX : Γ ⊢[PRAAx] inRegAlg E uAlg h X) :
    Γ ⊢[PRAAx] matEq X (zeroMat h h) h h ⋎ nonzero (determinant X h) := by
  let x := algCoords X uAlg h
  refine .orE (isRatField_zero_or_nonzero_regRep hF x) ?_ ?_
  · exact .orI₁ (matEq_trans hX.wk Prf.hyp0)
  · exact .orI₂ (nonzero_of_rationalEq Prf.hyp0 (determinant_congr_matEq X (regRep E h x) h hX.wk))

theorem isRatField_matEq_zero_of_isNonzero_zero {E uAlg h X : PTm n}
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h) (hX : Γ ⊢[PRAAx] inRegAlg E uAlg h X)
    (hz : Γ ⊢[PRAAx] isNonzero (determinant X h) ≐ zero) :
    Γ ⊢[PRAAx] matEq X (zeroMat h h) h h := by
  refine .orE (isRatField_zero_or_nonzero_inRegAlg hF hX) Prf.hyp0 ?_
  have h1 := isNonzero_one_of_nonzero (Γ := (nonzero (determinant X h) :: Γ)) Prf.hyp0
  exact .botE _ (zero_ne_one.impE (hz.wk.eqSymm.eqTrans h1))

/-! ### Bounded First-Pivot Scan `firstBlockPivot` -/

private def pivotScanBaseBody : PTm 1 := zero

private def pivotScanStepBody : PTm 3 :=
  condVal (isLt (var 1) (var 0))
    (var 1)
    (condVal (isNonzero (determinant (blk (fstT (var 2)) (var 0) zero (sndT (var 2))) (sndT (var 2))))
      (var 0) (succ (var 0)))

private def pivotScanF : PR 2 := rec2 pivotScanBaseBody pivotScanStepBody

/-- Internal primitive-recursive scan for the first invertible `(r, 0)` block with `r < k`. -/
def firstBlockPivotScan (A h k : PTm n) : PTm n := ap2 pivotScanF k (pairT A h)

ipra_subst firstBlockPivotScan [subst_ap2, subst_pairT]

/-- Least index `p ≤ rem` such that `blk A p zero h` is invertible (`p < rem`), or `p = rem` if all
blocks in column `0` are singular. -/
def firstBlockPivot (A rem h : PTm n) : PTm n := firstBlockPivotScan A h rem

ipra_subst firstBlockPivot [subst_firstBlockPivotScan]

theorem firstBlockPivotScan_congr {A A' h h' k k' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hh : Γ ⊢[PRAAx] h ≐ h') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] firstBlockPivotScan A h k ≐ firstBlockPivotScan A' h' k' := by
  ipra_congr (firstBlockPivotScan (var 0) (var 1) (var 2) : PTm 3) with [hA, hh, hk]

theorem firstBlockPivot_congr {A A' rem rem' h h' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hrem : Γ ⊢[PRAAx] rem ≐ rem') (hh : Γ ⊢[PRAAx] h ≐ h') :
    Γ ⊢[PRAAx] firstBlockPivot A rem h ≐ firstBlockPivot A' rem' h' :=
  firstBlockPivotScan_congr hA hh hrem

theorem firstBlockPivotScan_zero (A h : PTm n) :
    Γ ⊢[PRAAx] firstBlockPivotScan A h zero ≐ zero := by
  simpa only [firstBlockPivotScan, pivotScanF, pivotScanBaseBody, PTm.subst_zero] using
    rec2_zero (Γ := Γ) pivotScanBaseBody pivotScanStepBody (pairT A h)

theorem firstBlockPivotScan_succ (A h k : PTm n) :
    Γ ⊢[PRAAx] firstBlockPivotScan A h (succ k) ≐
      condVal (isLt (firstBlockPivotScan A h k) k) (firstBlockPivotScan A h k)
        (condVal (isNonzero (determinant (blk A k zero h) h)) k (succ k)) := by
  have hs := rec2_succ (Γ := Γ) pivotScanBaseBody pivotScanStepBody k (pairT A h)
  simp only [pivotScanStepBody, subst_condVal, subst_isLt, subst_isNonzero, subst_determinant,
    subst_blk, subst_fstT, subst_sndT, PTm.subst_succ, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hs
  refine hs.eqTrans ?_
  change Γ ⊢[PRAAx] condVal (isLt (firstBlockPivotScan A h k) k) (firstBlockPivotScan A h k)
      (condVal (isNonzero (determinant (blk (fstT (pairT A h)) k zero (sndT (pairT A h)))
        (sndT (pairT A h)))) k (succ k)) ≐ _
  exact condVal_congr (.eqRefl _) (.eqRefl _)
    (condVal_congr (isNonzero_congr (determinant_congr
      (blk_congr (fst_pair A h) (.eqRefl k) (.eqRefl zero) (snd_pair A h)) (snd_pair A h)))
      (.eqRefl k) (.eqRefl (succ k)))

private def pivotSpecFormula (A h m : PTm n) : Fm PTm n :=
  le (firstBlockPivotScan A h m) m ⋏
    (lt (firstBlockPivotScan A h m) m ⟶
      nonzero (determinant (blk A (firstBlockPivotScan A h m) zero h) h)) ⋏
    ((firstBlockPivotScan A h m ≐ m) ⟶
      .all (lt (var 0) (Syn.shift m) ⟶
        isNonzero (determinant (blk (Syn.shift A) (var 0) zero (Syn.shift h)) (Syn.shift h)) ≐ zero))

private def pivotSpecSyntax (A h m : PTm n) : BFm n :=
  .and (.le (firstBlockPivotScan A h m) m)
    (.and
      (.imp (.lt (firstBlockPivotScan A h m) m)
        (.le one (zabs (numeratorOf (determinant (blk A (firstBlockPivotScan A h m) zero h) h)))))
      (.imp (.eq (firstBlockPivotScan A h m) m)
        (.all m (.eq (isNonzero (determinant (blk (Syn.shift A) (var 0) zero (Syn.shift h)) (Syn.shift h))) zero))))

private theorem formula_pivotSpecSyntax (A h m : PTm n) :
    formula (pivotSpecSyntax A h m) = pivotSpecFormula A h m := rfl

private theorem firstBlockPivotScan_spec (A h k : PTm n) :
    Γ ⊢[PRAAx] pivotSpecFormula A h k := by
  let S : BFm (n + 1) := pivotSpecSyntax (Syn.shift A) (Syn.shift h) (var 0)
  have hBase : Γ ⊢[PRAAx] (formula S).subst (Syn.inst zero) := by
    have h0 : Γ ⊢[PRAAx] pivotSpecFormula A h zero := by
      have p0 := firstBlockPivotScan_zero (Γ := Γ) A h
      refine .andI (le_congr p0.eqSymm (.eqRefl zero) (le_refl zero)) (.andI (.impI ?_) (.impI (.allI (.impI ?_))))
      · exact lt_irrefl zero _ (lt_congr p0.wk (.eqRefl zero) (Prf.hyp0 : _ ⊢[PRAAx] _))
      · exact lt_irrefl zero _ (lt_of_le_of_lt (zero_le (var 0))
          (by simpa only [Syn.shift, PTm.subst_zero] using (Prf.hyp0 : _ ⊢[PRAAx] _)))
    simpa only [S, formula_pivotSpecSyntax, pivotSpecFormula, Fm.subst_and, Fm.subst_imp,
      Fm.subst_all, Fm.subst_eq, subst_le, subst_lt, subst_nonzero, subst_determinant, subst_blk,
      subst_isNonzero, subst_firstBlockPivotScan, PTm.subst_zero, Syn.subst_var,
      up_var_zero, subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift] using h0
  have hStep : (formula S :: Γ.map Fm.shift) ⊢[PRAAx] (formula S).subst (repl (succ (var 0))) := by
    let m : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let h₁ := Syn.shift h
    let Δ := pivotSpecFormula A₁ h₁ m :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] pivotSpecFormula A₁ h₁ m := by
      simpa only [Δ, S, formula_pivotSpecSyntax] using Prf.hyp0
    have ih_le : Δ ⊢[PRAAx] le (firstBlockPivotScan A₁ h₁ m) m := ih.andE₁
    have ih_nz : Δ ⊢[PRAAx] lt (firstBlockPivotScan A₁ h₁ m) m ⟶
        nonzero (determinant (blk A₁ (firstBlockPivotScan A₁ h₁ m) zero h₁) h₁) := ih.andE₂.andE₁
    have ih_all : Δ ⊢[PRAAx] (firstBlockPivotScan A₁ h₁ m ≐ m) ⟶
        .all (lt (var 0) (Syn.shift m) ⟶
          isNonzero (determinant (blk (Syn.shift A₁) (var 0) zero (Syn.shift h₁)) (Syn.shift h₁)) ≐ zero) :=
      ih.andE₂.andE₂
    let p := firstBlockPivotScan A₁ h₁ m
    let p' := firstBlockPivotScan A₁ h₁ (succ m)
    let bit := isNonzero (determinant (blk A₁ m zero h₁) h₁)
    have hpRec : Δ ⊢[PRAAx] p' ≐ condVal (isLt p m) p (condVal bit m (succ m)) :=
      firstBlockPivotScan_succ A₁ h₁ m
    have hMain : Δ ⊢[PRAAx] pivotSpecFormula A₁ h₁ (succ m) := by
      refine .orE (lt_or_eq_of_le ih_le) ?_ ?_
      · let Δ₁ := lt p m :: Δ
        have hltp : Δ₁ ⊢[PRAAx] lt p m := Prf.hyp0
        have hp'eq : Δ₁ ⊢[PRAAx] p' ≐ p :=
          hpRec.wk.eqTrans (condVal_one (isLt_of_lt hltp))
        refine .andI (le_congr hp'eq.eqSymm (.eqRefl _) (le_trans (le_of_lt hltp) (le_succ_self m)))
          (.andI (.impI ?_) (.impI ?_))
        · have hnz : (lt p' (succ m) :: Δ₁) ⊢[PRAAx] nonzero (determinant (blk A₁ p zero h₁) h₁) :=
            ih_nz.wk.wk.impE hltp.wk
          exact nonzero_of_rationalEq hnz (rationalEq_of_eq (determinant_congr
            (blk_congr (.eqRefl _) hp'eq.wk (.eqRefl zero) (.eqRefl _)) (.eqRefl _)))
        · have heq : ((p' ≐ succ m) :: Δ₁) ⊢[PRAAx] p ≐ succ m := hp'eq.wk.eqSymm.eqTrans Prf.hyp0
          exact lt_irrefl (succ m) _ (le_trans (lt_congr heq (.eqRefl m) hltp.wk) (le_succ_self m))
      · let Δ₂ := (p ≐ m) :: Δ
        have hpeq : Δ₂ ⊢[PRAAx] p ≐ m := Prf.hyp0
        have hp'mid : Δ₂ ⊢[PRAAx] p' ≐ condVal bit m (succ m) :=
          hpRec.wk.eqTrans (condVal_zero (isLt_of_le (le_congr (.eqRefl _) hpeq.eqSymm (le_refl m))))
        refine .orE (isNonzero_cases (Γ := Δ₂) (determinant (blk A₁ m zero h₁) h₁)) ?_ ?_
        · let Δ₂₀ := (bit ≐ zero) :: Δ₂
          have hbit0 : Δ₂₀ ⊢[PRAAx] bit ≐ zero := Prf.hyp0
          have hp's : Δ₂₀ ⊢[PRAAx] p' ≐ succ m := hp'mid.wk.eqTrans (condVal_zero hbit0)
          refine .andI (le_congr hp's.eqSymm (.eqRefl _) (le_refl (succ m)))
            (.andI (.impI ?_) (.impI (.allI (.impI ?_))))
          · exact lt_irrefl (succ m) _ (lt_congr hp's.wk (.eqRefl (succ m)) (Prf.hyp0 : _ ⊢[PRAAx] _))
          · let r : PTm (n + 2) := var 0
            let Δ₂₀' := lt r (Syn.shift (succ m)) :: ((p' ≐ succ m) :: Δ₂₀).map Fm.shift
            have hrlt : Δ₂₀' ⊢[PRAAx] lt r (succ (Syn.shift m)) := by
              simpa only [Δ₂₀', Syn.shift, PTm.subst_succ] using (Prf.hyp0 : Δ₂₀' ⊢[PRAAx] _)
            have hrle := Order.le_of_lt_succ hrlt
            refine .orE (lt_or_eq_of_le hrle) ?_ ?_
            · have hPrev0 : (((p' ≐ succ m) :: Δ₂₀).map Fm.shift) ⊢[PRAAx]
                  Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
                    isNonzero (determinant (blk (Syn.shift (Syn.shift A₁)) (var 0) zero (Syn.shift (Syn.shift h₁)))
                      (Syn.shift (Syn.shift h₁))) ≐ zero) := by
                simpa only [Δ₂₀, Δ₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, Fm.subst_eq, subst_isNonzero,
                  subst_determinant, subst_blk, PTm.subst_zero, Syn.subst_var, up_var_zero,
                  subst_up_shift, subst_succ_eq_shift] using (ih_all.wk.impE hpeq).wk.wk.shift
              have hInst := (hPrev0.wk.wk : (lt r (Syn.shift m) :: Δ₂₀') ⊢[PRAAx] _).allE r
              simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_isNonzero, subst_determinant,
                subst_blk, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hInst
              exact hInst.impE Prf.hyp0
            · have hbm : ((r ≐ Syn.shift m) :: Δ₂₀') ⊢[PRAAx]
                  isNonzero (determinant (blk (Syn.shift A₁) (Syn.shift m) zero (Syn.shift h₁)) (Syn.shift h₁)) ≐ zero := by
                have hb0 : (((p' ≐ succ m) :: Δ₂₀).map Fm.shift) ⊢[PRAAx]
                    isNonzero (determinant (blk (Syn.shift A₁) (Syn.shift m) zero (Syn.shift h₁)) (Syn.shift h₁)) ≐ zero := by
                  simpa only [bit, Fm.shift, Fm.subst_eq, subst_isNonzero, subst_determinant,
                    subst_blk, PTm.subst_zero, Syn.shift] using hbit0.wk.shift
                exact hb0.wk.wk
              exact (isNonzero_congr (determinant_congr
                (blk_congr (.eqRefl _) Prf.hyp0 (.eqRefl zero) (.eqRefl _)) (.eqRefl _))).eqTrans hbm
        · let Δ₂₁ := (bit ≐ one) :: Δ₂
          have hbit1 : Δ₂₁ ⊢[PRAAx] bit ≐ one := Prf.hyp0
          have hp'm : Δ₂₁ ⊢[PRAAx] p' ≐ m := hp'mid.wk.eqTrans (condVal_one hbit1)
          refine .andI (le_congr hp'm.eqSymm (.eqRefl _) (le_succ_self m)) (.andI (.impI ?_) (.impI ?_))
          · have hnz : (lt p' (succ m) :: Δ₂₁) ⊢[PRAAx] nonzero (determinant (blk A₁ m zero h₁) h₁) :=
              nonzero_of_isNonzero_one hbit1.wk
            exact nonzero_of_rationalEq hnz (rationalEq_of_eq (determinant_congr
              (blk_congr (.eqRefl _) hp'm.wk (.eqRefl zero) (.eqRefl _)) (.eqRefl _)))
          · exact lt_irrefl m _ (le_congr (.eqRefl (succ m)) (Prf.hyp0.eqSymm.eqTrans hp'm.wk) (le_refl (succ m)))
    simpa only [Δ, S, formula_pivotSpecSyntax, pivotSpecFormula, m, A₁, h₁, Fm.subst_and, Fm.subst_imp,
      Fm.subst_all, Fm.subst_eq, subst_le, subst_lt, subst_nonzero, subst_determinant, subst_blk,
      subst_isNonzero, subst_firstBlockPivotScan, PTm.subst_succ, PTm.subst_zero,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift, up_var_zero, subst_up_shift,
      up_repl_var_one] using hMain
  have hAll := Foundations.BoundedSyntaxInduction.induction_at S k hBase hStep
  simpa only [S, formula_pivotSpecSyntax, pivotSpecFormula, Fm.subst_and, Fm.subst_imp,
    Fm.subst_all, Fm.subst_eq, subst_le, subst_lt, subst_nonzero, subst_determinant, subst_blk,
    subst_isNonzero, subst_firstBlockPivotScan, PTm.subst_zero, Syn.subst_var,
    up_var_zero, subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift] using hAll

theorem firstBlockPivot_le (A rem h : PTm n) :
    Γ ⊢[PRAAx] le (firstBlockPivot A rem h) rem :=
  (firstBlockPivotScan_spec A h rem).andE₁

theorem firstBlockPivot_lt_nonzero (A rem h : PTm n)
    (hlt : Γ ⊢[PRAAx] lt (firstBlockPivot A rem h) rem) :
    Γ ⊢[PRAAx] nonzero (determinant (blk A (firstBlockPivot A rem h) zero h) h) :=
  (firstBlockPivotScan_spec A h rem).andE₂.andE₁.impE hlt

theorem firstBlockPivot_eq_all_zero (A rem h : PTm n)
    (heq : Γ ⊢[PRAAx] firstBlockPivot A rem h ≐ rem) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift rem) ⟶
      isNonzero (determinant (blk (Syn.shift A) (var 0) zero (Syn.shift h)) (Syn.shift h)) ≐ zero) :=
  (firstBlockPivotScan_spec A h rem).andE₂.andE₂.impE heq

/-! ### Commutation Characterization of `inRegAlg` -/

/-- Over a commutative rational algebra `isCommRatAlg E uAlg h`, a square `h × h` matrix `X` lies
in the regular representation `regRep E h` iff it commutes with every basis matrix `E_k` (`k < h`). -/
theorem inRegAlg_iff_comm_basis (E uAlg h X : PTm n) (hC : Γ ⊢[PRAAx] isCommRatAlg E uAlg h) :
    Γ ⊢[PRAAx] Fm.iff (inRegAlg E uAlg h X)
      (.all (lt (var 0) (Syn.shift h) ⟶
        matEq (matMul (Syn.shift X) (entry (Syn.shift E) (var 0)) (Syn.shift h) (Syn.shift h) (Syn.shift h))
          (matMul (entry (Syn.shift E) (var 0)) (Syn.shift X) (Syn.shift h) (Syn.shift h) (Syn.shift h))
          (Syn.shift h) (Syn.shift h))) := by
  refine .iffI (.impI ?_) (.impI ?_)
  · let Δ := inRegAlg E uAlg h X :: Γ
    have hX : Δ ⊢[PRAAx] matEq X (regRep E h (algCoords X uAlg h)) h h := Prf.hyp0
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let E₁ := Syn.shift E; let u₁ := Syn.shift uAlg; let h₁ := Syn.shift h; let X₁ := Syn.shift X
    let Δ' := lt k h₁ :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k h₁ := Prf.hyp0
    have hC₁ : Δ' ⊢[PRAAx] isCommRatAlg E₁ u₁ h₁ := by
      simpa only [Δ', E₁, u₁, h₁, Fm.shift, subst_isCommRatAlg, Syn.shift] using hC.wk.shift.wk
    have hX₁ : Δ' ⊢[PRAAx] matEq X₁ (regRep E₁ h₁ (algCoords X₁ u₁ h₁)) h₁ h₁ := by
      simpa only [Δ', E₁, u₁, h₁, X₁, Fm.shift, subst_inRegAlg, subst_matEq, subst_regRep,
        subst_algCoords, Syn.shift] using hX.shift.wk
    have hE : Δ' ⊢[PRAAx] matEq (entry E₁ k) (regRep E₁ h₁ (stdCol h₁ k)) h₁ h₁ :=
      matEq_symm (regRep_stdCol E₁ h₁ k hk)
    have hCom := regRep_comm E₁ u₁ h₁ (algCoords X₁ u₁ h₁) (stdCol h₁ k) hC₁
    exact matEq_trans (matMul_congr_matEq hX₁ hE)
      (matEq_trans hCom (matEq_symm (matMul_congr_matEq hE hX₁)))
  · let hCommBody : Fm PTm n := Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift X) (entry (Syn.shift E) (var 0)) (Syn.shift h) (Syn.shift h) (Syn.shift h))
        (matMul (entry (Syn.shift E) (var 0)) (Syn.shift X) (Syn.shift h) (Syn.shift h) (Syn.shift h))
        (Syn.shift h) (Syn.shift h))
    let Δ := hCommBody :: Γ
    let E₁ := Syn.shift E; let u₁ := Syn.shift uAlg; let h₁ := Syn.shift h; let X₁ := Syn.shift X
    have hC₁ : Δ ⊢[PRAAx] isCommRatAlg E uAlg h := hC.wk
    have hCol : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
        matEq (colOfMat (Syn.shift X) (var 0) (Syn.shift h))
          (colOfMat (regRep (Syn.shift E) (Syn.shift h) (algCoords (Syn.shift X) (Syn.shift uAlg) (Syn.shift h)))
            (var 0) (Syn.shift h))
          (Syn.shift h) one) := by
      refine .allI (.impI ?_)
      let k : PTm (n + 1) := var 0
      let Δ' := lt k h₁ :: Δ.map Fm.shift
      have hk : Δ' ⊢[PRAAx] lt k h₁ := Prf.hyp0
      have hC' : Δ' ⊢[PRAAx] isCommRatAlg E₁ u₁ h₁ := by
        simpa only [Δ', E₁, u₁, h₁, Fm.shift, subst_isCommRatAlg, Syn.shift] using hC₁.shift.wk
      have hCommk : Δ' ⊢[PRAAx]
          matEq (matMul X₁ (entry E₁ k) h₁ h₁ h₁) (matMul (entry E₁ k) X₁ h₁ h₁ h₁) h₁ h₁ := by
        have hs0 : Δ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₁) ⟶
            matEq (matMul (Syn.shift X₁) (entry (Syn.shift E₁) (var 0)) (Syn.shift h₁) (Syn.shift h₁) (Syn.shift h₁))
              (matMul (entry (Syn.shift E₁) (var 0)) (Syn.shift X₁) (Syn.shift h₁) (Syn.shift h₁) (Syn.shift h₁))
              (Syn.shift h₁) (Syn.shift h₁)) := by
          simpa only [Δ, hCommBody, E₁, h₁, X₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq,
            subst_matMul, subst_entry, Syn.subst_var, up_var_zero, subst_up_shift,
            subst_succ_eq_shift] using
            (Prf.hyp0 : Δ ⊢[PRAAx] hCommBody).shift
        have hs := (hs0.wk : Δ' ⊢[PRAAx] _).allE k
        simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hs
        exact hs.impE hk
      have hp1 : Δ' ⊢[PRAAx] matEq (colOfMat X₁ k h₁) (matMul X₁ (stdCol h₁ k) h₁ h₁ one) h₁ one :=
        matEq_symm (matMul_stdCol X₁ h₁ h₁ k hk)
      have hp2 : Δ' ⊢[PRAAx] matEq (matMul X₁ (stdCol h₁ k) h₁ h₁ one)
          (matMul X₁ (matMul (entry E₁ k) u₁ h₁ h₁ one) h₁ h₁ one) h₁ one :=
        matMul_congr_right X₁ h₁ h₁ one (matEq_symm (isRatAlg_rightUnit_at hC'.andE₁ hk))
      have hp3 : Δ' ⊢[PRAAx] matEq (matMul X₁ (matMul (entry E₁ k) u₁ h₁ h₁ one) h₁ h₁ one)
          (matMul (matMul (entry E₁ k) X₁ h₁ h₁ h₁) u₁ h₁ h₁ one) h₁ one :=
        matEq_trans (matEq_symm (matMul_assoc X₁ (entry E₁ k) u₁ h₁ h₁ h₁ one))
          (matMul_congr_left u₁ h₁ h₁ one hCommk)
      have hp4 : Δ' ⊢[PRAAx] matEq (matMul (matMul (entry E₁ k) X₁ h₁ h₁ h₁) u₁ h₁ h₁ one)
          (matMul (entry E₁ k) (algCoords X₁ u₁ h₁) h₁ h₁ one) h₁ one :=
        matMul_assoc (entry E₁ k) X₁ u₁ h₁ h₁ h₁ one
      let Lx := regRep E₁ h₁ (algCoords X₁ u₁ h₁)
      have hEk : Δ' ⊢[PRAAx] matEq (entry E₁ k) (regRep E₁ h₁ (stdCol h₁ k)) h₁ h₁ :=
        matEq_symm (regRep_stdCol E₁ h₁ k hk)
      have hp5 : Δ' ⊢[PRAAx] matEq (matMul (entry E₁ k) (algCoords X₁ u₁ h₁) h₁ h₁ one)
          (matMul (regRep E₁ h₁ (stdCol h₁ k)) (algCoords Lx u₁ h₁) h₁ h₁ one) h₁ one :=
        matMul_congr_matEq hEk (matEq_symm (algCoords_regRep E₁ u₁ h₁ (algCoords X₁ u₁ h₁) hC'.andE₁))
      have hp6 : Δ' ⊢[PRAAx] matEq (matMul (regRep E₁ h₁ (stdCol h₁ k)) (matMul Lx u₁ h₁ h₁ one) h₁ h₁ one)
          (matMul (matMul (regRep E₁ h₁ (stdCol h₁ k)) Lx h₁ h₁ h₁) u₁ h₁ h₁ one) h₁ one :=
        matEq_symm (matMul_assoc (regRep E₁ h₁ (stdCol h₁ k)) Lx u₁ h₁ h₁ h₁ one)
      have hp7 : Δ' ⊢[PRAAx] matEq (matMul (matMul (regRep E₁ h₁ (stdCol h₁ k)) Lx h₁ h₁ h₁) u₁ h₁ h₁ one)
          (matMul (matMul Lx (regRep E₁ h₁ (stdCol h₁ k)) h₁ h₁ h₁) u₁ h₁ h₁ one) h₁ one :=
        matMul_congr_left u₁ h₁ h₁ one (regRep_comm E₁ u₁ h₁ (stdCol h₁ k) (algCoords X₁ u₁ h₁) hC')
      have hp8 : Δ' ⊢[PRAAx] matEq (matMul (matMul Lx (regRep E₁ h₁ (stdCol h₁ k)) h₁ h₁ h₁) u₁ h₁ h₁ one)
          (matMul Lx (matMul (entry E₁ k) u₁ h₁ h₁ one) h₁ h₁ one) h₁ one :=
        matEq_trans (matMul_assoc Lx (regRep E₁ h₁ (stdCol h₁ k)) u₁ h₁ h₁ h₁ one)
          (matMul_congr_right Lx h₁ h₁ one (matMul_congr_left u₁ h₁ h₁ one (matEq_symm hEk)))
      have hp9 : Δ' ⊢[PRAAx] matEq (matMul Lx (matMul (entry E₁ k) u₁ h₁ h₁ one) h₁ h₁ one)
          (colOfMat Lx k h₁) h₁ one :=
        matEq_trans (matMul_congr_right Lx h₁ h₁ one (isRatAlg_rightUnit_at hC'.andE₁ hk))
          (matMul_stdCol Lx h₁ h₁ k hk)
      exact matEq_trans hp1 (matEq_trans hp2 (matEq_trans hp3 (matEq_trans hp4
        (matEq_trans hp5 (matEq_trans hp6 (matEq_trans hp7 (matEq_trans hp8 hp9)))))))
    refine matEq_intro X (regRep E h (algCoords X uAlg h)) h h ?_
    let E₂ := Syn.shift (Syn.shift E); let u₂ := Syn.shift (Syn.shift uAlg)
    let h₂ := Syn.shift (Syn.shift h); let X₂ := Syn.shift (Syn.shift X)
    let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
    let Δ₂ := lt j h₂ :: lt i h₂ :: Δ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ₂ ⊢[PRAAx] lt i h₂ := Prf.hyp1
    have hj : Δ₂ ⊢[PRAAx] lt j h₂ := Prf.hyp0
    have hCol2 : Δ₂ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₂) ⟶
        matEq (colOfMat (Syn.shift X₂) (var 0) (Syn.shift h₂))
          (colOfMat (regRep (Syn.shift E₂) (Syn.shift h₂) (algCoords (Syn.shift X₂) (Syn.shift u₂) (Syn.shift h₂)))
            (var 0) (Syn.shift h₂))
          (Syn.shift h₂) one) := by
      have hs := hCol.shift.shift
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_colOfMat,
        subst_regRep, subst_algCoords, subst_one, Syn.subst_var, up_var_zero, subst_up_shift] at hs
      simpa only [Δ₂, E₂, u₂, h₂, X₂, Fm.shift, List.map_map, Function.comp_apply, Syn.shift] using hs.wk.wk
    have hColj : Δ₂ ⊢[PRAAx] matEq (colOfMat X₂ j h₂)
        (colOfMat (regRep E₂ h₂ (algCoords X₂ u₂ h₂)) j h₂) h₂ one := by
      have hs := hCol2.allE j
      simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_colOfMat, subst_regRep,
        subst_algCoords, subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hs
      exact hs.impE hj
    have hL := rationalEq_of_eq (colOfMat_at (Γ := Δ₂) X₂ j h₂ i hi).eqSymm
    have hMid := matEq_at hColj hi (Order.zero_lt_of_eq_succ (.eqRefl one))
    have hR := rationalEq_of_eq (colOfMat_at (Γ := Δ₂) (regRep E₂ h₂ (algCoords X₂ u₂ h₂)) j h₂ i hi)
    simpa only [Δ₂, Δ, hCommBody, E₂, u₂, h₂, X₂, i, j, Syn.shift, subst_regRep, subst_algCoords] using
      rationalEq_trans hL (rationalEq_trans hMid hR)

/-! ## Section 1: Block-Algebra Matrices `isBlockAlgMat`, Closure Laws, and `isBlockHermitian` -/

/-- Predicate asserting that every `h × h` block `(r, c)` (`r < u, c < v`) of the `(u * h) × (v * h)`
matrix `A` belongs to the regular representation `regRep E h`. -/
def isBlockAlgMat (E uAlg u v h A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift u) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶
      inRegAlg (Syn.shift (Syn.shift E)) (Syn.shift (Syn.shift uAlg)) (Syn.shift (Syn.shift h))
        (blk (Syn.shift (Syn.shift A)) (var 1) (var 0) (Syn.shift (Syn.shift h)))))

@[simp] theorem subst_isBlockAlgMat {l : ℕ} (σ : Fin n → PTm l) (E uAlg u v h A : PTm n) :
    Fm.subst (isBlockAlgMat E uAlg u v h A) σ =
      isBlockAlgMat (Syn.subst σ E) (Syn.subst σ uAlg) (Syn.subst σ u) (Syn.subst σ v)
        (Syn.subst σ h) (Syn.subst σ A) := by
  simp only [isBlockAlgMat, Fm.subst_all, Fm.subst_imp, subst_lt, subst_inRegAlg, subst_blk,
    Syn.subst_var, up_var_zero, up2_var_one, subst_up_shift, subst_up2_shift2]

private theorem isBlockAlgMat_intro (E uAlg u v h A : PTm n)
    (hBlk : (lt (var 0) (Syn.shift (Syn.shift v)) :: lt (var 1) (Syn.shift (Syn.shift u)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      inRegAlg (Syn.shift (Syn.shift E)) (Syn.shift (Syn.shift uAlg)) (Syn.shift (Syn.shift h))
        (blk (Syn.shift (Syn.shift A)) (var 1) (var 0) (Syn.shift (Syn.shift h)))) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A :=
  forall_lt_lt u v _ hBlk

private def isBlockAlgMatSyntax (E uAlg u v h A : PTm n) : BFm n :=
  .all u (.all (Syn.shift v)
    (inRegAlgSyntax (Syn.shift (Syn.shift E)) (Syn.shift (Syn.shift uAlg)) (Syn.shift (Syn.shift h))
      (blk (Syn.shift (Syn.shift A)) (var 1) (var 0) (Syn.shift (Syn.shift h)))))

private theorem formula_isBlockAlgMatSyntax (E uAlg u v h A : PTm n) :
    formula (isBlockAlgMatSyntax E uAlg u v h A) = isBlockAlgMat E uAlg u v h A := rfl

theorem isBlockAlgMat_at {E uAlg u v h A r c : PTm n}
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A)
    (hr : Γ ⊢[PRAAx] lt r u) (hc : Γ ⊢[PRAAx] lt c v) :
    Γ ⊢[PRAAx] inRegAlg E uAlg h (blk A r c h) := by
  have h1 := hA.allE r
  simp only [isBlockAlgMat, Fm.subst_all, Fm.subst_imp, subst_lt, subst_inRegAlg, subst_blk,
    Syn.subst_var, up_var_zero, subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift,
    up_inst_var_one] at h1
  have h2 := (h1.impE hr).allE c
  simp only [Fm.subst_imp, subst_lt, subst_inRegAlg, subst_blk, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h2
  exact h2.impE hc

theorem isBlockAlgMat_congr_matEq {E uAlg u v h A B : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B (u * h) (v * h))
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h B := by
  refine isBlockAlgMat_intro E uAlg u v h B ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ (u₂ * h₂) (v₂ * h₂) := by
    simpa only [Δ, A₂, B₂, u₂, v₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, PTm.subst_mul, Syn.shift] using hAB.shift.shift.wk.wk
  exact inRegAlg_congr_matEq (blk_congr_matEq hAB₂ hr hc) (isBlockAlgMat_at hA₂ hr hc)

theorem isBlockAlgMat_congr_dims {E uAlg u u' v v' h h' A A' : PTm n}
    (hu : Γ ⊢[PRAAx] u ≐ u') (hv : Γ ⊢[PRAAx] v ≐ v')
    (hh : Γ ⊢[PRAAx] h ≐ h') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hm : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u' v' h' A' := by
  refine isBlockAlgMat_intro E uAlg u' v' h' A' ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let u'₂ := Syn.shift (Syn.shift u')
  let v₂ := Syn.shift (Syn.shift v); let v'₂ := Syn.shift (Syn.shift v')
  let h₂ := Syn.shift (Syn.shift h); let h'₂ := Syn.shift (Syn.shift h')
  let A₂ := Syn.shift (Syn.shift A); let A'₂ := Syn.shift (Syn.shift A')
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v'₂ :: lt r u'₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hu₂ : Δ ⊢[PRAAx] u₂ ≐ u'₂ := by
    simpa only [Δ, u₂, u'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hu.shift.shift.wk.wk
  have hv₂ : Δ ⊢[PRAAx] v₂ ≐ v'₂ := by
    simpa only [Δ, v₂, v'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hv.shift.shift.wk.wk
  have hh₂ : Δ ⊢[PRAAx] h₂ ≐ h'₂ := by
    simpa only [Δ, h₂, h'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hh.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] A₂ ≐ A'₂ := by
    simpa only [Δ, A₂, A'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hA.shift.shift.wk.wk
  have hm₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hm.shift.shift.wk.wk
  have hr : Δ ⊢[PRAAx] lt r u₂ := le_congr (.eqRefl (succ r)) hu₂.eqSymm (Prf.hyp1 : Δ ⊢[PRAAx] _)
  have hc : Δ ⊢[PRAAx] lt c v₂ := le_congr (.eqRefl (succ c)) hv₂.eqSymm (Prf.hyp0 : Δ ⊢[PRAAx] _)
  let s : Fin 4 → PTm (n + 2) := fun i =>
    match i.1 with | 0 => E₂ | 1 => uAlg₂ | 2 => h₂ | _ => blk A₂ r c h₂
  let t : Fin 4 → PTm (n + 2) := fun i =>
    match i.1 with | 0 => E₂ | 1 => uAlg₂ | 2 => h'₂ | _ => blk A'₂ r c h'₂
  have hs : (inRegAlg (var 0) (var 1) (var 2) (var 3) : Fm PTm 4).subst s =
      inRegAlg E₂ uAlg₂ h₂ (blk A₂ r c h₂) := by
    simp only [subst_inRegAlg, Syn.subst_var]; rfl
  have ht : (inRegAlg (var 0) (var 1) (var 2) (var 3) : Fm PTm 4).subst t =
      inRegAlg E₂ uAlg₂ h'₂ (blk A'₂ r c h'₂) := by
    simp only [subst_inRegAlg, Syn.subst_var]; rfl
  have hSub : Δ ⊢[PRAAx] (inRegAlg (var 0) (var 1) (var 2) (var 3) : Fm PTm 4).subst t :=
    Prf.eqSubst (inRegAlg (var 0) (var 1) (var 2) (var 3) : Fm PTm 4) s t
      (fun i => by
        fin_cases i
        · exact .eqRefl E₂
        · exact .eqRefl uAlg₂
        · exact hh₂
        · exact blk_congr hA₂ (.eqRefl r) (.eqRefl c) hh₂)
      (hs.symm ▸ isBlockAlgMat_at hm₂ hr hc)
  exact ht ▸ hSub

theorem isBlockAlgMat_zero (E uAlg u v h : PTm n) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (zeroMat (u * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (zeroMat (u * h) (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hMain := inRegAlg_congr_matEq (matEq_symm (blk_zeroMat u₂ v₂ h₂ r c hr hc))
    (inRegAlg_zero E₂ uAlg₂ h₂)
  simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, r, c, Syn.shift, subst_blk, subst_zeroMat,
    PTm.subst_mul] using hMain

theorem isBlockAlgMat_id (E uAlg u h : PTm n) (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u u h (identityMat (u * h)) := by
  refine isBlockAlgMat_intro E uAlg u u h (identityMat (u * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let h₂ := Syn.shift (Syn.shift h)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c u₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c u₂ := Prf.hyp0
  have hAlg₂ : Δ ⊢[PRAAx] isRatAlg E₂ uAlg₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isRatAlg, Syn.shift] using
      hAlg.shift.shift.wk.wk
  have hMain : Δ ⊢[PRAAx] inRegAlg E₂ uAlg₂ h₂ (blk (identityMat (u₂ * h₂)) r c h₂) := by
    refine .orE (eq_or_ne r c) ?_ ?_
    · exact inRegAlg_congr_matEq (matEq_symm (blk_identityMat_diag u₂ h₂ r c hr.wk Prf.hyp0))
        (inRegAlg_id E₂ uAlg₂ h₂ hAlg₂.wk)
    · exact inRegAlg_congr_matEq (matEq_symm (blk_identityMat_off u₂ h₂ r c hr.wk hc.wk Prf.hyp0))
        (inRegAlg_zero E₂ uAlg₂ h₂)
  simpa only [Δ, E₂, uAlg₂, u₂, h₂, r, c, Syn.shift, subst_blk, subst_identityMat, PTm.subst_mul] using hMain

theorem isBlockAlgMat_add {E uAlg u v h A B : PTm n}
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A)
    (hB : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (matAdd A B (u * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (matAdd A B (u * h) (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ B₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, B₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hB.shift.shift.wk.wk
  have hMain := inRegAlg_congr_matEq (matEq_symm (blk_matAdd A₂ B₂ u₂ v₂ h₂ r c hr hc))
    (inRegAlg_add (isBlockAlgMat_at hA₂ hr hc) (isBlockAlgMat_at hB₂ hr hc))
  simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, B₂, r, c, Syn.shift, subst_blk, subst_matAdd, PTm.subst_mul] using hMain

theorem isBlockAlgMat_scale (s : PTm n) {E uAlg u v h A : PTm n}
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (scaleMat s A (u * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (scaleMat s A (u * h) (v * h)) ?_
  let s₂ := Syn.shift (Syn.shift s); let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let A₂ := Syn.shift (Syn.shift A)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hMain := inRegAlg_congr_matEq (matEq_symm (blk_scaleMat s₂ A₂ u₂ v₂ h₂ r c hr hc))
    (inRegAlg_scale s₂ (isBlockAlgMat_at hA₂ hr hc))
  simpa only [Δ, s₂, E₂, uAlg₂, u₂, v₂, h₂, A₂, r, c, Syn.shift, subst_blk, subst_scaleMat,
    PTm.subst_mul] using hMain

theorem isBlockAlgMat_neg {E uAlg u v h A : PTm n}
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (matNeg A (u * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (matNeg A (u * h) (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let A₂ := Syn.shift (Syn.shift A)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hMain := inRegAlg_congr_matEq (matEq_symm (blk_matNeg A₂ u₂ v₂ h₂ r c hr hc))
    (inRegAlg_neg (isBlockAlgMat_at hA₂ hr hc))
  simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, r, c, Syn.shift, subst_blk, subst_matNeg, PTm.subst_mul] using hMain

theorem isBlockAlgMat_sub {E uAlg u v h A B : PTm n}
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A)
    (hB : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (matSub A B (u * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (matSub A B (u * h) (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ B₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, B₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hB.shift.shift.wk.wk
  have hMain := inRegAlg_congr_matEq (matEq_symm (blk_matSub A₂ B₂ u₂ v₂ h₂ r c hr hc))
    (inRegAlg_sub (isBlockAlgMat_at hA₂ hr hc) (isBlockAlgMat_at hB₂ hr hc))
  simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, B₂, r, c, Syn.shift, subst_blk, subst_matSub, PTm.subst_mul] using hMain

theorem isBlockAlgMat_matKron (M X : PTm n) (E uAlg u v h : PTm n)
    (hX : Γ ⊢[PRAAx] inRegAlg E uAlg h X) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (matKron M X u v h h) := by
  refine isBlockAlgMat_intro E uAlg u v h (matKron M X u v h h) ?_
  let M₂ := Syn.shift (Syn.shift M); let X₂ := Syn.shift (Syn.shift X)
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hX₂ : Δ ⊢[PRAAx] inRegAlg E₂ uAlg₂ h₂ X₂ := by
    simpa only [Δ, E₂, uAlg₂, h₂, X₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_inRegAlg, Syn.shift] using hX.shift.shift.wk.wk
  have hMain := inRegAlg_congr_matEq (matEq_symm (blk_matKron M₂ X₂ u₂ v₂ h₂ r c Prf.hyp1 Prf.hyp0))
    (inRegAlg_scale (cell M₂ r c) hX₂)
  simpa only [Δ, M₂, X₂, E₂, uAlg₂, u₂, v₂, h₂, r, c, Syn.shift, subst_blk, subst_matKron] using hMain

theorem isBlockAlgMat_blockSwap_left (E uAlg u v h r₀ s₀ A : PTm n)
    (hr₀ : Γ ⊢[PRAAx] lt r₀ u) (hs₀ : Γ ⊢[PRAAx] lt s₀ u)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h
      (matMul (blockSwapMat u h r₀ s₀) A (u * h) (u * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (matMul (blockSwapMat u h r₀ s₀) A (u * h) (u * h) (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let r₀₂ := Syn.shift (Syn.shift r₀); let s₀₂ := Syn.shift (Syn.shift s₀); let A₂ := Syn.shift (Syn.shift A)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hr₀₂ : Δ ⊢[PRAAx] lt r₀₂ u₂ := by
    simpa only [Δ, r₀₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hr₀.shift.shift.wk.wk
  have hs₀₂ : Δ ⊢[PRAAx] lt s₀₂ u₂ := by
    simpa only [Δ, s₀₂, u₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
      hs₀.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hlt : Δ ⊢[PRAAx] lt (swapIdx r₀₂ s₀₂ r) u₂ := swapIdx_lt r₀₂ s₀₂ r u₂ hr₀₂ hs₀₂ hr
  have hBlk := isBlockAlgMat_at hA₂ hlt hc
  have hSwap := blk_blockSwap_left A₂ u₂ v₂ h₂ r₀₂ s₀₂ r c hr₀₂ hs₀₂ hr hc
  simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, r₀₂, s₀₂, A₂, r, c, Syn.shift, subst_blk, subst_matMul,
    subst_blockSwapMat, PTm.subst_mul] using inRegAlg_congr_matEq (matEq_symm hSwap) hBlk

private def blkProdSumBaseBody : PTm 1 := zeroMat (sndT (sndT (var 0))) (sndT (sndT (var 0)))

private def blkProdSumStepBody : PTm 3 :=
  let A := fstT (fstT (var 2))
  let B := sndT (fstT (var 2))
  let rc := fstT (sndT (var 2))
  let h := sndT (sndT (var 2))
  matAdd (var 1) (matMul (blk A (fstT rc) (var 0) h) (blk B (var 0) (sndT rc) h) h h h) h h

private def blkProdSumF : PR 2 := rec2 blkProdSumBaseBody blkProdSumStepBody

private def blkProdSum (A B r c h k : PTm n) : PTm n :=
  ap2 blkProdSumF k (pairT (pairT A B) (pairT (pairT r c) h))

ipra_subst blkProdSum [subst_ap2, subst_pairT]

private theorem blkProdSum_zero (A B r c h : PTm n) :
    Γ ⊢[PRAAx] blkProdSum A B r c h zero ≐ zeroMat h h := by
  have hz := rec2_zero (Γ := Γ) blkProdSumBaseBody blkProdSumStepBody (pairT (pairT A B) (pairT (pairT r c) h))
  simp only [blkProdSumBaseBody, subst_zeroMat, subst_sndT, Syn.subst_var] at hz
  have hh := (congrSnd (snd_pair (Γ := Γ) (pairT A B) (pairT (pairT r c) h))).eqTrans (snd_pair (pairT r c) h)
  exact hz.eqTrans (zeroMat_congr hh hh)

private theorem blkProdSum_succ (A B r c h k : PTm n) :
    Γ ⊢[PRAAx] blkProdSum A B r c h (succ k) ≐
      matAdd (blkProdSum A B r c h k) (matMul (blk A r k h) (blk B k c h) h h h) h h := by
  have hs := rec2_succ (Γ := Γ) blkProdSumBaseBody blkProdSumStepBody k
    (pairT (pairT A B) (pairT (pairT r c) h))
  simp only [blkProdSumStepBody, subst_matAdd, subst_matMul, subst_blk, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hs
  have hp1 := fst_pair (Γ := Γ) (pairT A B) (pairT (pairT r c) h)
  have hp2 := snd_pair (Γ := Γ) (pairT A B) (pairT (pairT r c) h)
  have hA := (congrFst hp1).eqTrans (fst_pair A B)
  have hB := (congrSnd hp1).eqTrans (snd_pair A B)
  have hrc := (congrFst hp2).eqTrans (fst_pair (pairT r c) h)
  have hr := (congrFst hrc).eqTrans (fst_pair r c)
  have hc := (congrSnd hrc).eqTrans (snd_pair r c)
  have hh := (congrSnd hp2).eqTrans (snd_pair (pairT r c) h)
  have he : Γ ⊢[PRAAx]
      matAdd (blkProdSum A B r c h k)
        (matMul (blk (fstT (fstT (pairT (pairT A B) (pairT (pairT r c) h))))
            (fstT (fstT (sndT (pairT (pairT A B) (pairT (pairT r c) h))))) k
            (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h)))))
          (blk (sndT (fstT (pairT (pairT A B) (pairT (pairT r c) h)))) k
            (sndT (fstT (sndT (pairT (pairT A B) (pairT (pairT r c) h)))))
            (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h)))))
          (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h))))
          (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h))))
          (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h)))))
        (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h))))
        (sndT (sndT (pairT (pairT A B) (pairT (pairT r c) h)))) ≐
      matAdd (blkProdSum A B r c h k) (matMul (blk A r k h) (blk B k c h) h h h) h h := by
    ipra_congr (matAdd (var 0) (matMul (blk (var 1) (var 3) (var 5) (var 6))
      (blk (var 2) (var 5) (var 4) (var 6)) (var 6) (var 6) (var 6)) (var 6) (var 6) : PTm 7)
      with [.eqRefl _, hA, hB, hr, hc, .eqRefl k, hh]
      using [subst_matAdd, subst_matMul, subst_blk]
  exact hs.eqTrans he

theorem isBlockAlgMat_matMul {E uAlg u w v h A B : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u w h A)
    (hB : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h (matMul A B (u * h) (w * h) (v * h)) := by
  refine isBlockAlgMat_intro E uAlg u v h (matMul A B (u * h) (w * h) (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let u₂ := Syn.shift (Syn.shift u); let w₂ := Syn.shift (Syn.shift w); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r u₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hAlg₂ : Δ ⊢[PRAAx] isRatAlg E₂ uAlg₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isRatAlg, Syn.shift] using
      hAlg.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ w₂ h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, w₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ w₂ v₂ h₂ B₂ := by
    simpa only [Δ, E₂, uAlg₂, w₂, v₂, h₂, B₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hB.shift.shift.wk.wk
  let inv : BFm (n + 3) :=
    .and
      (inRegAlgSyntax (Syn.shift E₂) (Syn.shift uAlg₂) (Syn.shift h₂)
        (blkProdSum (Syn.shift A₂) (Syn.shift B₂) (Syn.shift r) (Syn.shift c) (Syn.shift h₂) (var 0)))
      (.all (Syn.shift h₂) (.all (Syn.shift (Syn.shift h₂))
        (.eq
          (embed (cell (blkProdSum (Syn.shift (Syn.shift (Syn.shift A₂))) (Syn.shift (Syn.shift (Syn.shift B₂)))
            (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift c)))
            (Syn.shift (Syn.shift (Syn.shift h₂))) (Syn.shift (Syn.shift (var 0)))) (var 1) (var 0)))
          (sum blkMulBody (Syn.shift (Syn.shift (var 0)))
            (blkMulData (Syn.shift (Syn.shift (Syn.shift A₂))) (Syn.shift (Syn.shift (Syn.shift B₂)))
              (Syn.shift (Syn.shift (Syn.shift r))) (Syn.shift (Syn.shift (Syn.shift c)))
              (Syn.shift (Syn.shift (Syn.shift h₂))) (var 1) (var 0))))))
  have hBase : Δ ⊢[PRAAx] (formula inv).subst (Syn.inst zero) := by
    have h0 : Δ ⊢[PRAAx]
        inRegAlg E₂ uAlg₂ h₂ (blkProdSum A₂ B₂ r c h₂ zero) ⋏
        Fm.all (lt (var 0) (Syn.shift h₂) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift h₂)) ⟶
          embed (cell (blkProdSum (Syn.shift (Syn.shift A₂)) (Syn.shift (Syn.shift B₂))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift h₂)) zero) (var 1) (var 0)) ≐
          sum blkMulBody zero
            (blkMulData (Syn.shift (Syn.shift A₂)) (Syn.shift (Syn.shift B₂))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift h₂)) (var 1) (var 0)))) := by
      refine .andI (inRegAlg_congr_matEq (matEq_of_eq (blkProdSum_zero A₂ B₂ r c h₂).eqSymm) (inRegAlg_zero E₂ uAlg₂ h₂)) ?_
      refine forall_lt_lt h₂ h₂ _ ?_
      let A₄ := Syn.shift (Syn.shift A₂); let B₄ := Syn.shift (Syn.shift B₂)
      let r₄ := Syn.shift (Syn.shift r); let c₄ := Syn.shift (Syn.shift c); let h₄ := Syn.shift (Syn.shift h₂)
      let i : PTm (n + 4) := var 1; let j : PTm (n + 4) := var 0
      let Δ₄ := lt j h₄ :: lt i h₄ :: Δ.map (Fm.shift ∘ Fm.shift)
      have hzMat : Δ₄ ⊢[PRAAx] cell (blkProdSum A₄ B₄ r₄ c₄ h₄ zero) i j ≐ scalarZero :=
        (cell_congr (blkProdSum_zero A₄ B₄ r₄ c₄ h₄) (.eqRefl i) (.eqRefl j)).eqTrans
          (zeroMat_at h₄ h₄ i j Prf.hyp1 Prf.hyp0)
      have hSum0 := GaussianRationalFiniteSum.sum_zero (Γ := Δ₄) blkMulBody (blkMulData A₄ B₄ r₄ c₄ h₄ i j)
      exact ((embed_congr hzMat).eqTrans embed_zero).eqTrans hSum0.eqSymm
    simpa only [inv, formula, formula_inRegAlgSyntax, Fm.subst_and, Fm.subst_all, Fm.subst_imp,
      Fm.subst_eq, subst_inRegAlg, subst_blkProdSum, subst_blkMulData, subst_embed, subst_cell,
      subst_sum, subst_lt, PTm.subst_zero, Syn.subst_var, up_var_zero, up2_var_one,
      subst_up_shift, subst_up2_shift2, shift_zero, Syn.inst_zero, Syn.subst_inst_shift,
      up_inst_var_one] using h0
  have hStep : (lt (var 0) (Syn.shift w₂) :: formula inv :: Δ.map Fm.shift) ⊢[PRAAx]
      (formula inv).subst (repl (succ (var 0))) := by
    let k : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let uAlg₃ := Syn.shift uAlg₂; let u₃ := Syn.shift u₂
    let w₃ := Syn.shift w₂; let v₃ := Syn.shift v₂; let h₃ := Syn.shift h₂
    let A₃ := Syn.shift A₂; let B₃ := Syn.shift B₂; let r₃ := Syn.shift r; let c₃ := Syn.shift c
    let Δ' := lt k w₃ :: formula inv :: Δ.map Fm.shift
    have hk : Δ' ⊢[PRAAx] lt k w₃ := Prf.hyp0
    have hr₃ : Δ' ⊢[PRAAx] lt r₃ u₃ := (Order.shift_lt hr).wk.wk
    have hc₃ : Δ' ⊢[PRAAx] lt c₃ v₃ := (Order.shift_lt hc).wk.wk
    have hAlg₃ : Δ' ⊢[PRAAx] isRatAlg E₃ uAlg₃ h₃ := by
      simpa only [Δ', E₃, uAlg₃, h₃, Fm.shift, subst_isRatAlg, Syn.shift] using hAlg₂.shift.wk.wk
    have hA₃ : Δ' ⊢[PRAAx] isBlockAlgMat E₃ uAlg₃ u₃ w₃ h₃ A₃ := by
      simpa only [Δ', E₃, uAlg₃, u₃, w₃, h₃, A₃, Fm.shift, subst_isBlockAlgMat, Syn.shift] using
        hA₂.shift.wk.wk
    have hB₃ : Δ' ⊢[PRAAx] isBlockAlgMat E₃ uAlg₃ w₃ v₃ h₃ B₃ := by
      simpa only [Δ', E₃, uAlg₃, w₃, v₃, h₃, B₃, Fm.shift, subst_isBlockAlgMat, Syn.shift] using
        hB₂.shift.wk.wk
    have hIH : Δ' ⊢[PRAAx]
        inRegAlg E₃ uAlg₃ h₃ (blkProdSum A₃ B₃ r₃ c₃ h₃ k) ⋏
        Fm.all (lt (var 0) (Syn.shift h₃) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift h₃)) ⟶
          embed (cell (blkProdSum (Syn.shift (Syn.shift A₃)) (Syn.shift (Syn.shift B₃))
            (Syn.shift (Syn.shift r₃)) (Syn.shift (Syn.shift c₃)) (Syn.shift (Syn.shift h₃)) (Syn.shift (Syn.shift k)))
            (var 1) (var 0)) ≐
          sum blkMulBody (Syn.shift (Syn.shift k))
            (blkMulData (Syn.shift (Syn.shift A₃)) (Syn.shift (Syn.shift B₃))
              (Syn.shift (Syn.shift r₃)) (Syn.shift (Syn.shift c₃)) (Syn.shift (Syn.shift h₃)) (var 1) (var 0)))) := by
      simpa only [Δ', inv, formula, formula_inRegAlgSyntax, E₃, uAlg₃, h₃, A₃, B₃, r₃, c₃, k] using Prf.hyp1
    have hRegStep : Δ' ⊢[PRAAx] inRegAlg E₃ uAlg₃ h₃ (blkProdSum A₃ B₃ r₃ c₃ h₃ (succ k)) :=
      inRegAlg_congr_matEq (matEq_of_eq (blkProdSum_succ A₃ B₃ r₃ c₃ h₃ k).eqSymm)
        (inRegAlg_add hIH.andE₁ (inRegAlg_mul hAlg₃ (isBlockAlgMat_at hA₃ hr₃ hk) (isBlockAlgMat_at hB₃ hk hc₃)))
    have hSumStep : Δ' ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₃) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift h₃)) ⟶
        embed (cell (blkProdSum (Syn.shift (Syn.shift A₃)) (Syn.shift (Syn.shift B₃))
          (Syn.shift (Syn.shift r₃)) (Syn.shift (Syn.shift c₃)) (Syn.shift (Syn.shift h₃))
          (succ (Syn.shift (Syn.shift k)))) (var 1) (var 0)) ≐
        sum blkMulBody (succ (Syn.shift (Syn.shift k)))
          (blkMulData (Syn.shift (Syn.shift A₃)) (Syn.shift (Syn.shift B₃))
            (Syn.shift (Syn.shift r₃)) (Syn.shift (Syn.shift c₃)) (Syn.shift (Syn.shift h₃)) (var 1) (var 0)))) := by
      refine forall_lt_lt h₃ h₃ _ ?_
      let A₅ := Syn.shift (Syn.shift A₃); let B₅ := Syn.shift (Syn.shift B₃)
      let r₅ := Syn.shift (Syn.shift r₃); let c₅ := Syn.shift (Syn.shift c₃)
      let h₅ := Syn.shift (Syn.shift h₃); let k₅ := Syn.shift (Syn.shift k)
      let i : PTm (n + 5) := var 1; let j : PTm (n + 5) := var 0
      let Δ₅ := lt j h₅ :: lt i h₅ :: Δ'.map (Fm.shift ∘ Fm.shift)
      have hi : Δ₅ ⊢[PRAAx] lt i h₅ := Prf.hyp1
      have hj : Δ₅ ⊢[PRAAx] lt j h₅ := Prf.hyp0
      have hIH_ij : Δ₅ ⊢[PRAAx]
          embed (cell (blkProdSum A₅ B₅ r₅ c₅ h₅ k₅) i j) ≐
          sum blkMulBody k₅ (blkMulData A₅ B₅ r₅ c₅ h₅ i j) := by
        have hs1 : Δ₅ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₅) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift h₅)) ⟶
            embed (cell (blkProdSum (Syn.shift (Syn.shift A₅)) (Syn.shift (Syn.shift B₅))
              (Syn.shift (Syn.shift r₅)) (Syn.shift (Syn.shift c₅)) (Syn.shift (Syn.shift h₅)) (Syn.shift (Syn.shift k₅)))
              (var 1) (var 0)) ≐
            sum blkMulBody (Syn.shift (Syn.shift k₅))
              (blkMulData (Syn.shift (Syn.shift A₅)) (Syn.shift (Syn.shift B₅))
                (Syn.shift (Syn.shift r₅)) (Syn.shift (Syn.shift c₅)) (Syn.shift (Syn.shift h₅)) (var 1) (var 0)))) := by
          simpa only [Δ₅, A₅, B₅, r₅, c₅, h₅, k₅, Fm.shift, List.map_map, Function.comp_apply,
            Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_cell,
            subst_blkProdSum, subst_sum, subst_blkMulData, Syn.subst_var, up_var_zero, up2_var_one,
            subst_up_shift, subst_up2_shift2, subst_succ_eq_shift] using hIH.andE₂.shift.shift.wk.wk
        have h1 := hs1.allE i
        simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_cell,
          subst_blkProdSum, subst_sum, subst_blkMulData, Syn.subst_var, up_var_zero, subst_up_shift,
          Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at h1
        have h2 := (h1.impE hi).allE j
        simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_cell, subst_blkProdSum,
          subst_sum, subst_blkMulData, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
        exact h2.impE hj
      have hRec := (cell_congr (blkProdSum_succ A₅ B₅ r₅ c₅ h₅ k₅) (.eqRefl i) (.eqRefl j)).eqTrans
        (matAdd_at (blkProdSum A₅ B₅ r₅ c₅ h₅ k₅) (matMul (blk A₅ r₅ k₅ h₅) (blk B₅ k₅ c₅ h₅) h₅ h₅ h₅) h₅ h₅ i j hi hj)
      have hEmb := (embed_congr hRec).eqTrans (embed_add _ _)
      have hTerm := (blkMulBody_at (Γ := Δ₅) A₅ B₅ r₅ c₅ h₅ i j k₅).eqSymm
      have hS := GaussianRationalFiniteSum.sum_succ (Γ := Δ₅) blkMulBody k₅ (blkMulData A₅ B₅ r₅ c₅ h₅ i j)
      exact hEmb.eqTrans ((qadd_congr hIH_ij hTerm).eqTrans hS.eqSymm)
    simpa only [Δ', inv, formula, formula_inRegAlgSyntax, E₃, uAlg₃, h₃, A₃, B₃, r₃, c₃, k,
      Fm.subst_and, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_inRegAlg, subst_blkProdSum,
      subst_blkMulData, subst_embed, subst_cell, subst_sum, subst_lt, PTm.subst_succ,
      Syn.subst_var, up_var_zero, up2_var_one, subst_up_shift, subst_up2_shift2, shift_succ,
      Syn.repl_zero, subst_repl_shift, up_repl_var_one] using .andI hRegStep hSumStep
  have hInvW := binduct_upto w₂ inv hBase hStep
  have hInvW' : Δ ⊢[PRAAx]
      inRegAlg E₂ uAlg₂ h₂ (blkProdSum A₂ B₂ r c h₂ w₂) ⋏
      Fm.all (lt (var 0) (Syn.shift h₂) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift h₂)) ⟶
        embed (cell (blkProdSum (Syn.shift (Syn.shift A₂)) (Syn.shift (Syn.shift B₂))
          (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift h₂)) (Syn.shift (Syn.shift w₂)))
          (var 1) (var 0)) ≐
        sum blkMulBody (Syn.shift (Syn.shift w₂))
          (blkMulData (Syn.shift (Syn.shift A₂)) (Syn.shift (Syn.shift B₂))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift h₂)) (var 1) (var 0)))) := by
    simpa only [inv, formula, formula_inRegAlgSyntax, Fm.subst_and, Fm.subst_all, Fm.subst_imp,
      Fm.subst_eq, subst_inRegAlg, subst_blkProdSum, subst_blkMulData, subst_embed, subst_cell,
      subst_sum, subst_lt, Syn.subst_var, up_var_zero, up2_var_one, subst_up_shift,
      subst_up2_shift2, Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] using hInvW
  have hBlkEq : Δ ⊢[PRAAx] matEq (blkProdSum A₂ B₂ r c h₂ w₂)
      (blk (matMul A₂ B₂ (u₂ * h₂) (w₂ * h₂) (v₂ * h₂)) r c h₂) h₂ h₂ := by
    refine matEq_intro _ _ h₂ h₂ ?_
    let A₄ := Syn.shift (Syn.shift A₂); let B₄ := Syn.shift (Syn.shift B₂)
    let u₄ := Syn.shift (Syn.shift u₂); let w₄ := Syn.shift (Syn.shift w₂); let v₄ := Syn.shift (Syn.shift v₂)
    let h₄ := Syn.shift (Syn.shift h₂); let r₄ := Syn.shift (Syn.shift r); let c₄ := Syn.shift (Syn.shift c)
    let i : PTm (n + 4) := var 1; let j : PTm (n + 4) := var 0
    let Δ₄ := lt j h₄ :: lt i h₄ :: Δ.map (Fm.shift ∘ Fm.shift)
    have hr₄ : Δ₄ ⊢[PRAAx] lt r₄ u₄ := by
      simpa only [Δ₄, r₄, u₄, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hr.shift.shift.wk.wk
    have hc₄ : Δ₄ ⊢[PRAAx] lt c₄ v₄ := by
      simpa only [Δ₄, c₄, v₄, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hc.shift.shift.wk.wk
    have hi : Δ₄ ⊢[PRAAx] lt i h₄ := Prf.hyp1
    have hj : Δ₄ ⊢[PRAAx] lt j h₄ := Prf.hyp0
    have hL : Δ₄ ⊢[PRAAx] embed (cell (blkProdSum A₄ B₄ r₄ c₄ h₄ w₄) i j) ≐
        sum blkMulBody w₄ (blkMulData A₄ B₄ r₄ c₄ h₄ i j) := by
      have hs : Δ₄ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₄) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift h₄)) ⟶
          embed (cell (blkProdSum (Syn.shift (Syn.shift A₄)) (Syn.shift (Syn.shift B₄))
            (Syn.shift (Syn.shift r₄)) (Syn.shift (Syn.shift c₄)) (Syn.shift (Syn.shift h₄)) (Syn.shift (Syn.shift w₄)))
            (var 1) (var 0)) ≐
          sum blkMulBody (Syn.shift (Syn.shift w₄))
            (blkMulData (Syn.shift (Syn.shift A₄)) (Syn.shift (Syn.shift B₄))
              (Syn.shift (Syn.shift r₄)) (Syn.shift (Syn.shift c₄)) (Syn.shift (Syn.shift h₄)) (var 1) (var 0)))) := by
        simpa only [Δ₄, A₄, B₄, r₄, c₄, h₄, w₄, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_cell,
          subst_blkProdSum, subst_sum, subst_blkMulData, Syn.subst_var, up_var_zero, up2_var_one,
          subst_up_shift, subst_up2_shift2, subst_succ_eq_shift] using hInvW'.andE₂.shift.shift.wk.wk
      have h1 := hs.allE i
      simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_cell,
        subst_blkProdSum, subst_sum, subst_blkMulData, Syn.subst_var, up_var_zero, subst_up_shift,
        Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at h1
      have h2 := (h1.impE hi).allE j
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_embed, subst_cell, subst_blkProdSum,
        subst_sum, subst_blkMulData, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
      exact h2.impE hj
    have hR := blk_matMul_cell A₄ B₄ u₄ w₄ v₄ h₄ r₄ c₄ i j hr₄ hc₄ hi hj
    simpa only [Δ₄, A₄, B₄, u₄, w₄, v₄, h₄, r₄, c₄, i, j, Syn.shift, subst_blkProdSum,
      subst_blk, subst_matMul, PTm.subst_mul] using
      (embed_eq_iff (Γ := Δ₄) _ _).iffMp (hL.eqTrans hR.eqSymm)
  simpa only [Δ, E₂, uAlg₂, u₂, w₂, v₂, h₂, A₂, B₂, r, c, Syn.shift, subst_blk, subst_matMul,
    PTm.subst_mul] using inRegAlg_congr_matEq hBlkEq hInvW'.andE₁

theorem isBlockAlgMat_blockSchur {E uAlg v h A : PTm n}
    (hAlg : Γ ⊢[PRAAx] isRatAlg E uAlg h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg (succ v) (succ v) h A)
    (hP : Γ ⊢[PRAAx] nonzero (determinant (blk A zero zero h) h)) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h (blockSchur A h (v * h)) := by
  refine isBlockAlgMat_intro E uAlg v v h (blockSchur A h (v * h)) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h); let A₂ := Syn.shift (Syn.shift A)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r v₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hAlg₂ : Δ ⊢[PRAAx] isRatAlg E₂ uAlg₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_isRatAlg, Syn.shift] using
      hAlg.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ (succ v₂) (succ v₂) h₂ A₂ := by
    simpa only [Δ, E₂, uAlg₂, v₂, h₂, A₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, PTm.subst_succ, Syn.shift] using hA.shift.shift.wk.wk
  have hP₂ : Δ ⊢[PRAAx] nonzero (determinant (blk A₂ zero zero h₂) h₂) := by
    simpa only [Δ, A₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_nonzero,
      subst_determinant, subst_blk, PTm.subst_zero, Syn.shift] using hP.shift.shift.wk.wk
  have h0lt : Δ ⊢[PRAAx] lt zero (succ v₂) := zero_lt_succ v₂
  have h11 := isBlockAlgMat_at hA₂ h0lt h0lt
  have h22 := isBlockAlgMat_at hA₂ (Order.succ_le_succ hr) (Order.succ_le_succ hc)
  have h21 := isBlockAlgMat_at hA₂ (Order.succ_le_succ hr) h0lt
  have h12 := isBlockAlgMat_at hA₂ h0lt (Order.succ_le_succ hc)
  have hIn : Δ ⊢[PRAAx] inRegAlg E₂ uAlg₂ h₂
      (matSub (blk A₂ (succ r) (succ c) h₂)
        (matMul (matMul (blk A₂ (succ r) zero h₂) (ratInv (blk A₂ zero zero h₂) h₂) h₂ h₂ h₂)
          (blk A₂ zero (succ c) h₂) h₂ h₂ h₂) h₂ h₂) :=
    inRegAlg_sub h22 (inRegAlg_mul hAlg₂ (inRegAlg_mul hAlg₂ h21 (inRegAlg_ratInv hAlg₂ h11 hP₂)) h12)
  have hBlk := blk_blockSchur A₂ v₂ h₂ r c hr hc
  simpa only [Δ, E₂, uAlg₂, v₂, h₂, A₂, r, c, Syn.shift, subst_blk, subst_blockSchur,
    PTm.subst_mul] using inRegAlg_congr_matEq (matEq_symm hBlk) hIn

/-- Over a commutative rational algebra, an `(u * h) × (v * h)` matrix `A` is a block-algebra matrix
iff `A` intertwines `(I_v ⊗ E_k)` and `(I_u ⊗ E_k)` for every basis matrix `E_k` (`k < h`). -/
theorem isBlockAlgMat_iff_comm_blockBasis (E uAlg u v h A : PTm n)
    (hC : Γ ⊢[PRAAx] isCommRatAlg E uAlg h) :
    Γ ⊢[PRAAx] Fm.iff (isBlockAlgMat E uAlg u v h A)
      (.all (lt (var 0) (Syn.shift h) ⟶
        matEq
          (matMul (Syn.shift A) (blockMetric (entry (Syn.shift E) (var 0)) (Syn.shift v) (Syn.shift h))
            (Syn.shift u * Syn.shift h) (Syn.shift v * Syn.shift h) (Syn.shift v * Syn.shift h))
          (matMul (blockMetric (entry (Syn.shift E) (var 0)) (Syn.shift u) (Syn.shift h)) (Syn.shift A)
            (Syn.shift u * Syn.shift h) (Syn.shift u * Syn.shift h) (Syn.shift v * Syn.shift h))
          (Syn.shift u * Syn.shift h) (Syn.shift v * Syn.shift h))) := by
  refine .iffI (.impI ?_) (.impI ?_)
  · let Δ := isBlockAlgMat E uAlg u v h A :: Γ
    have hA : Δ ⊢[PRAAx] isBlockAlgMat E uAlg u v h A := Prf.hyp0
    refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let E₁ := Syn.shift E; let uAlg₁ := Syn.shift uAlg
    let u₁ := Syn.shift u; let v₁ := Syn.shift v; let h₁ := Syn.shift h; let A₁ := Syn.shift A
    let Δ₁ := lt k h₁ :: Δ.map Fm.shift
    have hk : Δ₁ ⊢[PRAAx] lt k h₁ := Prf.hyp0
    have hC₁ : Δ₁ ⊢[PRAAx] isCommRatAlg E₁ uAlg₁ h₁ := by
      simpa only [Δ₁, E₁, uAlg₁, h₁, Fm.shift, subst_isCommRatAlg, Syn.shift] using hC.wk.shift.wk
    have hA₁ : Δ₁ ⊢[PRAAx] isBlockAlgMat E₁ uAlg₁ u₁ v₁ h₁ A₁ := by
      simpa only [Δ₁, E₁, uAlg₁, u₁, v₁, h₁, A₁, Fm.shift, subst_isBlockAlgMat, Syn.shift] using hA.shift.wk
    refine matEq_of_blk _ _ u₁ v₁ h₁ (forall_lt_lt u₁ v₁ _ ?_)
    let E₃ := Syn.shift (Syn.shift E₁); let uAlg₃ := Syn.shift (Syn.shift uAlg₁)
    let u₃ := Syn.shift (Syn.shift u₁); let v₃ := Syn.shift (Syn.shift v₁)
    let h₃ := Syn.shift (Syn.shift h₁); let A₃ := Syn.shift (Syn.shift A₁); let k₃ := Syn.shift (Syn.shift k)
    let r : PTm (n + 3) := var 1; let c : PTm (n + 3) := var 0
    let Δ₃ := lt c v₃ :: lt r u₃ :: Δ₁.map (Fm.shift ∘ Fm.shift)
    have hr : Δ₃ ⊢[PRAAx] lt r u₃ := Prf.hyp1
    have hc : Δ₃ ⊢[PRAAx] lt c v₃ := Prf.hyp0
    have hk₃ : Δ₃ ⊢[PRAAx] lt k₃ h₃ := by
      simpa only [Δ₃, k₃, h₃, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hk.shift.shift.wk.wk
    have hC₃ : Δ₃ ⊢[PRAAx] isCommRatAlg E₃ uAlg₃ h₃ := by
      simpa only [Δ₃, E₃, uAlg₃, h₃, Fm.shift, List.map_map, Function.comp_apply, subst_isCommRatAlg,
        Syn.shift] using hC₁.shift.shift.wk.wk
    have hA₃ : Δ₃ ⊢[PRAAx] isBlockAlgMat E₃ uAlg₃ u₃ v₃ h₃ A₃ := by
      simpa only [Δ₃, E₃, uAlg₃, u₃, v₃, h₃, A₃, Fm.shift, List.map_map, Function.comp_apply,
        subst_isBlockAlgMat, Syn.shift] using hA₁.shift.shift.wk.wk
    have hComAll := (inRegAlg_iff_comm_basis E₃ uAlg₃ h₃ (blk A₃ r c h₃) hC₃).iffMp
      (isBlockAlgMat_at hA₃ hr hc)
    have hComk : Δ₃ ⊢[PRAAx]
        matEq (matMul (blk A₃ r c h₃) (entry E₃ k₃) h₃ h₃ h₃)
          (matMul (entry E₃ k₃) (blk A₃ r c h₃) h₃ h₃ h₃) h₃ h₃ := by
      have hi := hComAll.allE k₃
      simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_entry,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hi
      exact hi.impE hk₃
    have hMain := matEq_trans (blk_mul_blockMetric_right A₃ (entry E₃ k₃) u₃ v₃ h₃ r c hr hc)
      (matEq_trans hComk (matEq_symm (blk_mul_blockMetric_left (entry E₃ k₃) A₃ u₃ v₃ h₃ r c hr hc)))
    simpa only [Δ₃, Δ₁, Δ, E₃, u₃, v₃, h₃, A₃, k₃, E₁, u₁, v₁, h₁, A₁, k, r, c, Syn.shift,
      subst_blk, subst_matMul, subst_blockMetric, subst_entry, PTm.subst_mul] using hMain
  · let hBasisBody : Fm PTm n := Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq
        (matMul (Syn.shift A) (blockMetric (entry (Syn.shift E) (var 0)) (Syn.shift v) (Syn.shift h))
          (Syn.shift u * Syn.shift h) (Syn.shift v * Syn.shift h) (Syn.shift v * Syn.shift h))
        (matMul (blockMetric (entry (Syn.shift E) (var 0)) (Syn.shift u) (Syn.shift h)) (Syn.shift A)
          (Syn.shift u * Syn.shift h) (Syn.shift u * Syn.shift h) (Syn.shift v * Syn.shift h))
        (Syn.shift u * Syn.shift h) (Syn.shift v * Syn.shift h))
    let Δ := hBasisBody :: Γ
    refine isBlockAlgMat_intro E uAlg u v h A ?_
    let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
    let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v)
    let h₂ := Syn.shift (Syn.shift h); let A₂ := Syn.shift (Syn.shift A)
    let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
    let Δ₂ := lt c v₂ :: lt r u₂ :: Δ.map (Fm.shift ∘ Fm.shift)
    have hr : Δ₂ ⊢[PRAAx] lt r u₂ := Prf.hyp1
    have hc : Δ₂ ⊢[PRAAx] lt c v₂ := Prf.hyp0
    have hC₂ : Δ₂ ⊢[PRAAx] isCommRatAlg E₂ uAlg₂ h₂ := by
      simpa only [Δ₂, E₂, uAlg₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_isCommRatAlg, Syn.shift] using hC.wk.shift.shift.wk.wk
    refine (inRegAlg_iff_comm_basis E₂ uAlg₂ h₂ (blk A₂ r c h₂) hC₂).iffMpr (.allI (.impI ?_))
    let k : PTm (n + 3) := var 0
    let E₃ := Syn.shift E₂; let u₃ := Syn.shift u₂; let v₃ := Syn.shift v₂; let h₃ := Syn.shift h₂
    let A₃ := Syn.shift A₂; let r₃ := Syn.shift r; let c₃ := Syn.shift c
    let Δ₃ := lt k h₃ :: Δ₂.map Fm.shift
    have hk : Δ₃ ⊢[PRAAx] lt k h₃ := Prf.hyp0
    have hr₃ : Δ₃ ⊢[PRAAx] lt r₃ u₃ := (Order.shift_lt hr).wk
    have hc₃ : Δ₃ ⊢[PRAAx] lt c₃ v₃ := (Order.shift_lt hc).wk
    have hBasis₃ : Δ₃ ⊢[PRAAx]
        matEq (matMul A₃ (blockMetric (entry E₃ k) v₃ h₃) (u₃ * h₃) (v₃ * h₃) (v₃ * h₃))
          (matMul (blockMetric (entry E₃ k) u₃ h₃) A₃ (u₃ * h₃) (u₃ * h₃) (v₃ * h₃))
          (u₃ * h₃) (v₃ * h₃) := by
      have hs : Δ₃ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₃) ⟶
          matEq
            (matMul (Syn.shift A₃) (blockMetric (entry (Syn.shift E₃) (var 0)) (Syn.shift v₃) (Syn.shift h₃))
              (Syn.shift u₃ * Syn.shift h₃) (Syn.shift v₃ * Syn.shift h₃) (Syn.shift v₃ * Syn.shift h₃))
            (matMul (blockMetric (entry (Syn.shift E₃) (var 0)) (Syn.shift u₃) (Syn.shift h₃)) (Syn.shift A₃)
              (Syn.shift u₃ * Syn.shift h₃) (Syn.shift u₃ * Syn.shift h₃) (Syn.shift v₃ * Syn.shift h₃))
            (Syn.shift u₃ * Syn.shift h₃) (Syn.shift v₃ * Syn.shift h₃)) := by
        simpa only [Δ₃, Δ₂, hBasisBody, E₃, u₃, v₃, h₃, A₃, E₂, u₂, v₂, h₂, A₂,
          Fm.shift, List.map_map, Fm.subst_all, Fm.subst_imp,
          subst_lt, subst_matEq, subst_matMul, subst_blockMetric, subst_entry, PTm.subst_mul,
          Syn.subst_var, up_var_zero, subst_up_shift, subst_succ_eq_shift] using
          ((Prf.hyp0 : Δ ⊢[PRAAx] hBasisBody).shift.shift.wk.wk.shift.wk :
            (lt k h₃ :: (lt c v₂ :: lt r u₂ :: (Δ.map Fm.shift).map Fm.shift).map Fm.shift) ⊢[PRAAx] _)
      have hInst := hs.allE k
      simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_blockMetric,
        subst_entry, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hInst
      exact hInst.impE hk
    have hBlk := blk_congr_matEq hBasis₃ hr₃ hc₃
    have hMain := matEq_trans (matEq_symm (blk_mul_blockMetric_right A₃ (entry E₃ k) u₃ v₃ h₃ r₃ c₃ hr₃ hc₃))
      (matEq_trans hBlk (blk_mul_blockMetric_left (entry E₃ k) A₃ u₃ v₃ h₃ r₃ c₃ hr₃ hc₃))
    simpa only [Δ₃, A₃, E₃, h₃, r₃, c₃, k, Syn.shift, subst_matMul, subst_blk, subst_entry] using hMain

theorem isBlockAlgMat_ratInv {E uAlg v h A : PTm n}
    (hC : Γ ⊢[PRAAx] isCommRatAlg E uAlg h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h A)
    (hDet : Γ ⊢[PRAAx] nonzero (determinant A (v * h))) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h (ratInv A (v * h)) := by
  have hComAll := (isBlockAlgMat_iff_comm_blockBasis E uAlg v v h A hC).iffMp hA
  refine (isBlockAlgMat_iff_comm_blockBasis E uAlg v v h (ratInv A (v * h)) hC).iffMpr (.allI (.impI ?_))
  let k : PTm (n + 1) := var 0
  let E₁ := Syn.shift E; let v₁ := Syn.shift v; let h₁ := Syn.shift h; let A₁ := Syn.shift A
  let Δ := lt k h₁ :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k h₁ := Prf.hyp0
  have hDet₁ : Δ ⊢[PRAAx] nonzero (determinant A₁ (v₁ * h₁)) := by
    simpa only [Δ, A₁, v₁, h₁, Fm.shift, subst_nonzero, subst_determinant, PTm.subst_mul,
      Syn.shift] using hDet.shift.wk
  have hComA : Δ ⊢[PRAAx]
      matEq (matMul A₁ (blockMetric (entry E₁ k) v₁ h₁) (v₁ * h₁) (v₁ * h₁) (v₁ * h₁))
        (matMul (blockMetric (entry E₁ k) v₁ h₁) A₁ (v₁ * h₁) (v₁ * h₁) (v₁ * h₁))
        (v₁ * h₁) (v₁ * h₁) := by
    have hs0 : Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h₁) ⟶
        matEq (matMul (Syn.shift A₁) (blockMetric (entry (Syn.shift E₁) (var 0)) (Syn.shift v₁) (Syn.shift h₁))
            (Syn.shift v₁ * Syn.shift h₁) (Syn.shift v₁ * Syn.shift h₁) (Syn.shift v₁ * Syn.shift h₁))
          (matMul (blockMetric (entry (Syn.shift E₁) (var 0)) (Syn.shift v₁) (Syn.shift h₁)) (Syn.shift A₁)
            (Syn.shift v₁ * Syn.shift h₁) (Syn.shift v₁ * Syn.shift h₁) (Syn.shift v₁ * Syn.shift h₁))
          (Syn.shift v₁ * Syn.shift h₁) (Syn.shift v₁ * Syn.shift h₁)) := by
      simpa only [E₁, v₁, h₁, A₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq,
        subst_matMul, subst_blockMetric, subst_entry, PTm.subst_mul, Syn.subst_var,
        up_var_zero, subst_up_shift, subst_succ_eq_shift] using hComAll.shift
    have hs := (hs0.wk : Δ ⊢[PRAAx] _).allE k
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_matMul, subst_blockMetric, subst_entry,
      PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hs
    exact hs.impE hk
  let Mk := blockMetric (entry E₁ k) v₁ h₁
  let Ainv := ratInv A₁ (v₁ * h₁)
  let m := v₁ * h₁
  have hL := ratInv_mul_left A₁ m hDet₁
  have hR := ratInv_mul_right A₁ m hDet₁
  have p6 := matEq_symm (matMul_id_right (Γ := Δ) (matMul Ainv Mk m m m) m m)
  have p7 := matMul_congr_right (Γ := Δ) (matMul Ainv Mk m m m) m m m (matEq_symm hR)
  have p8 := matEq_symm (matMul_assoc (Γ := Δ) (matMul Ainv Mk m m m) A₁ Ainv m m m m)
  have p9 := matMul_congr_left (Γ := Δ) Ainv m m m (matMul_assoc Ainv Mk A₁ m m m m)
  have p10 := matMul_congr_left (Γ := Δ) Ainv m m m (matMul_congr_right Ainv m m m (matEq_symm hComA))
  have p11 := matMul_congr_left (Γ := Δ) Ainv m m m (matEq_symm (matMul_assoc Ainv A₁ Mk m m m m))
  have p12 := matMul_congr_left (Γ := Δ) Ainv m m m (matEq_trans (matMul_congr_left Mk m m m hL) (matMul_id_left Mk m m))
  have hMain := matEq_trans p6 (matEq_trans p7 (matEq_trans p8 (matEq_trans p9 (matEq_trans p10 (matEq_trans p11 p12)))))
  simpa only [Δ, Ainv, Mk, m, E₁, v₁, h₁, A₁, k, Syn.shift, subst_ratInv, PTm.subst_mul] using hMain

theorem isBlockAlgMat_starAdjoint {E uAlg C u v h B : PTm n}
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hB : Γ ⊢[PRAAx] isBlockAlgMat E uAlg u v h B) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v u h (starAdjoint (basisTraceGram E C h) B u v h) := by
  refine isBlockAlgMat_intro E uAlg v u h (starAdjoint (basisTraceGram E C h) B u v h) ?_
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg); let C₂ := Syn.shift (Syn.shift C)
  let u₂ := Syn.shift (Syn.shift u); let v₂ := Syn.shift (Syn.shift v); let h₂ := Syn.shift (Syn.shift h)
  let B₂ := Syn.shift (Syn.shift B)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c u₂ :: lt r v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r v₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c u₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ uAlg₂ C₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isStarAlg, Syn.shift] using hS.shift.shift.wk.wk
  have hT₂ : Δ ⊢[PRAAx] nonzero (determinant (basisTraceGram E₂ C₂ h₂) h₂) := by
    simpa only [Δ, E₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_nonzero,
      subst_determinant, subst_basisTraceGram, Syn.shift] using hT.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ u₂ v₂ h₂ B₂ := by
    simpa only [Δ, E₂, uAlg₂, u₂, v₂, h₂, B₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hB.shift.shift.wk.wk
  let T₀ := basisTraceGram E₂ C₂ h₂
  let x := algCoords (blk B₂ c r h₂) uAlg₂ h₂
  have hBlkEq := isBlockAlgMat_at hB₂ hc hr
  have hStarBlk := blk_starAdjoint_regRep E₂ uAlg₂ C₂ T₀ B₂ u₂ v₂ h₂ r c x hS₂
    (matEq_refl T₀ h₂ h₂) hT₂ hr hc hBlkEq
  have hMain := inRegAlg_congr_matEq (matEq_symm hStarBlk)
    (inRegAlg_regRep E₂ uAlg₂ h₂ (algStar C₂ h₂ x) hS₂.andE₁.andE₁)
  simpa only [Δ, T₀, E₂, uAlg₂, C₂, u₂, v₂, h₂, B₂, r, c, Syn.shift, subst_blk,
    subst_starAdjoint, subst_basisTraceGram] using hMain

/-! ### Block `∗`-Hermitian Matrices and `K`-Linearity of `metricProjector` -/

/-- Block `∗`-Hermitian predicate for a `(v * h) × (v * h)` matrix `G`: every `h × h` block belongs
to `regRep E h`, and `G_{r, c} = (G_{c, r})*`. -/
def isBlockHermitian (E uAlg C v h G : PTm n) : Fm PTm n :=
  isBlockAlgMat E uAlg v v h G ⋏
    .all (lt (var 0) (Syn.shift v) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶
        matEq (blk (Syn.shift (Syn.shift G)) (var 1) (var 0) (Syn.shift (Syn.shift h)))
          (regRep (Syn.shift (Syn.shift E)) (Syn.shift (Syn.shift h))
            (algStar (Syn.shift (Syn.shift C)) (Syn.shift (Syn.shift h))
              (algCoords (blk (Syn.shift (Syn.shift G)) (var 0) (var 1) (Syn.shift (Syn.shift h)))
                (Syn.shift (Syn.shift uAlg)) (Syn.shift (Syn.shift h)))))
          (Syn.shift (Syn.shift h)) (Syn.shift (Syn.shift h))))

@[simp] theorem subst_isBlockHermitian {l : ℕ} (σ : Fin n → PTm l) (E uAlg C v h G : PTm n) :
    Fm.subst (isBlockHermitian E uAlg C v h G) σ =
      isBlockHermitian (Syn.subst σ E) (Syn.subst σ uAlg) (Syn.subst σ C) (Syn.subst σ v)
        (Syn.subst σ h) (Syn.subst σ G) := by
  simp only [isBlockHermitian, Fm.subst_and, subst_isBlockAlgMat, Fm.subst_all, Fm.subst_imp,
    subst_lt, subst_matEq, subst_blk, subst_regRep, subst_algStar, subst_algCoords,
    Syn.subst_var, up_var_zero, up2_var_one, subst_up_shift, subst_up2_shift2]

theorem traceForm_symmetric_of_blockHermitian (E uAlg C v h G : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hH : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G) :
    Γ ⊢[PRAAx] symmetric (traceForm (basisTraceGram E C h) G v h) (v * h) := by
  refine traceForm_symmetric_of_hermitian (basisTraceGram E C h) G v h
    (basisTraceGram_symmetric E uAlg C h hS) (forall_lt_lt v v _ ?_)
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let C₂ := Syn.shift (Syn.shift C); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let G₂ := Syn.shift (Syn.shift G)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r v₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ uAlg₂ C₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isStarAlg, Syn.shift] using hS.shift.shift.wk.wk
  have hH₂ : Δ ⊢[PRAAx] isBlockHermitian E₂ uAlg₂ C₂ v₂ h₂ G₂ := by
    simpa only [Δ, E₂, uAlg₂, C₂, v₂, h₂, G₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockHermitian, Syn.shift] using hH.shift.shift.wk.wk
  let T₀ := basisTraceGram E₂ C₂ h₂
  let x := algCoords (blk G₂ c r h₂) uAlg₂ h₂
  have hGcr : Δ ⊢[PRAAx] matEq (blk G₂ c r h₂) (regRep E₂ h₂ x) h₂ h₂ :=
    isBlockAlgMat_at hH₂.andE₁ hc hr
  have hGrc : Δ ⊢[PRAAx] matEq (blk G₂ r c h₂) (regRep E₂ h₂ (algStar C₂ h₂ x)) h₂ h₂ := by
    have h1 := hH₂.andE₂.allE r
    simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_regRep,
      subst_algStar, subst_algCoords, Syn.subst_var, up_var_zero, subst_up_shift,
      Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at h1
    have h2 := (h1.impE hr).allE c
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_regRep, subst_algStar,
      subst_algCoords, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
    exact h2.impE hc
  have hAdj := basisTraceGram_adjoint_regRep E₂ uAlg₂ C₂ h₂ x hS₂
  have hL := matMul_congr_right (Γ := Δ) T₀ h₂ h₂ h₂ hGrc
  have hR := matMul_congr_left (Γ := Δ) T₀ h₂ h₂ h₂ (transpose_congr_matEq (Γ := Δ) (matEq_symm hGcr))
  simpa only [Δ, T₀, E₂, C₂, v₂, h₂, G₂, r, c, Syn.shift, subst_basisTraceGram] using
    matEq_trans hL (matEq_trans (matEq_symm hAdj) hR)

theorem starAdjoint_self_of_blockHermitian (E uAlg C v h G : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hH : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G) :
    Γ ⊢[PRAAx] matEq (starAdjoint (basisTraceGram E C h) G v v h) G (v * h) (v * h) := by
  refine matEq_of_blk _ _ v v h (forall_lt_lt v v _ ?_)
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let C₂ := Syn.shift (Syn.shift C); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let G₂ := Syn.shift (Syn.shift G)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r v₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ uAlg₂ C₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isStarAlg, Syn.shift] using hS.shift.shift.wk.wk
  have hT₂ : Δ ⊢[PRAAx] nonzero (determinant (basisTraceGram E₂ C₂ h₂) h₂) := by
    simpa only [Δ, E₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_nonzero,
      subst_determinant, subst_basisTraceGram, Syn.shift] using hT.shift.shift.wk.wk
  have hH₂ : Δ ⊢[PRAAx] isBlockHermitian E₂ uAlg₂ C₂ v₂ h₂ G₂ := by
    simpa only [Δ, E₂, uAlg₂, C₂, v₂, h₂, G₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockHermitian, Syn.shift] using hH.shift.shift.wk.wk
  let T₀ := basisTraceGram E₂ C₂ h₂
  let x := algCoords (blk G₂ c r h₂) uAlg₂ h₂
  have hGcr : Δ ⊢[PRAAx] matEq (blk G₂ c r h₂) (regRep E₂ h₂ x) h₂ h₂ :=
    isBlockAlgMat_at hH₂.andE₁ hc hr
  have hGrc : Δ ⊢[PRAAx] matEq (blk G₂ r c h₂) (regRep E₂ h₂ (algStar C₂ h₂ x)) h₂ h₂ := by
    have h1 := hH₂.andE₂.allE r
    simp only [Fm.subst_all, Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_regRep,
      subst_algStar, subst_algCoords, Syn.subst_var, up_var_zero, subst_up_shift,
      Syn.inst_zero, Syn.subst_inst_shift, up_inst_var_one] at h1
    have h2 := (h1.impE hr).allE c
    simp only [Fm.subst_imp, subst_lt, subst_matEq, subst_blk, subst_regRep, subst_algStar,
      subst_algCoords, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h2
    exact h2.impE hc
  have hAdj := blk_starAdjoint_regRep E₂ uAlg₂ C₂ T₀ G₂ v₂ v₂ h₂ r c x hS₂ (matEq_refl T₀ h₂ h₂) hT₂ hr hc hGcr
  simpa only [Δ, T₀, E₂, C₂, v₂, h₂, G₂, r, c, Syn.shift, subst_blk, subst_starAdjoint,
    subst_basisTraceGram] using matEq_trans hAdj (matEq_symm hGrc)

theorem isBlockHermitian_of_starAdjoint_self (E uAlg C v h G : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G)
    (hSelf : Γ ⊢[PRAAx] matEq (starAdjoint (basisTraceGram E C h) G v v h) G (v * h) (v * h)) :
    Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G := by
  refine .andI hG (forall_lt_lt v v _ ?_)
  let E₂ := Syn.shift (Syn.shift E); let uAlg₂ := Syn.shift (Syn.shift uAlg)
  let C₂ := Syn.shift (Syn.shift C); let v₂ := Syn.shift (Syn.shift v)
  let h₂ := Syn.shift (Syn.shift h); let G₂ := Syn.shift (Syn.shift G)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := lt c v₂ :: lt r v₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r v₂ := Prf.hyp1
  have hc : Δ ⊢[PRAAx] lt c v₂ := Prf.hyp0
  have hS₂ : Δ ⊢[PRAAx] isStarAlg E₂ uAlg₂ C₂ h₂ := by
    simpa only [Δ, E₂, uAlg₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isStarAlg, Syn.shift] using hS.shift.shift.wk.wk
  have hT₂ : Δ ⊢[PRAAx] nonzero (determinant (basisTraceGram E₂ C₂ h₂) h₂) := by
    simpa only [Δ, E₂, C₂, h₂, Fm.shift, List.map_map, Function.comp_apply, subst_nonzero,
      subst_determinant, subst_basisTraceGram, Syn.shift] using hT.shift.shift.wk.wk
  have hG₂ : Δ ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ v₂ v₂ h₂ G₂ := by
    simpa only [Δ, E₂, uAlg₂, v₂, h₂, G₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_isBlockAlgMat, Syn.shift] using hG.shift.shift.wk.wk
  have hSelf₂ : Δ ⊢[PRAAx] matEq (starAdjoint (basisTraceGram E₂ C₂ h₂) G₂ v₂ v₂ h₂) G₂ (v₂ * h₂) (v₂ * h₂) := by
    simpa only [Δ, E₂, C₂, v₂, h₂, G₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, subst_starAdjoint, subst_basisTraceGram, PTm.subst_mul, Syn.shift] using
      hSelf.shift.shift.wk.wk
  let T₀ := basisTraceGram E₂ C₂ h₂
  let x := algCoords (blk G₂ c r h₂) uAlg₂ h₂
  have hAdj := blk_starAdjoint_regRep E₂ uAlg₂ C₂ T₀ G₂ v₂ v₂ h₂ r c x hS₂
    (matEq_refl T₀ h₂ h₂) hT₂ hr hc (isBlockAlgMat_at hG₂ hc hr)
  exact matEq_trans (matEq_symm (blk_congr_matEq hSelf₂ hr hc)) hAdj

theorem isBlockHermitian_pullback (E uAlg C v w h G Y : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G)
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h Y) :
    Γ ⊢[PRAAx] isBlockHermitian E uAlg C w h
      (matMul (starAdjoint (basisTraceGram E C h) Y v w h)
        (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) := by
  let T₀ := basisTraceGram E C h
  let S := matMul (starAdjoint T₀ Y v w h) (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)
  have hSAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w w h S :=
    isBlockAlgMat_matMul hS.andE₁.andE₁
      (isBlockAlgMat_starAdjoint hS hT hY)
      (isBlockAlgMat_matMul hS.andE₁.andE₁ hG.andE₁ hY)
  have hPull := traceForm_pullback_starAdjoint T₀ G Y v w h hT
  have hSymL : Γ ⊢[PRAAx] symmetric (metricGram (traceForm T₀ G v h) Y (v * h) (w * h)) (w * h) :=
    metricGram_symmetric (traceForm T₀ G v h) Y (v * h) (w * h)
      (traceForm_symmetric_of_blockHermitian E uAlg C v h G hS hG)
  have hSymMat : Γ ⊢[PRAAx] matEq (transpose (traceForm T₀ S w h) (w * h) (w * h))
      (traceForm T₀ S w h) (w * h) (w * h) :=
    matEq_trans (transpose_congr_matEq (matEq_symm hPull))
      (matEq_trans (symmetric_to_matEq_transpose hSymL) hPull)
  have hTsym : Γ ⊢[PRAAx] matEq (transpose T₀ h h) T₀ h h :=
    symmetric_to_matEq_transpose (basisTraceGram_symmetric E uAlg C h hS)
  have hBMsym : Γ ⊢[PRAAx] matEq (transpose (blockMetric T₀ w h) (w * h) (w * h))
      (blockMetric T₀ w h) (w * h) (w * h) :=
    matEq_trans (transpose_matKron (identityMat w) T₀ w w h h)
      (matKron_congr_matEq (transpose_identityMat w) hTsym)
  have hTS : Γ ⊢[PRAAx] matEq (matMul (transpose S (w * h) (w * h)) (blockMetric T₀ w h) (w * h) (w * h) (w * h))
      (matMul (blockMetric T₀ w h) S (w * h) (w * h) (w * h)) (w * h) (w * h) := by
    have p1 := matMul_congr_right (transpose S (w * h) (w * h)) (w * h) (w * h) (w * h) (matEq_symm hBMsym)
    have p2 := matEq_symm (transpose_matMul (Γ := Γ) (blockMetric T₀ w h) S (w * h) (w * h) (w * h))
    exact matEq_trans p1 (matEq_trans p2 hSymMat)
  have hKronId : Γ ⊢[PRAAx] matEq
      (matMul (matKron (identityMat w) (ratInv T₀ h) w w h h) (blockMetric T₀ w h) (w * h) (w * h) (w * h))
      (identityMat (w * h)) (w * h) (w * h) :=
    matEq_trans (matMul_matKron (identityMat w) (ratInv T₀ h) (identityMat w) T₀ w w w h h h)
      (matEq_trans (matKron_congr_matEq (matMul_id_left (identityMat w) w w) (ratInv_mul_left T₀ h hT))
        (matKron_id w h))
  have hSelf : Γ ⊢[PRAAx] matEq (starAdjoint T₀ S w w h) S (w * h) (w * h) := by
    unfold starAdjoint
    have p1 := matMul_congr_right (matKron (identityMat w) (ratInv T₀ h) w w h h) (w * h) (w * h) (w * h) hTS
    have p2 := matEq_symm (matMul_assoc (Γ := Γ) (matKron (identityMat w) (ratInv T₀ h) w w h h)
      (blockMetric T₀ w h) S (w * h) (w * h) (w * h) (w * h))
    exact matEq_trans p1 (matEq_trans p2
      (matEq_trans (matMul_congr_left S (w * h) (w * h) (w * h) hKronId) (matMul_id_left S (w * h) (w * h))))
  exact isBlockHermitian_of_starAdjoint_self E uAlg C w h S hS hT hSAlg hSelf

/-- `K`-linearity of the trace-form orthogonal projector onto `col(Y)`:
`P_{H₀(G), Y} = Y (Y* G Y)⁻¹ Y* G`, independent of the trace metric `T`. -/
theorem metricProjector_traceForm_eq_starAdjoint (T G Y v w h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hS : Γ ⊢[PRAAx] nonzero (determinant
      (matMul (starAdjoint T Y v w h) (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) (w * h))) :
    Γ ⊢[PRAAx] matEq (metricProjector (traceForm T G v h) Y (v * h) (w * h))
      (matMul (matMul Y
          (ratInv (matMul (starAdjoint T Y v w h) (matMul G Y (v * h) (v * h) (w * h))
            (w * h) (v * h) (w * h)) (w * h)) (v * h) (w * h) (w * h))
        (matMul (starAdjoint T Y v w h) G (w * h) (v * h) (v * h)) (v * h) (w * h) (v * h))
      (v * h) (v * h) := by
  let S := matMul (starAdjoint T Y v w h) (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)
  let K := metricGram (traceForm T G v h) Y (v * h) (w * h)
  have hPull : Γ ⊢[PRAAx] matEq K (matMul (blockMetric T w h) S (w * h) (w * h) (w * h)) (w * h) (w * h) :=
    traceForm_pullback_starAdjoint T G Y v w h hT
  have hBMnz : Γ ⊢[PRAAx] nonzero (determinant (blockMetric T w h) (w * h)) :=
    nonzero_of_rationalEq (nonzero_power w hT) (determinant_blockMetric T w h)
  have hKinv1 := ratInv_congr_matEq hPull (nonzero_of_rationalEq
    (nonzero_multiply hBMnz hS)
    (rationalEq_trans (determinant_congr_matEq _ _ (w * h) hPull)
      (determinant_matMul (blockMetric T w h) S (w * h))))
  have hKinv2 := ratInv_matMul (blockMetric T w h) S (w * h) hBMnz hS
  have hIdNZ : Γ ⊢[PRAAx] nonzero (determinant (identityMat w) w) :=
    nonzero_of_rationalEq scalar_one_nonzero (determinant_identityMat w)
  have hIdInv : Γ ⊢[PRAAx] matEq (ratInv (identityMat w) w) (identityMat w) w w :=
    RationalLocalExceptional.matInv_unique (identityMat w) (ratInv (identityMat w) w) (identityMat w) w
      (ratInv_mul_left (identityMat w) w hIdNZ) (matMul_id_left (identityMat w) w w)
  have hBMInv : Γ ⊢[PRAAx] matEq (ratInv (blockMetric T w h) (w * h))
      (matKron (identityMat w) (ratInv T h) w w h h) (w * h) (w * h) :=
    matEq_trans (ratInv_matKron (identityMat w) T w h hIdNZ hT)
      (matKron_congr_matEq hIdInv (matEq_refl (ratInv T h) h h))
  have hKinv : Γ ⊢[PRAAx] matEq (ratInv K (w * h))
      (matMul (ratInv S (w * h)) (matKron (identityMat w) (ratInv T h) w w h h) (w * h) (w * h) (w * h))
      (w * h) (w * h) :=
    matEq_trans hKinv1 (matEq_trans hKinv2
      (matMul_congr_right (ratInv S (w * h)) (w * h) (w * h) (w * h) hBMInv))
  unfold metricProjector traceForm
  let Tinvw := matKron (identityMat w) (ratInv T h) w w h h
  let Yt := transpose Y (v * h) (w * h)
  let TG := matMul (blockMetric T v h) G (v * h) (v * h) (v * h)
  have p1 := matMul_congr_left (Γ := Γ) TG (v * h) (v * h) (v * h)
    (matMul_congr_left Yt (v * h) (w * h) (v * h) (matMul_congr_right Y (v * h) (w * h) (w * h) hKinv))
  have p2 := matMul_congr_left (Γ := Γ) TG (v * h) (v * h) (v * h)
    (matMul_congr_left Yt (v * h) (w * h) (v * h)
      (matEq_symm (matMul_assoc Y (ratInv S (w * h)) Tinvw (v * h) (w * h) (w * h) (w * h))))
  have p3 := matMul_congr_left (Γ := Γ) TG (v * h) (v * h) (v * h)
    (matMul_assoc (matMul Y (ratInv S (w * h)) (v * h) (w * h) (w * h)) Tinvw Yt (v * h) (w * h) (w * h) (v * h))
  have p4 := matEq_symm (matMul_assoc (Γ := Γ)
    (matMul (matMul Y (ratInv S (w * h)) (v * h) (w * h) (w * h)) (matMul Tinvw Yt (w * h) (w * h) (v * h))
      (v * h) (w * h) (v * h))
    (blockMetric T v h) G (v * h) (v * h) (v * h) (v * h))
  have p5 := matMul_congr_left (Γ := Γ) G (v * h) (v * h) (v * h)
    (matMul_assoc (matMul Y (ratInv S (w * h)) (v * h) (w * h) (w * h)) (matMul Tinvw Yt (w * h) (w * h) (v * h))
      (blockMetric T v h) (v * h) (w * h) (v * h) (v * h))
  have p6 := matMul_assoc (Γ := Γ) (matMul Y (ratInv S (w * h)) (v * h) (w * h) (w * h))
    (matMul (matMul Tinvw Yt (w * h) (w * h) (v * h)) (blockMetric T v h) (w * h) (v * h) (v * h)) G
    (v * h) (w * h) (v * h) (v * h)
  have hMid : Γ ⊢[PRAAx] matEq
      (matMul (matMul Tinvw Yt (w * h) (w * h) (v * h)) (blockMetric T v h) (w * h) (v * h) (v * h))
      (starAdjoint T Y v w h) (w * h) (v * h) := by
    unfold starAdjoint
    exact matMul_assoc Tinvw Yt (blockMetric T v h) (w * h) (w * h) (v * h) (v * h)
  have p7 := matMul_congr_right (Γ := Γ) (matMul Y (ratInv S (w * h)) (v * h) (w * h) (w * h))
    (v * h) (w * h) (v * h) (matMul_congr_left G (w * h) (v * h) (v * h) hMid)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 (matEq_trans p5 (matEq_trans p6 p7)))))

theorem isBlockAlgMat_metricProjector_traceForm (E uAlg C G Y v w h : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G)
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h Y)
    (hDetS : Γ ⊢[PRAAx] nonzero (determinant
      (matMul (starAdjoint (basisTraceGram E C h) Y v w h)
        (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) (w * h))) :
    Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h
      (metricProjector (traceForm (basisTraceGram E C h) G v h) Y (v * h) (w * h)) := by
  let T₀ := basisTraceGram E C h
  let S := matMul (starAdjoint T₀ Y v w h) (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)
  have hAlg := hS.andE₁.andE₁
  have hSAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg w w h S :=
    isBlockAlgMat_matMul hAlg (isBlockAlgMat_starAdjoint hS hT hY) (isBlockAlgMat_matMul hAlg hG hY)
  have hSinv := isBlockAlgMat_ratInv hS.andE₁ hSAlg hDetS
  have hAdj := isBlockAlgMat_starAdjoint hS hT hY
  have hProd := isBlockAlgMat_matMul hAlg (isBlockAlgMat_matMul hAlg hY hSinv)
    (isBlockAlgMat_matMul hAlg hAdj hG)
  exact isBlockAlgMat_congr_matEq
    (matEq_symm (metricProjector_traceForm_eq_starAdjoint T₀ G Y v w h hT hDetS)) hProd

/-! ## Section 2: Iterated Block Schur Elimination (`blockAlgDet`) and `det_Q(A) = N(det_K A)` -/

/-- One step of block Gaussian/Schur elimination for a `v × v` block matrix at stage `k`. -/
def blockElimStep (k st v h : PTm n) : PTm n :=
  let curA := fstT st
  let accDet := sndT st
  let rem := monus v k
  let rem' := monus v (succ k)
  let p := firstBlockPivot curA rem h
  let swapped := matMul (blockSwapMat rem h zero p) curA (rem * h) (rem * h) (rem * h)
  let pivBlk := blk curA p zero h
  let nextA := blockSchur swapped h (rem' * h)
  let signedP := condVal (isEq p zero) pivBlk (matNeg pivBlk h h)
  let nextAcc := matMul accDet signedP h h h
  condVal (isLt p rem) (pairT nextA nextAcc) (pairT (zeroMat (rem' * h) (rem' * h)) (zeroMat h h))

ipra_subst blockElimStep
  [subst_condVal, subst_isLt, subst_pairT, subst_zeroMat, subst_matMul, subst_isEq, subst_matNeg,
    subst_blockSchur, subst_blk, subst_blockSwapMat, subst_firstBlockPivot, subst_fstT, subst_sndT,
    PTm.subst_monus, PTm.subst_succ, PTm.subst_mul, PTm.subst_zero]

private def blockElimBaseBody : PTm 1 :=
  pairT (fstT (var 0)) (identityMat (sndT (sndT (var 0))))

private def blockElimStepBody : PTm 3 :=
  blockElimStep (var 0) (var 1) (fstT (sndT (var 2))) (sndT (sndT (var 2)))

private def blockElimF : PR 2 := rec2 blockElimBaseBody blockElimStepBody

/-- State `(curA, accDet)` after `k` steps of block Schur elimination. -/
def blockElimState (A v h k : PTm n) : PTm n := ap2 blockElimF k (pairT A (pairT v h))

/-- Remaining `((v - k) * h) × ((v - k) * h)` Schur-complement matrix after `k` steps. -/
def blockElimMat (A v h k : PTm n) : PTm n := fstT (blockElimState A v h k)

/-- Accumulated `h × h` determinant matrix in `regRep E h` after `k` steps. -/
def blockElimAcc (A v h k : PTm n) : PTm n := sndT (blockElimState A v h k)

/-- Algebra determinant matrix `blockElimAcc A v h v` in `regRep E h` for a `(v * h) × (v * h)`
block-algebra matrix `A`. -/
def blockAlgDet (A v h : PTm n) : PTm n := blockElimAcc A v h v

/-- Coordinate vector `algCoords (blockAlgDet A v h) uAlg h : h × 1` of the algebra determinant
`det_K(A) ∈ K`. -/
def blockAlgDetCoords (uAlg A v h : PTm n) : PTm n := algCoords (blockAlgDet A v h) uAlg h

ipra_subst blockElimState [subst_ap2, subst_pairT]
ipra_subst blockElimMat [subst_fstT, subst_blockElimState]
ipra_subst blockElimAcc [subst_sndT, subst_blockElimState]
ipra_subst blockAlgDet [subst_blockElimAcc]
ipra_subst blockAlgDetCoords [subst_algCoords, subst_blockAlgDet]

theorem blockElimState_zero (A v h : PTm n) :
    Γ ⊢[PRAAx] blockElimState A v h zero ≐ pairT A (identityMat h) := by
  have hz := rec2_zero (Γ := Γ) blockElimBaseBody blockElimStepBody (pairT A (pairT v h))
  simp only [blockElimBaseBody, subst_pairT, subst_fstT, subst_identityMat, subst_sndT,
    Syn.subst_var] at hz
  have h1 := fst_pair (Γ := Γ) A (pairT v h)
  have h2 := (congrSnd (snd_pair (Γ := Γ) A (pairT v h))).eqTrans (snd_pair v h)
  have hR : Γ ⊢[PRAAx] pairT (fstT (pairT A (pairT v h)))
      (identityMat (sndT (sndT (pairT A (pairT v h))))) ≐ pairT A (identityMat h) := by
    ipra_congr (pairT (var 0) (identityMat (var 1)) : PTm 2) with [h1, h2]
      using [subst_pairT, subst_identityMat]
  exact hz.eqTrans hR

theorem blockElimState_succ (A v h k : PTm n) :
    Γ ⊢[PRAAx] blockElimState A v h (succ k) ≐
      blockElimStep k (blockElimState A v h k) v h := by
  have hs := rec2_succ (Γ := Γ) blockElimBaseBody blockElimStepBody k (pairT A (pairT v h))
  simp only [blockElimStepBody, subst_blockElimStep, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hs
  have hp2 := snd_pair (Γ := Γ) A (pairT v h)
  have hv := (congrFst hp2).eqTrans (fst_pair v h)
  have hh := (congrSnd hp2).eqTrans (snd_pair v h)
  have he : Γ ⊢[PRAAx] blockElimStep k (blockElimState A v h k)
      (fstT (sndT (pairT A (pairT v h)))) (sndT (sndT (pairT A (pairT v h)))) ≐
      blockElimStep k (blockElimState A v h k) v h := by
    ipra_congr (blockElimStep (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl k, .eqRefl (blockElimState A v h k), hv, hh] using [subst_blockElimStep]
  exact hs.eqTrans he

theorem blockElimMat_zero (A v h : PTm n) :
    Γ ⊢[PRAAx] blockElimMat A v h zero ≐ A :=
  (congrFst (blockElimState_zero A v h)).eqTrans (fst_pair A (identityMat h))

theorem blockElimAcc_zero (A v h : PTm n) :
    Γ ⊢[PRAAx] blockElimAcc A v h zero ≐ identityMat h :=
  (congrSnd (blockElimState_zero A v h)).eqTrans (snd_pair A (identityMat h))

private theorem blockElimStep_congr {k k' st st' v v' h h' : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') (hst : Γ ⊢[PRAAx] st ≐ st')
    (hv : Γ ⊢[PRAAx] v ≐ v') (hh : Γ ⊢[PRAAx] h ≐ h') :
    Γ ⊢[PRAAx] blockElimStep k st v h ≐ blockElimStep k' st' v' h' := by
  ipra_congr (blockElimStep (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hk, hst, hv, hh] using [subst_blockElimStep]

private def blockElimInvFormula (E uAlg A v h k : PTm n) : Fm PTm n :=
  inRegAlg E uAlg h (blockElimAcc A v h k) ⋏
  isBlockAlgMat E uAlg (monus v k) (monus v k) h (blockElimMat A v h k) ⋏
  rationalEq (determinant A (v * h))
    (multiply (determinant (blockElimAcc A v h k) h)
      (determinant (blockElimMat A v h k) (monus v k * h)))

private def blockElimInvSyntax (E uAlg A v h k : PTm n) : BFm n :=
  .and (inRegAlgSyntax E uAlg h (blockElimAcc A v h k))
    (.and (isBlockAlgMatSyntax E uAlg (monus v k) (monus v k) h (blockElimMat A v h k))
      (rationalEqSyntax (determinant A (v * h))
        (multiply (determinant (blockElimAcc A v h k) h)
          (determinant (blockElimMat A v h k) (monus v k * h)))))

private theorem formula_blockElimInvSyntax (E uAlg A v h k : PTm n) :
    formula (blockElimInvSyntax E uAlg A v h k) = blockElimInvFormula E uAlg A v h k := rfl

private theorem blockElimState_inv (E uAlg A v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h A) :
    Γ ⊢[PRAAx] blockElimInvFormula E uAlg A v h v := by
  let invS : BFm (n + 1) :=
    blockElimInvSyntax (Syn.shift E) (Syn.shift uAlg) (Syn.shift A) (Syn.shift v) (Syn.shift h) (var 0)
  have hBase : Γ ⊢[PRAAx] (formula invS).subst (Syn.inst zero) := by
    have h0 : Γ ⊢[PRAAx] blockElimInvFormula E uAlg A v h zero := by
      have hm0 : Γ ⊢[PRAAx] monus v zero ≐ v := monus_zero v
      have hMat0 := blockElimMat_zero (Γ := Γ) A v h
      have hAcc0 := blockElimAcc_zero (Γ := Γ) A v h
      have h1 := inRegAlg_congr_matEq (matEq_of_eq hAcc0.eqSymm) (inRegAlg_id E uAlg h hF.andE₁.andE₁)
      have h2 := isBlockAlgMat_congr_dims hm0.eqSymm hm0.eqSymm (.eqRefl h) hMat0.eqSymm hA
      have hDetAcc : Γ ⊢[PRAAx] rationalEq (determinant (blockElimAcc A v h zero) h) scalarOne :=
        rationalEq_trans (rationalEq_of_eq (determinant_congr hAcc0 (.eqRefl h)))
          (determinant_identityMat h)
      have hDetMat : Γ ⊢[PRAAx] determinant (blockElimMat A v h zero) (monus v zero * h) ≐
          determinant A (v * h) :=
        determinant_congr hMat0 (congrMul hm0 (.eqRefl h))
      have h3 := rationalEq_symm (rationalEq_trans
        (rationalEq_multiply_congr hDetAcc (rationalEq_of_eq hDetMat))
        (ratEq_mul_one_left (determinant A (v * h))))
      exact .andI h1 (.andI h2 h3)
    simpa only [invS, formula_blockElimInvSyntax, blockElimInvFormula, Fm.subst_and,
      subst_inRegAlg, subst_isBlockAlgMat, RationalArgmin.subst_rationalEq, subst_determinant,
      subst_multiply, subst_blockElimAcc, subst_blockElimMat, PTm.subst_monus, PTm.subst_mul,
      PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h0
  have hStep : (lt (var 0) (Syn.shift v) :: formula invS :: Γ.map Fm.shift) ⊢[PRAAx]
      (formula invS).subst (repl (succ (var 0))) := by
    let k : PTm (n + 1) := var 0
    let E₁ := Syn.shift E; let uAlg₁ := Syn.shift uAlg; let A₁ := Syn.shift A
    let v₁ := Syn.shift v; let h₁ := Syn.shift h
    let Δ := lt k v₁ :: formula invS :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] lt k v₁ := Prf.hyp0
    have hF₁ : Δ ⊢[PRAAx] isRatField E₁ uAlg₁ h₁ := by
      simpa only [Δ, E₁, uAlg₁, h₁, Fm.shift, subst_isRatField, Syn.shift] using hF.shift.wk.wk
    have hh₁ : Δ ⊢[PRAAx] le one h₁ := by
      simpa only [Δ, h₁, Fm.shift, subst_le, subst_one, Syn.shift] using hh.shift.wk.wk
    have hIH : Δ ⊢[PRAAx] blockElimInvFormula E₁ uAlg₁ A₁ v₁ h₁ k := by
      simpa only [Δ, invS, formula_blockElimInvSyntax, E₁, uAlg₁, A₁, v₁, h₁, k] using Prf.hyp1
    have ihAcc := hIH.andE₁
    have ihMat := hIH.andE₂.andE₁
    have ihDet := hIH.andE₂.andE₂
    let curA := blockElimMat A₁ v₁ h₁ k
    let accDet := blockElimAcc A₁ v₁ h₁ k
    let rem := monus v₁ k
    let rem' := monus v₁ (succ k)
    let p := firstBlockPivot curA rem h₁
    let swapped := matMul (blockSwapMat rem h₁ zero p) curA (rem * h₁) (rem * h₁) (rem * h₁)
    let pivBlk := blk curA p zero h₁
    let nextA := blockSchur swapped h₁ (rem' * h₁)
    let signedP := condVal (isEq p zero) pivBlk (matNeg pivBlk h₁ h₁)
    let nextAcc := matMul accDet signedP h₁ h₁ h₁
    have hrem : Δ ⊢[PRAAx] rem ≐ succ rem' := Common.monus_succ_of_lt hk
    have hpLe : Δ ⊢[PRAAx] le p rem := firstBlockPivot_le curA rem h₁
    have hMain : Δ ⊢[PRAAx] blockElimInvFormula E₁ uAlg₁ A₁ v₁ h₁ (succ k) := by
      refine .orE (lt_or_eq_of_le hpLe) ?_ ?_
      · let Δ₁ := lt p rem :: Δ
        have hplt : Δ₁ ⊢[PRAAx] lt p rem := Prf.hyp0
        have hSt' : Δ₁ ⊢[PRAAx] blockElimState A₁ v₁ h₁ (succ k) ≐ pairT nextA nextAcc := by
          have h1 := blockElimState_succ (Γ := Δ₁) A₁ v₁ h₁ k
          exact h1.eqTrans (condVal_one (isLt_of_lt hplt))
        have hNextMatEq : Δ₁ ⊢[PRAAx] blockElimMat A₁ v₁ h₁ (succ k) ≐ nextA :=
          (congrFst hSt').eqTrans (fst_pair nextA nextAcc)
        have hNextAccEq : Δ₁ ⊢[PRAAx] blockElimAcc A₁ v₁ h₁ (succ k) ≐ nextAcc :=
          (congrSnd hSt').eqTrans (snd_pair nextA nextAcc)
        have hCurA : Δ₁ ⊢[PRAAx] isBlockAlgMat E₁ uAlg₁ rem rem h₁ curA := ihMat.wk
        have hSwAlg0 := isBlockAlgMat_blockSwap_left E₁ uAlg₁ rem rem h₁ zero p curA
          (le_congr (.eqRefl one) hrem.wk.eqSymm (zero_lt_succ rem')) hplt hCurA
        have hSwAlg : Δ₁ ⊢[PRAAx] isBlockAlgMat E₁ uAlg₁ (succ rem') (succ rem') h₁ swapped :=
          isBlockAlgMat_congr_dims hrem.wk hrem.wk (.eqRefl h₁) (.eqRefl swapped) hSwAlg0
        have hpivNZ : Δ₁ ⊢[PRAAx] nonzero (determinant pivBlk h₁) :=
          firstBlockPivot_lt_nonzero curA rem h₁ hplt
        have hSw00Eq : Δ₁ ⊢[PRAAx] matEq (blk swapped zero zero h₁) pivBlk h₁ h₁ :=
          matEq_trans (blk_blockSwap_left curA rem rem h₁ zero p zero zero
              (le_congr (.eqRefl one) hrem.wk.eqSymm (zero_lt_succ rem')) hplt
              (le_congr (.eqRefl one) hrem.wk.eqSymm (zero_lt_succ rem'))
              (le_congr (.eqRefl one) hrem.wk.eqSymm (zero_lt_succ rem')))
            (matEq_of_eq (blk_congr (.eqRefl curA) (swapIdx_r zero p zero (.eqRefl zero)) (.eqRefl zero) (.eqRefl h₁)))
        have hSw00NZ : Δ₁ ⊢[PRAAx] nonzero (determinant (blk swapped zero zero h₁) h₁) :=
          nonzero_of_rationalEq hpivNZ (determinant_congr_matEq _ _ h₁ hSw00Eq)
        have hNextAAlg : Δ₁ ⊢[PRAAx] isBlockAlgMat E₁ uAlg₁ rem' rem' h₁ nextA :=
          isBlockAlgMat_blockSchur hF₁.wk.andE₁.andE₁ hSwAlg hSw00NZ
        have hpivAlg : Δ₁ ⊢[PRAAx] inRegAlg E₁ uAlg₁ h₁ pivBlk :=
          isBlockAlgMat_at hCurA hplt (le_congr (.eqRefl one) hrem.wk.eqSymm (zero_lt_succ rem'))
        have hSignedAlg : Δ₁ ⊢[PRAAx] inRegAlg E₁ uAlg₁ h₁ signedP := by
          refine .orE (zero_or_succ p) ?_ ?_
          · exact inRegAlg_congr_matEq (matEq_of_eq (condVal_one (isEq_of_eq (Prf.hyp0 : _ ⊢[PRAAx] p ≐ zero))).eqSymm)
              hpivAlg.wk
          · have hne0 : ((p ≐ succ (pred p)) :: Δ₁) ⊢[PRAAx] neg (p ≐ zero) :=
              .impI (lt_irrefl zero _ (le_congr (.eqRefl one) Prf.hyp0 (Order.zero_lt_of_eq_succ Prf.hyp1)))
            exact inRegAlg_congr_matEq
              (matEq_of_eq (condVal_zero (isEq_of_ne hne0)).eqSymm)
              (inRegAlg_neg hpivAlg.wk)
        have hAccAlg : Δ₁ ⊢[PRAAx] inRegAlg E₁ uAlg₁ h₁ (blockElimAcc A₁ v₁ h₁ (succ k)) :=
          inRegAlg_congr_matEq (matEq_of_eq hNextAccEq.eqSymm)
            (inRegAlg_mul hF₁.wk.andE₁.andE₁ ihAcc.wk hSignedAlg)
        have hMatAlg : Δ₁ ⊢[PRAAx] isBlockAlgMat E₁ uAlg₁ rem' rem' h₁ (blockElimMat A₁ v₁ h₁ (succ k)) :=
          isBlockAlgMat_congr_dims (.eqRefl rem') (.eqRefl rem') (.eqRefl h₁) hNextMatEq.eqSymm hNextAAlg
        have hDetNext : Δ₁ ⊢[PRAAx] rationalEq (determinant curA (rem * h₁))
            (multiply (determinant signedP h₁) (determinant nextA (rem' * h₁))) := by
          have hSwDet : Δ₁ ⊢[PRAAx] rationalEq (determinant swapped (rem * h₁))
              (multiply (determinant pivBlk h₁) (determinant nextA (rem' * h₁))) :=
            rationalEq_trans
              (rationalEq_of_eq (determinant_congr (.eqRefl swapped) (congrMul hrem.wk (.eqRefl h₁))))
              (rationalEq_trans (determinant_blockSchur_succ swapped rem' h₁ hSw00NZ)
                (rationalEq_multiply_congr (determinant_congr_matEq _ _ h₁ hSw00Eq) (rationalEq_refl _)))
          refine .orE (zero_or_succ p) ?_ ?_
          · let Δ₁₀ := (p ≐ zero) :: Δ₁
            have hp0 : Δ₁₀ ⊢[PRAAx] p ≐ zero := Prf.hyp0
            have hSP : Δ₁₀ ⊢[PRAAx] signedP ≐ pivBlk := condVal_one (isEq_of_eq hp0)
            have hSwap1 : Δ₁₀ ⊢[PRAAx] rationalEq (determinant (blockSwapMat rem h₁ zero p) (rem * h₁)) scalarOne :=
              determinant_blockSwapMat_eq rem h₁ zero p hp0.eqSymm
            have hCurSw : Δ₁₀ ⊢[PRAAx] rationalEq (determinant curA (rem * h₁)) (determinant swapped (rem * h₁)) :=
              rationalEq_symm (rationalEq_trans (determinant_matMul (blockSwapMat rem h₁ zero p) curA (rem * h₁))
                (rationalEq_trans (rationalEq_multiply_congr hSwap1 (rationalEq_refl _)) (ratEq_mul_one_left _)))
            exact rationalEq_trans hCurSw (rationalEq_trans hSwDet.wk
              (rationalEq_multiply_congr (rationalEq_of_eq (determinant_congr hSP.eqSymm (.eqRefl h₁)))
                (rationalEq_refl _)))
          · let Δ₁s := (p ≐ succ (pred p)) :: Δ₁
            have hne0 : Δ₁s ⊢[PRAAx] neg (zero ≐ p) :=
              .impI (lt_irrefl zero _ (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Order.zero_lt_of_eq_succ Prf.hyp1)))
            have hpne : Δ₁s ⊢[PRAAx] neg (p ≐ zero) := ipra_ne_symm hne0
            have hSP : Δ₁s ⊢[PRAAx] signedP ≐ matNeg pivBlk h₁ h₁ := condVal_zero (isEq_of_ne hpne)
            have hDetSP : Δ₁s ⊢[PRAAx] rationalEq (determinant signedP h₁)
                (multiply (power (negative scalarOne) h₁) (determinant pivBlk h₁)) :=
              rationalEq_trans (rationalEq_of_eq (determinant_congr hSP (.eqRefl h₁)))
                (rationalEq_trans (determinant_congr_matEq _ _ h₁ (matNeg_eq_scaleMat pivBlk h₁ h₁))
                  (determinant_scaleMat (negative scalarOne) pivBlk h₁))
            have hSwapInv : Δ₁s ⊢[PRAAx] matEq
                (matMul (blockSwapMat rem h₁ zero p) swapped (rem * h₁) (rem * h₁) (rem * h₁)) curA
                (rem * h₁) (rem * h₁) := by
              have hInv : Δ₁s ⊢[PRAAx] matEq
                  (matMul (blockSwapMat rem h₁ zero p) (blockSwapMat rem h₁ zero p) (rem * h₁) (rem * h₁) (rem * h₁))
                  (identityMat (rem * h₁)) (rem * h₁) (rem * h₁) :=
                blockSwapMat_invol rem h₁ zero p
                  (le_congr (.eqRefl one) hrem.wk.wk.eqSymm (zero_lt_succ rem')) hplt.wk
              exact matEq_trans (matEq_symm (matMul_assoc (blockSwapMat rem h₁ zero p)
                  (blockSwapMat rem h₁ zero p) curA (rem * h₁) (rem * h₁) (rem * h₁) (rem * h₁)))
                (matEq_trans (matMul_congr_left curA (rem * h₁) (rem * h₁) (rem * h₁) hInv)
                  (matMul_id_left curA (rem * h₁) (rem * h₁)))
            have hSwapDet : Δ₁s ⊢[PRAAx] rationalEq (determinant (blockSwapMat rem h₁ zero p) (rem * h₁))
                (power (negative scalarOne) h₁) :=
              determinant_blockSwapMat_ne rem h₁ zero p
                (le_congr (.eqRefl one) hrem.wk.wk.eqSymm (zero_lt_succ rem')) hplt.wk hne0
            have hCurProd : Δ₁s ⊢[PRAAx] rationalEq (determinant curA (rem * h₁))
                (multiply (power (negative scalarOne) h₁)
                  (multiply (determinant pivBlk h₁) (determinant nextA (rem' * h₁)))) :=
              rationalEq_trans (determinant_congr_matEq _ _ (rem * h₁) (matEq_symm hSwapInv))
                (rationalEq_trans (determinant_matMul (blockSwapMat rem h₁ zero p) swapped (rem * h₁))
                  (rationalEq_multiply_congr hSwapDet hSwDet.wk))
            exact rationalEq_trans hCurProd (rationalEq_trans (rationalEq_symm (rationalEq_multiply_assoc _ _ _))
              (rationalEq_multiply_congr (rationalEq_symm hDetSP) (rationalEq_refl _)))
        have hDetAcc : Δ₁ ⊢[PRAAx] rationalEq (determinant (blockElimAcc A₁ v₁ h₁ (succ k)) h₁)
            (multiply (determinant accDet h₁) (determinant signedP h₁)) :=
          rationalEq_trans (rationalEq_of_eq (determinant_congr hNextAccEq (.eqRefl h₁)))
            (determinant_matMul accDet signedP h₁)
        have hDetMat : Δ₁ ⊢[PRAAx] rationalEq (determinant (blockElimMat A₁ v₁ h₁ (succ k)) (rem' * h₁))
            (determinant nextA (rem' * h₁)) :=
          rationalEq_of_eq (determinant_congr hNextMatEq (.eqRefl _))
        have hDetStep : Δ₁ ⊢[PRAAx] rationalEq (determinant A₁ (v₁ * h₁))
            (multiply (determinant (blockElimAcc A₁ v₁ h₁ (succ k)) h₁)
              (determinant (blockElimMat A₁ v₁ h₁ (succ k)) (rem' * h₁))) :=
          rationalEq_trans ihDet.wk
            (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hDetNext)
              (rationalEq_trans (rationalEq_symm (rationalEq_multiply_assoc _ _ _))
                (rationalEq_multiply_congr (rationalEq_symm hDetAcc) (rationalEq_symm hDetMat))))
        exact .andI hAccAlg (.andI hMatAlg hDetStep)
      · let Δ₂ := (p ≐ rem) :: Δ
        have hpeq : Δ₂ ⊢[PRAAx] p ≐ rem := Prf.hyp0
        have hSt' : Δ₂ ⊢[PRAAx] blockElimState A₁ v₁ h₁ (succ k) ≐
            pairT (zeroMat (rem' * h₁) (rem' * h₁)) (zeroMat h₁ h₁) := by
          have h1 := blockElimState_succ (Γ := Δ₂) A₁ v₁ h₁ k
          exact h1.eqTrans (condVal_zero (isLt_of_le (le_congr (.eqRefl _) hpeq.eqSymm (le_refl rem))))
        have hNextMatEq : Δ₂ ⊢[PRAAx] blockElimMat A₁ v₁ h₁ (succ k) ≐ zeroMat (rem' * h₁) (rem' * h₁) :=
          (congrFst hSt').eqTrans (fst_pair _ _)
        have hNextAccEq : Δ₂ ⊢[PRAAx] blockElimAcc A₁ v₁ h₁ (succ k) ≐ zeroMat h₁ h₁ :=
          (congrSnd hSt').eqTrans (snd_pair _ _)
        have hAccAlg : Δ₂ ⊢[PRAAx] inRegAlg E₁ uAlg₁ h₁ (blockElimAcc A₁ v₁ h₁ (succ k)) :=
          inRegAlg_congr_matEq (matEq_of_eq hNextAccEq.eqSymm) (inRegAlg_zero E₁ uAlg₁ h₁)
        have hMatAlg : Δ₂ ⊢[PRAAx] isBlockAlgMat E₁ uAlg₁ rem' rem' h₁ (blockElimMat A₁ v₁ h₁ (succ k)) :=
          isBlockAlgMat_congr_dims (.eqRefl rem') (.eqRefl rem') (.eqRefl h₁) hNextMatEq.eqSymm
            (isBlockAlgMat_zero E₁ uAlg₁ rem' rem' h₁)
        have hColZ : Δ₂ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ rem')) ⟶
            matEq (blk (Syn.shift curA) (var 0) zero (Syn.shift h₁))
              (zeroMat (Syn.shift h₁) (Syn.shift h₁)) (Syn.shift h₁) (Syn.shift h₁)) := by
          have hAllNZ := firstBlockPivot_eq_all_zero curA rem h₁ hpeq
          refine .allI (.impI ?_)
          let r : PTm (n + 2) := var 0
          let E₂ := Syn.shift E₁; let uAlg₂ := Syn.shift uAlg₁
          let curA₂ := Syn.shift curA; let rem₂ := Syn.shift rem; let rem'₂ := Syn.shift rem'
          let h₂ := Syn.shift h₁
          let Δ₂' := lt r (Syn.shift (succ rem')) :: Δ₂.map Fm.shift
          have hr : Δ₂' ⊢[PRAAx] lt r (succ rem'₂) := by
            simpa only [Δ₂', rem'₂, Syn.shift, PTm.subst_succ] using (Prf.hyp0 : Δ₂' ⊢[PRAAx] _)
          have hrem₂ : Δ₂' ⊢[PRAAx] rem₂ ≐ succ rem'₂ := by
            simpa only [Δ₂', rem₂, rem'₂, Fm.shift, Fm.subst_eq, PTm.subst_succ, Syn.shift] using hrem.wk.shift.wk
          have hrltr : Δ₂' ⊢[PRAAx] lt r rem₂ := le_congr (.eqRefl _) hrem₂.eqSymm hr
          have hNZ0 : Δ₂' ⊢[PRAAx] isNonzero (determinant (blk curA₂ r zero h₂) h₂) ≐ zero := by
            have hAllNZ_s : Δ₂.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift rem₂) ⟶
                isNonzero (determinant (blk (Syn.shift curA₂) (var 0) zero (Syn.shift h₂)) (Syn.shift h₂)) ≐ zero) := by
              simpa only [curA₂, rem₂, h₂, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, Fm.subst_eq,
                subst_isNonzero, subst_determinant, subst_blk, PTm.subst_zero, Syn.subst_var,
                up_var_zero, subst_up_shift, subst_succ_eq_shift] using hAllNZ.shift
            have hs := (hAllNZ_s.wk : Δ₂' ⊢[PRAAx] _).allE r
            simp only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_isNonzero, subst_determinant,
              subst_blk, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hs
            exact hs.impE hrltr
          have hF₂ : Δ₂' ⊢[PRAAx] isRatField E₂ uAlg₂ h₂ := by
            simpa only [Δ₂', E₂, uAlg₂, h₂, Fm.shift, subst_isRatField, Syn.shift] using hF₁.wk.shift.wk
          have hCurA₂ : Δ₂' ⊢[PRAAx] isBlockAlgMat E₂ uAlg₂ rem₂ rem₂ h₂ curA₂ := by
            simpa only [Δ₂', E₂, uAlg₂, rem₂, h₂, curA₂, Fm.shift, subst_isBlockAlgMat, Syn.shift] using
              ihMat.wk.shift.wk
          have h0rem₂ : Δ₂' ⊢[PRAAx] lt zero rem₂ :=
            le_congr (.eqRefl one) hrem₂.eqSymm (zero_lt_succ rem'₂)
          exact isRatField_matEq_zero_of_isNonzero_zero hF₂ (isBlockAlgMat_at hCurA₂ hrltr h0rem₂) hNZ0
        have hCurAZ : Δ₂ ⊢[PRAAx] rationalEq (determinant curA (rem * h₁)) scalarZero :=
          rationalEq_trans
            (rationalEq_of_eq (determinant_congr (.eqRefl curA) (congrMul hrem.wk (.eqRefl h₁))))
            (determinant_zero_first_block_col_succ curA rem' h₁ hh₁.wk hColZ)
        have hDetLZ : Δ₂ ⊢[PRAAx] rationalEq (determinant A₁ (v₁ * h₁)) scalarZero :=
          rationalEq_trans ihDet.wk (ratEq_mul_zero_right _ hCurAZ)
        have hDetAccZ : Δ₂ ⊢[PRAAx] rationalEq (determinant (blockElimAcc A₁ v₁ h₁ (succ k)) h₁) scalarZero :=
          rationalEq_trans (rationalEq_of_eq (determinant_congr hNextAccEq (.eqRefl h₁)))
            (determinant_zeroMat h₁ hh₁.wk)
        have hDetRZ : Δ₂ ⊢[PRAAx] rationalEq
            (multiply (determinant (blockElimAcc A₁ v₁ h₁ (succ k)) h₁)
              (determinant (blockElimMat A₁ v₁ h₁ (succ k)) (rem' * h₁))) scalarZero :=
          ratEq_mul_zero_left _ hDetAccZ
        exact .andI hAccAlg (.andI hMatAlg (rationalEq_trans hDetLZ (rationalEq_symm hDetRZ)))
    simpa only [Δ, invS, formula_blockElimInvSyntax, blockElimInvFormula, E₁, uAlg₁, A₁, v₁, h₁, k,
      Fm.subst_and, subst_inRegAlg, subst_isBlockAlgMat, RationalArgmin.subst_rationalEq,
      subst_determinant, subst_multiply, subst_blockElimAcc, subst_blockElimMat, PTm.subst_monus,
      PTm.subst_succ, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using hMain
  have hFinal := binduct_upto v invS hBase hStep
  simpa only [invS, formula_blockElimInvSyntax, blockElimInvFormula, Fm.subst_and, subst_inRegAlg,
    subst_isBlockAlgMat, RationalArgmin.subst_rationalEq, subst_determinant, subst_multiply,
    subst_blockElimAcc, subst_blockElimMat, PTm.subst_monus, PTm.subst_mul, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using hFinal

theorem blockAlgDet_inRegAlg (E uAlg A v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h A) :
    Γ ⊢[PRAAx] inRegAlg E uAlg h (blockAlgDet A v h) :=
  (blockElimState_inv E uAlg A v h hF hh hA).andE₁

/-- Rational determinant equality between the `(v * h) × (v * h)` block matrix `A` and its
`h × h` accumulated algebra determinant matrix `blockAlgDet A v h`. -/
theorem determinant_eq_blockAlgDet (E uAlg A v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h A) :
    Γ ⊢[PRAAx] rationalEq (determinant A (v * h)) (determinant (blockAlgDet A v h) h) := by
  have hInv := (blockElimState_inv E uAlg A v h hF hh hA).andE₂.andE₂
  have hDetZ : Γ ⊢[PRAAx] rationalEq
      (determinant (blockElimMat A v h v) (monus v v * h)) scalarOne := by
    have hZ : Γ ⊢[PRAAx] monus v v * h ≐ zero :=
      (congrMul (le_refl v) (.eqRefl h)).eqTrans (zero_mul h)
    exact rationalEq_trans
      (rationalEq_of_eq (determinant_congr (.eqRefl _) hZ))
      (determinant_zero (blockElimMat A v h v))
  exact rationalEq_trans hInv
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hDetZ)
      (ratEq_mul_one_right (determinant (blockAlgDet A v h) h)))

/-- **Master norm-determinant theorem**: for a `(v * h) × (v * h)` block-algebra matrix `A` over a
finite-dimensional commutative rational field `isRatField E uAlg h` (`1 ≤ h`),
`det_Q(A) = N_{K/Q}(det_K A) = algNorm E h (blockAlgDetCoords uAlg A v h)`. -/
theorem determinant_eq_algNorm_blockAlgDet (E uAlg A v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h A) :
    Γ ⊢[PRAAx] rationalEq (determinant A (v * h)) (algNorm E h (blockAlgDetCoords uAlg A v h)) :=
  rationalEq_trans (determinant_eq_blockAlgDet E uAlg A v h hF hh hA)
    (determinant_congr_matEq _ _ h (blockAlgDet_inRegAlg E uAlg A v h hF hh hA))

/-- `p`-adic valuation identity `v_p(det_Q A) = v_p(N_{K/Q}(det_K A))` for a nonsingular
block-algebra matrix `A`. -/
theorem val_determinant_eq_val_algNorm (p E uAlg A v h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h A)
    (hDet : Γ ⊢[PRAAx] nonzero (determinant A (v * h))) :
    Γ ⊢[PRAAx] nonzero (algNorm E h (blockAlgDetCoords uAlg A v h)) ⋏
      ZT.eq (value p (determinant A (v * h)))
        (value p (algNorm E h (blockAlgDetCoords uAlg A v h))) := by
  have hc := congr_value p (algNorm E h (blockAlgDetCoords uAlg A v h)) (determinant A (v * h)) hp hDet
    (rationalEq_symm (determinant_eq_algNorm_blockAlgDet E uAlg A v h hF hh hA))
  exact .andI hc.andE₁ (ZT.derive (ZT.toZ_eq hc.andE₂).symm)

/-! ## Section 3: Trace-Form Norm-Determinant, Pullbacks, Kronecker Power, and `∗`-Adjoint Corollaries -/

theorem determinant_traceForm_blockAlgMat (E uAlg T G v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hG : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G) :
    Γ ⊢[PRAAx] rationalEq (determinant (traceForm T G v h) (v * h))
      (multiply (power (determinant T h) v) (algNorm E h (blockAlgDetCoords uAlg G v h))) :=
  rationalEq_trans (determinant_traceForm T G v h)
    (rationalEq_multiply_congr (rationalEq_refl _) (determinant_eq_algNorm_blockAlgDet E uAlg G v h hF hh hG))

theorem val_determinant_traceForm_blockAlgMat (p E uAlg T G v h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G)
    (hDetG : Γ ⊢[PRAAx] nonzero (determinant G (v * h))) :
    Γ ⊢[PRAAx] nonzero (determinant (traceForm T G v h) (v * h)) ⋏
      ZT.eq (value p (determinant (traceForm T G v h) (v * h)))
        (ZT.ofNat v * value p (determinant T h) +
          value p (algNorm E h (blockAlgDetCoords uAlg G v h))) := by
  have hpT := value_power p (determinant T h) v hp hT
  have hvG := val_determinant_eq_val_algNorm p E uAlg G v h hp hF hh hG hDetG
  have hm := value_multiply p (power (determinant T h) v)
    (algNorm E h (blockAlgDetCoords uAlg G v h)) hp hpT.andE₁ hvG.andE₁
  have hc := congr_value p (determinant (traceForm T G v h) (v * h))
    (multiply (power (determinant T h) v) (algNorm E h (blockAlgDetCoords uAlg G v h)))
    hp hm.andE₁ (determinant_traceForm_blockAlgMat E uAlg T G v h hF hh hG)
  refine .andI hc.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hm.andE₂]
  simp only [ZT.toZ_add]
  rw [ZT.toZ_eq hpT.andE₂]

theorem determinant_traceForm_gram_blockAlgMat (E uAlg T G Y v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hG : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G)
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h Y) :
    Γ ⊢[PRAAx] rationalEq (determinant (gramMatrix (traceForm T G v h) Y (v * h)) (v * h))
      (multiply (multiply (power (determinant T h) v) (algNorm E h (blockAlgDetCoords uAlg G v h)))
        (multiply (algNorm E h (blockAlgDetCoords uAlg Y v h))
          (algNorm E h (blockAlgDetCoords uAlg Y v h)))) :=
  rationalEq_trans (determinant_traceForm_gram T G Y v h)
    (rationalEq_multiply_congr
      (rationalEq_multiply_congr (rationalEq_refl _)
        (determinant_eq_algNorm_blockAlgDet E uAlg G v h hF hh hG))
      (rationalEq_multiply_congr
        (determinant_eq_algNorm_blockAlgDet E uAlg Y v h hF hh hY)
        (determinant_eq_algNorm_blockAlgDet E uAlg Y v h hF hh hY)))

theorem val_determinant_traceForm_gram_blockAlgMat (p E uAlg T G Y v h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h))
    (hG : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h G)
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h Y)
    (hDetG : Γ ⊢[PRAAx] nonzero (determinant G (v * h)))
    (hDetY : Γ ⊢[PRAAx] nonzero (determinant Y (v * h))) :
    Γ ⊢[PRAAx] nonzero (determinant (gramMatrix (traceForm T G v h) Y (v * h)) (v * h)) ⋏
      ZT.eq (value p (determinant (gramMatrix (traceForm T G v h) Y (v * h)) (v * h)))
        (ZT.ofNat v * value p (determinant T h) +
          value p (algNorm E h (blockAlgDetCoords uAlg G v h)) +
          (value p (algNorm E h (blockAlgDetCoords uAlg Y v h)) +
            value p (algNorm E h (blockAlgDetCoords uAlg Y v h)))) := by
  have hpT := value_power p (determinant T h) v hp hT
  have hvG := val_determinant_eq_val_algNorm p E uAlg G v h hp hF hh hG hDetG
  have hvY := val_determinant_eq_val_algNorm p E uAlg Y v h hp hF hh hY hDetY
  have hm1 := value_multiply p (power (determinant T h) v)
    (algNorm E h (blockAlgDetCoords uAlg G v h)) hp hpT.andE₁ hvG.andE₁
  have hm2 := value_multiply p (algNorm E h (blockAlgDetCoords uAlg Y v h))
    (algNorm E h (blockAlgDetCoords uAlg Y v h)) hp hvY.andE₁ hvY.andE₁
  have hm := value_multiply p
    (multiply (power (determinant T h) v) (algNorm E h (blockAlgDetCoords uAlg G v h)))
    (multiply (algNorm E h (blockAlgDetCoords uAlg Y v h))
      (algNorm E h (blockAlgDetCoords uAlg Y v h))) hp hm1.andE₁ hm2.andE₁
  have hc := congr_value p (determinant (gramMatrix (traceForm T G v h) Y (v * h)) (v * h))
    _ hp hm.andE₁ (determinant_traceForm_gram_blockAlgMat E uAlg T G Y v h hF hh hG hY)
  refine .andI hc.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq hc.andE₂, ZT.toZ_eq hm.andE₂]
  simp only [ZT.toZ_add]
  rw [ZT.toZ_eq hm1.andE₂, ZT.toZ_eq hm2.andE₂]
  simp only [ZT.toZ_add]
  rw [ZT.toZ_eq hpT.andE₂]

theorem traceForm_pullback_blockHermitian (E uAlg C v w h G Y : PTm n)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hG : Γ ⊢[PRAAx] isBlockHermitian E uAlg C v h G)
    (hY : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v w h Y) :
    Γ ⊢[PRAAx] matEq (metricGram (traceForm (basisTraceGram E C h) G v h) Y (v * h) (w * h))
        (traceForm (basisTraceGram E C h)
          (matMul (starAdjoint (basisTraceGram E C h) Y v w h)
            (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) w h) (w * h) (w * h) ⋏
      isBlockHermitian E uAlg C w h
        (matMul (starAdjoint (basisTraceGram E C h) Y v w h)
          (matMul G Y (v * h) (v * h) (w * h)) (w * h) (v * h) (w * h)) ⋏
      symmetric (metricGram (traceForm (basisTraceGram E C h) G v h) Y (v * h) (w * h)) (w * h) :=
  .andI (traceForm_pullback_starAdjoint (basisTraceGram E C h) G Y v w h hT)
    (.andI (isBlockHermitian_pullback E uAlg C v w h G Y hS hT hG hY)
      (metricGram_symmetric (traceForm (basisTraceGram E C h) G v h) Y (v * h) (w * h)
        (traceForm_symmetric_of_blockHermitian E uAlg C v h G hS hG)))

theorem determinant_blockAlgMat_matKron (M E x v h : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matKron M (regRep E h x) v v h h) (v * h))
      (multiply (power (determinant M v) h) (power (algNorm E h x) v)) :=
  determinant_matKron M (regRep E h x) v h

theorem determinant_starAdjoint (T B v h : PTm n)
    (hT : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] rationalEq (determinant (starAdjoint T B v v h) (v * h)) (determinant B (v * h)) := by
  have hKronId : Γ ⊢[PRAAx] matEq
      (matMul (matKron (identityMat v) (ratInv T h) v v h h) (blockMetric T v h) (v * h) (v * h) (v * h))
      (identityMat (v * h)) (v * h) (v * h) :=
    matEq_trans (matMul_matKron (identityMat v) (ratInv T h) (identityMat v) T v v v h h h)
      (matEq_trans (matKron_congr_matEq (matMul_id_left (identityMat v) v v) (ratInv_mul_left T h hT))
        (matKron_id v h))
  have hDetCancel : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (matKron (identityMat v) (ratInv T h) v v h h) (v * h))
        (determinant (blockMetric T v h) (v * h))) scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul _ (blockMetric T v h) (v * h)))
      (rationalEq_trans (determinant_congr_matEq _ _ (v * h) hKronId) (determinant_identityMat (v * h)))
  have hDetStar : Γ ⊢[PRAAx] rationalEq (determinant (starAdjoint T B v v h) (v * h))
      (multiply (determinant (matKron (identityMat v) (ratInv T h) v v h h) (v * h))
        (multiply (determinant B (v * h)) (determinant (blockMetric T v h) (v * h)))) := by
    unfold starAdjoint
    exact rationalEq_trans (determinant_matMul (matKron (identityMat v) (ratInv T h) v v h h) _ (v * h))
      (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_trans (determinant_matMul (transpose B (v * h) (v * h)) (blockMetric T v h) (v * h))
          (rationalEq_multiply_congr (determinant_transpose B (v * h)) (rationalEq_refl _))))
  have hRearr : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (matKron (identityMat v) (ratInv T h) v v h h) (v * h))
        (multiply (determinant B (v * h)) (determinant (blockMetric T v h) (v * h))))
      (multiply (determinant B (v * h))
        (multiply (determinant (matKron (identityMat v) (ratInv T h) v v h h) (v * h))
          (determinant (blockMetric T v h) (v * h)))) := by
    refine rationalEq_of_eq ((multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative _ (determinant B (v * h))) (.eqRefl _)).eqTrans
        (multiply_associative _ _ _)))
  exact rationalEq_trans hDetStar (rationalEq_trans hRearr
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hDetCancel)
      (ratEq_mul_one_right (determinant B (v * h)))))

theorem algNorm_blockAlgDet_starAdjoint (E uAlg C T B v h : PTm n)
    (hF : Γ ⊢[PRAAx] isRatField E uAlg h)
    (hS : Γ ⊢[PRAAx] isStarAlg E uAlg C h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hT : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (hTeq : Γ ⊢[PRAAx] matEq T (basisTraceGram E C h) h h)
    (hB : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h B) :
    Γ ⊢[PRAAx] rationalEq
      (algNorm E h (blockAlgDetCoords uAlg (starAdjoint T B v v h) v h))
      (algNorm E h (blockAlgDetCoords uAlg B v h)) := by
  have hTnz : Γ ⊢[PRAAx] nonzero (determinant T h) :=
    nonzero_of_rationalEq hT (determinant_congr_matEq T (basisTraceGram E C h) h hTeq)
  have hStarEq : Γ ⊢[PRAAx] matEq (starAdjoint T B v v h) (starAdjoint (basisTraceGram E C h) B v v h)
      (v * h) (v * h) := by
    unfold starAdjoint blockMetric
    exact matMul_congr_matEq
      (matKron_congr_matEq (matEq_refl (identityMat v) v v) (ratInv_congr_matEq hTeq hTnz))
      (matMul_congr_right (transpose B (v * h) (v * h)) (v * h) (v * h) (v * h)
        (matKron_congr_matEq (matEq_refl (identityMat v) v v) hTeq))
  have hStarAlg : Γ ⊢[PRAAx] isBlockAlgMat E uAlg v v h (starAdjoint T B v v h) :=
    isBlockAlgMat_congr_matEq (matEq_symm hStarEq) (isBlockAlgMat_starAdjoint hS hT hB)
  exact rationalEq_trans
    (rationalEq_symm (determinant_eq_algNorm_blockAlgDet E uAlg (starAdjoint T B v v h) v h hF hh hStarAlg))
    (rationalEq_trans (determinant_starAdjoint T B v h hTnz)
      (determinant_eq_algNorm_blockAlgDet E uAlg B v h hF hh hB))

end LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant
