import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGramPrefix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPivotAgreement
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Foundations.BoundedInduction

/-!
# Root-Free G-Orthogonal Basis Construction, Absorption, and Full-Rank Completion

General rational linear algebra module (outside `GRH/`) providing root-free primitive-recursive
Gram-orthogonal projection, column-block absorption, kernel-complement projectors, and full-rank
auxiliary basis completion.

1. **Section 1 (Strict positive definiteness, bordered Gram pivots, and full-rank completion)**:
   proves strict positivity of quadratic forms (`quadForm_pos_of_nonzero_entry`,
   `quadForm_zero_iff_vecZero`), universal `2 × 2` block-Schur positive-pivot equivalence
   (`positivePivots_bordered`), column operations and orthogonal residuals (`colVec`, `appendCol`,
   `orthResidual`, `orthResidualNormSq`, `gram_appendCol_positivePivots`,
   `orthResidualNormSq_zero_implies_in_span`), full-rank identity projection
   (`metricProjector_eq_id_of_full_rank`), and positive-pivot certificates for Gram matrices of
   full-column-rank maps (`positivePivots_metricGram_of_leftInv`,
   `positivePivots_gramMatrix_of_nonzero_det`).
2. **Section 2 (`G`-orthogonal projector uniqueness and subspace algebra)**:
   proves `orthProjector_eq_of_mutual_absorb`, `orthProjector_sub_of_absorb`,
   `metricProjector_prefix_absorb`, and `orthProjector_sum_orthogonal`.
3. **Section 3 (Primitive-recursive column-block absorption and kernel-complement projector)**:
   defines primitive-recursive `absorbCols`, `absorbBasis`, `absorbRank`, `absorbSel`,
   `absorbIdx`, `absorbGain`, and exact kernel-complement projector `kernelCompProj`, establishing
   `absorbCols_kernel_complement` and greedy energy contraction `absorbCols_residual_energy_le`.
4. **Section 4 (Full-rank auxiliary basis completion)** defines `completeBasis` by absorbing
   the identity matrix, proving `completeBasis_rank_eq_m`, `completeBasis_nonzero_det` and
   `completeBasis_gram_positivePivots`. For the logarithmic bound on its Gram determinant,
   see `RationalCompletedBasisLogBound`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalBasis

open_ipra
open RationalMatrixTranspose (transpose_diagMat)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Order (zero_lt_one)
open LeanProofs.IPRA (one)
open RationalRepresentationOrder (scalar_one_nonzero)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry sequence_decode subst_sequence subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody subst_scalarData scalar_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra
  (add_congr multiply_congr add_commutative add_associative multiply_commutative multiply_associative
   positive_product)
open RationalArgmin
  (rationalLE rationalEq subst_rationalEq rationalLE_congr rationalEq_congr)
open RationalArithmetic (add multiply negative recode represents order_of_representations
  subst_add subst_multiply subst_negative)
open RationalRepresentations (represents_self represents_add)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at subst_matNeg matAdd subst_matAdd matAdd_at matAdd_congr_matEq
   matAdd_zero_right matAdd_assoc matEq_hcatMat
   matMul_zero_right transpose_subMat)
open RationalBlockMatrices
  (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left hcatMat_right vcatMat subst_vcatMat)
open RationalBlockSchur (blockSchur subst_blockSchur)
open RationalLocalLattice (matMul_hcat_right subMat_zero_at)
open RationalLocalDefect
  (subMat_matMul subMat_congr_args matEq_subMat matMul_subMat_cols)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDivision
  (divide subtract reciprocal positive subst_divide subst_subtract subst_reciprocal subst_positive
   rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
   subtract_rationalEq_congr add_zero_left add_zero_right add_subtract_cancel subtract_self
   multiply_zero_left multiply_one_right divide_self divide_zero_left multiply_divide_cancel
   divide_multiply_right divide_congr add_rationalEq_congr multiply_rationalEq_congr
   subtract_rationalEq_congr positive_nonzero rationalEq_zero_of_zabs_eq_zero)
open RationalGaussianEmbedding
  (scalarZero scalarOne subst_scalarZero subst_scalarOne embed_congr embed_eq_iff embed_multiply)
open RationalGaussianRealPart (embedBody embed_sum)
open RationalMatrixAlgebra
  (isLt condVal subst_isLt subst_condVal isLt_of_lt isLt_of_le condVal_one condVal_zero condVal_congr
   cell_congr identityMat subst_identityMat identityMat_at identityMat_diag identityMat_off diagMat
   subst_diagMat matMul_diag_left matEq subst_matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans
   matEq_of_eq matMul subst_matMul matMul_cell_embedding matMul_cell_zero matMul_cell_single
   matEq_matMul matMul_congr_left matMul_congr_right matMul_assoc matMul_replace_left matMul_id_right
   determinant_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization
  (symmetric subst_symmetric symmetric_at residual subst_residual residual_congr residual_zero residual_succ
   residual_symmetric schur_step_cell pivot subst_pivot positivePivots subst_positivePivots
   positive_pivot_at positive_pivots_nonzero symmetric_positive_nonzero unitFactor subst_unitFactor
   unit_factor_cell unit_factor_upper_triangular unit_factor_unit_diagonal)
open RationalTriangularDeterminant (unit_upper_triangular_nonzero)
open RationalPositiveDefiniteInverse
  (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right ratInv_congr_matEq symmetric_of_matEq_transpose
   symmetric_to_matEq_transpose bilinearForm subst_bilinearForm quadForm subst_quadForm
   short_vector_coord_box_bound stdBasisVec subst_stdBasisVec stdBasisVec_at
   pd_diag_positive quadForm_congr_vec)
open RationalMatrixDistributivity (matMul_add_right)
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_congr_matEq
   matTrace subst_matTrace matTrace_congr_matEq matTrace_id matTrace_add
   matTrace_mul_cyclic metricGram subst_metricGram metricProjector subst_metricProjector
   metricComplementProjector subst_metricComplementProjector metricGram_symmetric metricProjector_mul_V
   metricProjector_fixed_by matMul_metricProjector_zero metricComplement_idempotent
   metricComplement_self_adjoint metricProjector_trace metricComplement_trace)
open RationalMetricTraceInequalities
  (rectMetricAdjoint hsNormSq selfAdjoint orthProjector subst_rectMetricAdjoint subst_selfAdjoint
   subst_orthProjector selfAdjoint_congr_matEq selfAdjoint_reverse_product selfAdjoint_zero selfAdjoint_add
   selfAdjoint_sub hsNormSq_nonneg matTrace_selfAdjoint_sq_eq_hsNormSq orthProjector_metricProjector
   matrix_greedy_energy_contraction)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalNonzero (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalFiniteSum (sum subst_sum term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Strict Positive Definiteness, Bordered Gram Pivots, and Full-Rank Completion -/

@[simp] private theorem subst_inst_shift {k : ℕ} (u t : PTm k) :
    Syn.subst (Syn.inst u) (Syn.shift t) = t := by
  rw [Syn.subst_shift]
  change Syn.subst var t = t
  exact Syn.subst_id t

@[simp] private theorem shift_zero_eq {k : ℕ} :
    Syn.shift (zero : PTm k) = (zero : PTm (k + 1)) := by
  simp [Syn.shift, PTm.subst_zero]

@[simp] private theorem shift_one_eq {k : ℕ} :
    Syn.shift (one : PTm k) = (one : PTm (k + 1)) := by
  simp [Syn.shift, one, PTm.subst_succ, PTm.subst_zero]

export RationalOrderLaws
  (positive_congr not_positive_of_le_zero not_positive_of_rationalEq_zero positive_of_rationalEq
   positive_of_le_pos positive_square_of_nonzero positive_left_of_mul_pos)

theorem positive_nonneg {a : PTm n} (ha : Γ ⊢[PRAAx] positive a) :
    Γ ⊢[PRAAx] rationalLE scalarZero a :=
  RationalOrderLaws.positive_nonneg ha

theorem positive_of_nonneg_nonzero {a : PTm n}
    (hnn : Γ ⊢[PRAAx] rationalLE scalarZero a) (hnz : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] positive a :=
  RationalOrderLaws.positive_of_nonzero_nonneg hnz hnn

theorem square_nonneg (a : PTm n) : Γ ⊢[PRAAx] rationalLE scalarZero (multiply a a) :=
  RationalOrderLaws.sq_nonneg a

theorem divide_rationalEq_congr {a a' b b' : PTm n}
    (hb : Γ ⊢[PRAAx] nonzero b)
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hbb' : Γ ⊢[PRAAx] rationalEq b b') :
    Γ ⊢[PRAAx] rationalEq (divide a b) (divide a' b') :=
  rationalEq_of_eq (RationalDivision.divide_rationalEq_congr hb ha hbb')

theorem matMul_zero_inner (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A B M zero N) (zeroMat M N) M N := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_matMul, subst_zeroMat, subst_cell, subst_rationalEq]
  refine rationalEq_of_eq ((matMul_cell_zero hi hj ?_).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)
  ipra_enter [hk]
  exact lt_zero_absurd _ hk

theorem matEq_zero_cols (A B M : PTm n) : Γ ⊢[PRAAx] matEq A B M zero := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [_hi, hj] using [PTm.subst_zero]
  exact lt_zero_absurd _ hj

theorem matEq_zero_rows (A B N : PTm n) : Γ ⊢[PRAAx] matEq A B zero N := by
  unfold matEq
  ipra_enter [hi] using [PTm.subst_zero]
  exact lt_zero_absurd _ hi

theorem positivePivots_zero (H : PTm n) : Γ ⊢[PRAAx] positivePivots H zero := by
  unfold positivePivots
  ipra_enter [hi] using [PTm.subst_zero]
  exact lt_zero_absurd _ hi

theorem symmetric_zero (H : PTm n) : Γ ⊢[PRAAx] symmetric H zero := by
  unfold symmetric
  ipra_enter [hi] using [PTm.subst_zero]
  exact lt_zero_absurd _ hi

theorem symmetric_congr_matEq {A B m : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B m m) (hSym : Γ ⊢[PRAAx] symmetric A m) :
    Γ ⊢[PRAAx] symmetric B m :=
  symmetric_of_matEq_transpose
    (ipra_chain matEq_trans [transpose_congr_matEq (matEq_symm hAB),
      symmetric_to_matEq_transpose hSym, hAB])

def rationalEqB {k : ℕ} (a b : PTm k) : BFm k := RationalSymmetricFactorization.rationalEqSyntax a b

def matEqB {k : ℕ} (A B M N : PTm k) : BFm k :=
  .all M (.all (Syn.shift N)
    (rationalEqB (cell (Syn.shift (Syn.shift A)) (Syn.shift (var 0)) (var 0))
      (cell (Syn.shift (Syn.shift B)) (Syn.shift (var 0)) (var 0))))

theorem formula_matEqB {k : ℕ} (A B M N : PTm k) :
    formula (matEqB A B M N) = matEq A B M N := rfl

theorem rationalLE_of_rationalEq {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hb : Γ ⊢[PRAAx] rationalEq b b')
    (hle : Γ ⊢[PRAAx] rationalLE a b) : Γ ⊢[PRAAx] rationalLE a' b' :=
  RationalOrderLaws.rationalLE_of_rationalEq ha hb hle

theorem rationalLE_of_rationalEq_left {a a' b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a a') (hle : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a' b :=
  RationalOrderLaws.rationalLE_of_rationalEq_left ha hle

theorem rationalLE_of_rationalEq_right {a b b' : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b b') (hle : Γ ⊢[PRAAx] rationalLE a b) :
    Γ ⊢[PRAAx] rationalLE a b' :=
  RationalOrderLaws.rationalLE_of_rationalEq_right hb hle

theorem positivePivots_congr_matEq {A B m : PTm n}
    (hAB : Γ ⊢[PRAAx] matEq A B m m) (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] positivePivots B m :=
  RationalPivotAgreement.positive_of_agreement (le_refl m) hAB hPos

export RationalOrderLaws (le_of_natCode_le natCode_inj)

theorem metricGram_rank_le_dim (G V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] le r m := by
  let Q := metricComplementProjector G V m r
  have hQ2 := metricComplement_idempotent G V m r hGramNZ
  have hQSA : Γ ⊢[PRAAx] selfAdjoint G Q m := metricComplement_self_adjoint G V m r hGsym hGramNZ
  have hGnz : Γ ⊢[PRAAx] nonzero (determinant G m) := symmetric_positive_nonzero G m hGsym hGpos
  have hTrSq : Γ ⊢[PRAAx] matTrace (matMul Q Q m m m) m ≐ hsNormSq G G Q m m :=
    matTrace_selfAdjoint_sq_eq_hsNormSq G Q m hGnz hQSA
  have hTrEq : Γ ⊢[PRAAx] matTrace Q m ≐ hsNormSq G G Q m m :=
    (matTrace_congr_matEq hQ2).eqSymm.eqTrans hTrSq
  have hQnn : Γ ⊢[PRAAx] rationalLE scalarZero (matTrace Q m) :=
    rationalLE_congr (.eqRefl _) hTrEq.eqSymm (hsNormSq_nonneg G G Q m m hGsym hGpos hGsym hGpos)
  have hSub : Γ ⊢[PRAAx] matTrace Q m ≐ subtract (natCode m) (natCode r) :=
    metricComplement_trace G V m r hGramNZ
  exact le_of_natCode_le ((RationalOrderLaws.rationalLE_iff_zero_le_subtract _ _).iffMpr
    (rationalLE_congr (.eqRefl _) hSub hQnn))

/-- Universal formula asserting all entries `v_{i,0}` (`i < m`) vanish rationally. -/
def vecZero (v m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ rationalEq (cell (Syn.shift v) (var 0) zero) scalarZero)

ipra_subst vecZero [subst_rationalEq, subst_cell, subst_scalarZero, Syn.subst_shift, Syn.shift_subst,
  PTm.subst_zero]

theorem quadForm_pos_of_nonzero_entry (G v m i : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m)
    (hi : Γ ⊢[PRAAx] lt i m) (hnz : Γ ⊢[PRAAx] nonzero (cell v i zero)) :
    Γ ⊢[PRAAx] positive (quadForm G v m) := by
  have hBox := short_vector_coord_box_bound G v m i hSym hPos hi
  have hSqPos := positive_square_of_nonzero hnz
  have hMulPos : Γ ⊢[PRAAx] positive (multiply (quadForm G v m) (cell (ratInv G m) i i)) :=
    positive_of_le_pos hSqPos hBox
  have hInvDiag : Γ ⊢[PRAAx] positive (cell (ratInv G m) i i) :=
    (pd_diag_positive G m i hSym hPos hi).andE₂
  exact positive_left_of_mul_pos hMulPos hInvDiag

theorem quadForm_pos_or_vecZero (G v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] vecZero v m ⋎ positive (quadForm G v m) := by
  let G₁ := Syn.shift G
  let v₁ := Syn.shift v
  let m₁ := Syn.shift m
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ vecZero v₁ (var 0) ⋎ positive (quadForm G₁ v₁ m₁)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, G₁, v₁, m₁]
      ipra_ind_simp [subst_le, subst_vecZero, subst_positive, subst_quadForm, subst_inst_shift]
      refine .impI (.orI₁ ?_)
      unfold vecZero
      refine .allI (.impI ?_)
      have h : (lt (var 0) (Syn.shift (zero : PTm n)) :: (le zero m :: Γ).map Fm.shift) ⊢[PRAAx]
          lt (var 0) zero := by
        simpa only [shift_zero_eq] using Prf.hyp0
      exact lt_zero_absurd _ h
    · dsimp only [invFm, G₁, v₁, m₁]
      ipra_ind_simp [subst_le, subst_vecZero, subst_positive, subst_quadForm, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t m₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] vecZero v₁ t ⋎ positive (quadForm G₁ v₁ m₁) :=
        Prf.hyp1.impE (le_of_lt ht)
      have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift.wk.wk
      have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift.wk.wk
      refine .orE ih ?_ (.orI₂ Prf.hyp0)
      let Δ₁ := vecZero v₁ t :: Δ
      refine .orE (lt_or_le (zabs (numeratorOf (cell v₁ t zero))) one) ?_ ?_
      · refine .orI₁ ?_
        have hzabs : (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁) ⊢[PRAAx]
            zabs (numeratorOf (cell v₁ t zero)) ≐ zero := Order.eq_zero_of_lt_one Prf.hyp0
        have hzt : (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁) ⊢[PRAAx]
            rationalEq (cell v₁ t zero) scalarZero := rationalEq_zero_of_zabs_eq_zero hzabs
        unfold vecZero
        refine .allI (.impI ?_)
        let k : PTm (n + 2) := var 0
        let t₂ := Syn.shift t
        let v₂ := Syn.shift v₁
        let Δ₂ := lt k (Syn.shift (succ t)) ::
          (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁).map Fm.shift
        have hk' : Δ₂ ⊢[PRAAx] lt k (succ t₂) := by
          simpa only [Δ₂, k, t₂, Syn.shift, PTm.subst_succ] using Prf.hyp0
        refine .orE (lt_succ_cases hk') ?_ ?_
        · let hprev : (lt k t₂ :: Δ₂) ⊢[PRAAx] vecZero v₂ t₂ := by
            have h0 : Δ₁ ⊢[PRAAx] vecZero v₁ t := Prf.hyp0
            have h1 : (lt (zabs (numeratorOf (cell v₁ t zero))) one :: Δ₁) ⊢[PRAAx] vecZero v₁ t :=
              h0.wk
            simpa only [Δ₂, Δ₁, v₂, t₂, Fm.shift, Syn.shift, subst_vecZero] using h1.shift.wk.wk
          unfold vecZero at hprev
          have hE := hprev.allE k
          simp only [k, v₂, t₂, Fm.subst_imp, subst_lt, subst_rationalEq,
            subst_cell, subst_scalarZero, subst_inst_shift, Syn.subst_var, Syn.inst_zero,
            PTm.subst_zero] at hE
          exact hE.impE Prf.hyp0
        · have hzt' : ((k ≐ t₂) :: Δ₂) ⊢[PRAAx] rationalEq (cell v₂ t₂ zero) scalarZero := by
            simpa only [Δ₂, Δ₁, v₂, t₂, Fm.shift, Syn.shift, subst_rationalEq, subst_cell,
              subst_scalarZero, PTm.subst_zero] using
              (hzt.shift.wk (ψ := lt k (Syn.shift (succ t)))).wk (ψ := k ≐ t₂)
          exact rationalEq_congr
            (cell_congr (.eqRefl _) (Prf.hyp0 : ((k ≐ t₂) :: Δ₂) ⊢[PRAAx] k ≐ t₂).eqSymm (.eqRefl _))
            (.eqRefl _) hzt'
      · refine .orI₂ ?_
        exact quadForm_pos_of_nonzero_entry G₁ v₁ m₁ t hGsym₁.wk.wk hGpos₁.wk.wk ht.wk.wk Prf.hyp0
  have hm := hall.allE m
  simp only [invFm, G₁, v₁, m₁, Fm.subst_imp, subst_le, Fm.subst_or, subst_vecZero,
    subst_positive, subst_quadForm, subst_inst_shift, Syn.subst_var, Syn.inst_zero] at hm
  exact hm.impE (le_refl m)

theorem vecZero_matEq {v m : PTm n} (hv : Γ ⊢[PRAAx] vecZero v m) :
    Γ ⊢[PRAAx] matEq v (zeroMat m one) m one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] with [hv] using [subst_rationalEq, subst_cell, subst_zeroMat, subst_vecZero]
  refine rationalEq_trans ?_ (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq, subst_cell]
  unfold vecZero at hv
  ipra_elim hv at (var 1) with [hi] using [subst_rationalEq, subst_cell, subst_scalarZero]

private theorem matEq_zeroMat_of_vecZero {v m : PTm n}
    (hv : Γ ⊢[PRAAx] vecZero v m) : Γ ⊢[PRAAx] matEq v (zeroMat m one) m one :=
  vecZero_matEq hv

private theorem matSub_add_cancel (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd A B M N) B M N) A M N := by
  ipra_mat_expr

theorem quadForm_zero_iff_vecZero (G v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] Fm.iff (rationalEq (quadForm G v m) scalarZero) (vecZero v m) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := rationalEq (quadForm G v m) scalarZero :: Γ
    refine .orE (quadForm_pos_or_vecZero G v m hSym.wk hPos.wk) Prf.hyp0 ?_
    have hz : (positive (quadForm G v m) :: Δ) ⊢[PRAAx] rationalEq (quadForm G v m) scalarZero :=
      (Prf.hyp0 : Δ ⊢[PRAAx] _).wk
    exact not_positive_of_rationalEq_zero hz Prf.hyp0
  · let Δ := vecZero v m :: Γ
    have hv := vecZero_matEq (Prf.hyp0 : Δ ⊢[PRAAx] vecZero v m)
    have hM := matMul_congr_right (matMul (transpose v m one) G one m m) one m one hv
    have hZ := matEq_trans hM (matMul_zero_right one m one (matMul (transpose v m one) G one m m))
    have h0 := matEq_at hZ zero_lt_one zero_lt_one
    have hz0 := zeroMat_at (Γ := Δ) one one zero zero zero_lt_one zero_lt_one
    exact rationalEq_trans h0 (rationalEq_of_eq hz0)

private theorem congrSubMat {A A' r0 c0 M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0 c0 M N :=
  subMat_congr_args h (.eqRefl r0) (.eqRefl c0) (.eqRefl M) (.eqRefl N)

private theorem subMat_zero_zero_symmetric (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q)) :
    Γ ⊢[PRAAx] symmetric (subMat M zero zero p p) p :=
  RationalPositiveDefiniteInverse.symmetric_principal
    (le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p q)) hSym

private theorem positivePivots_prefix_of_sum (M p q : PTm n)
    (hPos : Γ ⊢[PRAAx] positivePivots M (p + q)) :
    Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p :=
  RationalPivotAgreement.positive_of_agreement (le_add_right p q) (RationalPivotAgreement.leading M p) hPos

private theorem positive_pivot_sum_lt (M p q k : PTm n)
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (hk : Γ ⊢[PRAAx] lt k p) :
    Γ ⊢[PRAAx] positive (pivot M (p + q) k) :=
  positive_of_rationalEq (positive_pivot_at hPos1 hk)
    (rationalEq_symm (RationalPivotAgreement.pivot_eq (le_add_right p q) (RationalPivotAgreement.leading M p)
      (.orI₂ (positive_pivots_nonzero _ _ hPos1)) hk))

private theorem residual_zero_row_prefix (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p) :
    Γ ⊢[PRAAx]
      .all (le (var 0) (Syn.shift p) ⟶
        matEq (subMat (residual (Syn.shift M) (Syn.shift p + Syn.shift q) (var 0))
            zero zero (var 0) (Syn.shift p + Syn.shift q))
          (zeroMat (var 0) (Syn.shift p + Syn.shift q)) (var 0) (Syn.shift p + Syn.shift q)) := by
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let N₁ := p₁ + q₁
  let invFm : Fm PTm (n + 1) :=
    le (var 0) p₁ ⟶
      matEq (subMat (residual M₁ N₁ (var 0)) zero zero (var 0) N₁) (zeroMat (var 0) N₁) (var 0) N₁
  ipra_binduct_all
  · ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_zeroMat, subst_inst_shift]
    refine .impI ?_
    exact matEq_zero_rows _ _ _
  · ipra_ind_simp [subst_le, subst_matEq, subst_subMat, subst_residual, subst_zeroMat, subst_repl_shift]
    refine .impI ?_
    let t : PTm (n + 1) := var 0
    let Δ := le (succ t) p₁ :: invFm :: Γ.map Fm.shift
    have ht : Δ ⊢[PRAAx] lt t p₁ := Prf.hyp0
    have ih : Δ ⊢[PRAAx] matEq (subMat (residual M₁ N₁ t) zero zero t N₁) (zeroMat t N₁) t N₁ :=
      Prf.hyp1.impE (le_of_lt ht)
    have hSym₁ : Δ ⊢[PRAAx] symmetric M₁ N₁ := by
      simpa only [Δ, M₁, N₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using
        hSym.shift.wk.wk
    have hPos1₁ : Δ ⊢[PRAAx] positivePivots (subMat M₁ zero zero p₁ p₁) p₁ := by
      simpa only [Δ, M₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
        PTm.subst_zero] using hPos1.shift.wk.wk
    have hPivPos : Δ ⊢[PRAAx] positive (pivot M₁ N₁ t) :=
      positive_pivot_sum_lt M₁ p₁ q₁ t hPos1₁ ht
    have hPivNZ : Δ ⊢[PRAAx] nonzero (cell (residual M₁ N₁ t) t t) := positive_nonzero hPivPos
    have hResSym := residual_symmetric M₁ N₁ t hSym₁
    refine matEq_intro _ _ (succ t) N₁ ?_
    let M₃ := Syn.shift (Syn.shift M₁)
    let p₃ := Syn.shift (Syn.shift p₁)
    let q₃ := Syn.shift (Syn.shift q₁)
    let N₃ := p₃ + q₃
    let t₃ := Syn.shift (Syn.shift t)
    let i : PTm (n + 3) := var 1
    let j : PTm (n + 3) := var 0
    let Δ₂ := lt j N₃ :: lt i (succ t₃) :: Δ.map (Fm.shift ∘ Fm.shift)
    have hi : Δ₂ ⊢[PRAAx] lt i (succ t₃) := by
      simpa only [Δ₂, i, t₃, Syn.shift, PTm.subst_succ] using Prf.hyp1
    have hj : Δ₂ ⊢[PRAAx] lt j N₃ := by
      simpa only [Δ₂, j, N₃, p₃, q₃, Syn.shift, PTm.subst_add] using Prf.hyp0
    have ht₃ : Δ₂ ⊢[PRAAx] lt t₃ p₃ := by
      simpa only [Δ₂, t₃, p₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_lt]
        using ht.shift.shift.wk.wk
    have htN₃ : Δ₂ ⊢[PRAAx] lt t₃ N₃ := le_trans ht₃ (le_add_right p₃ q₃)
    have ih₂ : Δ₂ ⊢[PRAAx]
        matEq (subMat (residual M₃ N₃ t₃) zero zero t₃ N₃) (zeroMat t₃ N₃) t₃ N₃ := by
      simpa only [Δ₂, M₃, N₃, N₁, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_matEq, subst_subMat, subst_residual, subst_zeroMat, PTm.subst_zero, PTm.subst_add] using
        ih.shift.shift.wk.wk
    have hnz₂ : Δ₂ ⊢[PRAAx] nonzero (cell (residual M₃ N₃ t₃) t₃ t₃) := by
      simpa only [Δ₂, M₃, N₃, N₁, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_nonzero, subst_cell, subst_residual, PTm.subst_add] using hPivNZ.shift.shift.wk.wk
    have hSym₂ : Δ₂ ⊢[PRAAx] symmetric (residual M₃ N₃ t₃) N₃ := by
      simpa only [Δ₂, M₃, N₃, N₁, p₃, q₃, t₃, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
        subst_symmetric, subst_residual, PTm.subst_add] using hResSym.shift.shift.wk.wk
    have hiN : Δ₂ ⊢[PRAAx] lt i N₃ := le_trans hi (le_trans ht₃ (le_add_right p₃ q₃))
    have hSubAt := subMat_zero_at (residual M₃ N₃ (succ t₃)) (succ t₃) N₃ i j hi hj
    have hResSucc := residual_succ (Γ := Δ₂) M₃ N₃ t₃
    have hSC := schur_step_cell (residual M₃ N₃ t₃) N₃ t₃ i j hiN hj
    have hzTarget : Δ₂ ⊢[PRAAx] cell (zeroMat (succ t₃) N₃) i j ≐ scalarZero :=
      zeroMat_at (succ t₃) N₃ i j hi hj
    have hEqZero : Δ₂ ⊢[PRAAx]
        rationalEq (cell (residual M₃ N₃ (succ t₃)) i j) scalarZero := by
      refine .orE (lt_succ_cases hi) ?_ ?_
      · let ΔL := lt i t₃ :: Δ₂
        have hil : ΔL ⊢[PRAAx] lt i t₃ := Prf.hyp0
        have heij : ΔL ⊢[PRAAx] rationalEq (cell (residual M₃ N₃ t₃) i j) scalarZero := by
          have hs := subMat_zero_at (residual M₃ N₃ t₃) t₃ N₃ i j hil hj.wk
          have hz := zeroMat_at (Γ := ΔL) t₃ N₃ i j hil hj.wk
          exact ipra_chain rationalEq_trans [rationalEq_of_eq hs.eqSymm, matEq_at ih₂.wk hil hj.wk,
            rationalEq_of_eq hz]
        have heit : ΔL ⊢[PRAAx] rationalEq (cell (residual M₃ N₃ t₃) i t₃) scalarZero := by
          have hs := subMat_zero_at (residual M₃ N₃ t₃) t₃ N₃ i t₃ hil htN₃.wk
          have hz := zeroMat_at (Γ := ΔL) t₃ N₃ i t₃ hil htN₃.wk
          exact ipra_chain rationalEq_trans [rationalEq_of_eq hs.eqSymm,
            matEq_at ih₂.wk hil htN₃.wk, rationalEq_of_eq hz]
        have heti : ΔL ⊢[PRAAx] rationalEq (cell (residual M₃ N₃ t₃) t₃ i) scalarZero :=
          rationalEq_trans (symmetric_at hSym₂.wk htN₃.wk (le_trans hil (le_of_lt htN₃.wk))) heit
        have hmul0 : ΔL ⊢[PRAAx] rationalEq
            (multiply (cell (residual M₃ N₃ t₃) t₃ i) (cell (residual M₃ N₃ t₃) t₃ j))
            scalarZero :=
          rationalEq_trans (rationalEq_of_eq (multiply_rationalEq_congr heti (rationalEq_refl _)))
            (rationalEq_of_eq (multiply_zero_left _))
        have hdiv0 : ΔL ⊢[PRAAx] rationalEq
            (divide (multiply (cell (residual M₃ N₃ t₃) t₃ i) (cell (residual M₃ N₃ t₃) t₃ j))
              (cell (residual M₃ N₃ t₃) t₃ t₃))
            scalarZero :=
          rationalEq_trans (divide_rationalEq_congr hnz₂.wk hmul0 (rationalEq_refl _))
            (rationalEq_of_eq (divide_zero_left _))
        have hsub0 : ΔL ⊢[PRAAx] rationalEq
            (subtract (cell (residual M₃ N₃ t₃) i j)
              (divide (multiply (cell (residual M₃ N₃ t₃) t₃ i) (cell (residual M₃ N₃ t₃) t₃ j))
                (cell (residual M₃ N₃ t₃) t₃ t₃)))
            scalarZero :=
          rationalEq_trans (rationalEq_of_eq (subtract_rationalEq_congr heij hdiv0))
            (rationalEq_of_eq (subtract_self scalarZero))
        exact rationalEq_trans
          (rationalEq_of_eq ((cell_congr hResSucc.wk (.eqRefl i) (.eqRefl j)).eqTrans hSC.wk)) hsub0
      · let ΔR := (i ≐ t₃) :: Δ₂
        have hiEq : ΔR ⊢[PRAAx] i ≐ t₃ := Prf.hyp0
        let a := cell (residual M₃ N₃ t₃) t₃ j
        let b := cell (residual M₃ N₃ t₃) t₃ t₃
        have hMul : ΔR ⊢[PRAAx] multiply (cell (residual M₃ N₃ t₃) t₃ i) a ≐ multiply a b :=
          (multiply_congr (cell_congr (.eqRefl _) (.eqRefl t₃) hiEq) (.eqRefl a)).eqTrans
            (multiply_commutative b a)
        have hDiv : ΔR ⊢[PRAAx] divide (multiply a b) b ≐ recode a :=
          ((divide_multiply_right a b b).eqTrans
            (multiply_congr (.eqRefl _) (divide_self b hnz₂.wk))).eqTrans (multiply_one_right _)
        have hDivEq := (divide_congr hMul (.eqRefl b)).eqTrans hDiv
        have hSubEq := rationalEq_trans
          (rationalEq_of_eq (subtract_rationalEq_congr
            (rationalEq_of_eq (cell_congr (.eqRefl _) hiEq (.eqRefl j)))
            (rationalEq_trans (rationalEq_of_eq hDivEq) (rationalEq_recode a))))
          (rationalEq_of_eq (subtract_self a))
        exact rationalEq_trans
          (rationalEq_of_eq ((cell_congr hResSucc.wk (.eqRefl i) (.eqRefl j)).eqTrans hSC.wk)) hSubEq
    have hfin := rationalEq_trans (rationalEq_of_eq hSubAt)
      (rationalEq_trans hEqZero (rationalEq_of_eq hzTarget.eqSymm))
    simpa only [Δ, Δ₂, invFm, M₁, p₁, q₁, N₁, t, M₃, N₃, p₃, q₃, t₃, i, j, Syn.shift,
      subst_subMat, subst_residual, subst_zeroMat, PTm.subst_zero, PTm.subst_add, PTm.subst_succ] using hfin

private theorem residual_zero_row_prefix_at (M p q t i j : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (ht : Γ ⊢[PRAAx] le t p) (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq (cell (residual M (p + q) t) i j) scalarZero := by
  have hall := residual_zero_row_prefix M p q hSym hPos1
  have hm := hall.allE t
  simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual, subst_zeroMat,
    subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_zero, PTm.subst_add] at hm
  have hME := hm.impE ht
  exact rationalEq_trans (rationalEq_of_eq (subMat_zero_at (residual M (p + q) t) t (p + q) i j hi hj).eqSymm)
    (rationalEq_trans (matEq_at hME hi hj) (rationalEq_of_eq (zeroMat_at t (p + q) i j hi hj)))

private def schurStepSumBody : PTm 2 :=
  divide
    (multiply
      (cell (residual (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (var 0) (fstT (sndT (var 1))))
      (cell (residual (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (var 0) (sndT (sndT (var 1)))))
    (pivot (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))

private def schurStepSum (M N t i j : PTm n) : PTm n :=
  RationalFiniteSum.sum schurStepSumBody t (pairT (pairT M N) (pairT i j))

ipra_subst schurStepSum [RationalFiniteSum.subst_sum, subst_pairT]

private theorem schurStepSum_term (M N k i j : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term schurStepSumBody k (pairT (pairT M N) (pairT i j)) ≐
      divide
        (multiply (cell (residual M N k) k i) (cell (residual M N k) k j))
        (pivot M N k) := by
  simp only [RationalFiniteSum.term, schurStepSumBody, inst2, subst_divide, subst_multiply, subst_cell,
    subst_residual, subst_pivot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (divide (multiply (cell (residual (var 0) (var 1) (var 4)) (var 4) (var 2))
      (cell (residual (var 0) (var 1) (var 4)) (var 4) (var 3)))
      (pivot (var 0) (var 1) (var 4)) : PTm 5)
    with [(congrFst (fst_pair (pairT M N) (pairT i j))).eqTrans (fst_pair M N),
          (congrSnd (fst_pair (pairT M N) (pairT i j))).eqTrans (snd_pair M N),
          (congrFst (snd_pair (pairT M N) (pairT i j))).eqTrans (fst_pair i j),
          (congrSnd (snd_pair (pairT M N) (pairT i j))).eqTrans (snd_pair i j),
          .eqRefl k]
    using [subst_divide, subst_multiply, subst_cell, subst_residual, subst_pivot]

private theorem residual_telescoping_prefix (M p q t i j : PTm n)
    (ht : Γ ⊢[PRAAx] le t p) (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq
      (add (schurStepSum M (p + q) t i j) (cell (residual M (p + q) t) i j))
      (cell M i j) := by
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let i₁ := Syn.shift i
  let j₁ := Syn.shift j
  let N₁ := p₁ + q₁
  let invFm : Fm PTm (n + 1) :=
    le (var 0) p₁ ⟶
      rationalEq (add (schurStepSum M₁ N₁ (var 0) i₁ j₁) (cell (residual M₁ N₁ (var 0)) i₁ j₁))
        (cell M₁ i₁ j₁)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, M₁, p₁, q₁, i₁, j₁, N₁]
      ipra_ind_simp [subst_le, subst_rationalEq, RationalArithmetic.subst_add, subst_schurStepSum,
        subst_cell, subst_residual, subst_inst_shift]
      refine .impI ?_
      have hs0 := rational_sum_zero (Γ := le zero p :: Γ) schurStepSumBody
        (pairT (pairT M (p + q)) (pairT i j))
      have hr0 := residual_zero (Γ := le zero p :: Γ) M (p + q)
      have ha : (le zero p :: Γ) ⊢[PRAAx]
          add (schurStepSum M (p + q) zero i j) (cell (residual M (p + q) zero) i j) ≐
            add scalarZero (cell M i j) :=
        add_congr hs0 (cell_congr hr0 (.eqRefl i) (.eqRefl j))
      exact rationalEq_trans (rationalEq_of_eq (ha.eqTrans (add_zero_left _))) (rationalEq_recode _)
    · dsimp only [invFm, M₁, p₁, q₁, i₁, j₁, N₁]
      ipra_ind_simp [subst_le, subst_rationalEq, RationalArithmetic.subst_add, subst_schurStepSum,
        subst_cell, subst_residual, subst_repl_shift]
      refine .impI ?_
      let s : PTm (n + 1) := var 0
      let Δ := lt s p₁ :: invFm :: Γ.map Fm.shift
      have hs : Δ ⊢[PRAAx] lt s p₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          rationalEq (add (schurStepSum M₁ N₁ s i₁ j₁) (cell (residual M₁ N₁ s) i₁ j₁))
            (cell M₁ i₁ j₁) :=
        Prf.hyp1.impE (le_of_lt hs)
      have hi₁ : Δ ⊢[PRAAx] lt i₁ N₁ := by
        simpa only [Δ, i₁, N₁, p₁, q₁, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using
          hi.shift.wk.wk
      have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
        simpa only [Δ, j₁, N₁, p₁, q₁, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using
          hj.shift.wk.wk
      have hss := RationalFiniteSum.sum_succ (Γ := Δ) schurStepSumBody s (pairT (pairT M₁ N₁) (pairT i₁ j₁))
      have htm := schurStepSum_term (Γ := Δ) M₁ N₁ s i₁ j₁
      have hRes := residual_succ (Γ := Δ) M₁ N₁ s
      have hSC := schur_step_cell (residual M₁ N₁ s) N₁ s i₁ j₁ hi₁ hj₁
      let S := schurStepSum M₁ N₁ s i₁ j₁
      let T := divide (multiply (cell (residual M₁ N₁ s) s i₁) (cell (residual M₁ N₁ s) s j₁)) (pivot M₁ N₁ s)
      let R0 := cell (residual M₁ N₁ s) i₁ j₁
      let R1 := cell (residual M₁ N₁ (succ s)) i₁ j₁
      have hS1 : Δ ⊢[PRAAx] schurStepSum M₁ N₁ (succ s) i₁ j₁ ≐ add S T :=
        hss.eqTrans (add_congr (.eqRefl S) htm)
      have hR1 : Δ ⊢[PRAAx] R1 ≐ subtract R0 T :=
        (cell_congr hRes (.eqRefl i₁) (.eqRefl j₁)).eqTrans hSC
      have hAddSub : Δ ⊢[PRAAx] add T R1 ≐ recode R0 :=
        (add_congr (.eqRefl T) hR1).eqTrans
          ((add_commutative T (subtract R0 T)).eqTrans (add_subtract_cancel R0 T))
      have hReassoc : Δ ⊢[PRAAx] rationalEq
          (add (schurStepSum M₁ N₁ (succ s) i₁ j₁) R1) (add S R0) :=
        rationalEq_trans (rationalEq_of_eq (add_congr hS1 (.eqRefl R1)))
          (rationalEq_trans (rationalEq_of_eq (add_associative S T R1))
            (rationalEq_of_eq (add_rationalEq_congr (rationalEq_refl S)
              (rationalEq_trans (rationalEq_of_eq hAddSub) (rationalEq_recode R0)))))
      exact rationalEq_trans hReassoc ih
  have htHall := hall.allE t
  simp only [invFm, M₁, p₁, q₁, i₁, j₁, N₁, Fm.subst_imp, subst_le, subst_rationalEq,
    RationalArithmetic.subst_add, subst_schurStepSum, subst_cell, subst_residual, subst_inst_shift,
    Syn.subst_var, Syn.inst_zero, PTm.subst_add] at htHall
  exact htHall.impE ht

private def schurUnitRow (M N p : PTm n) : PTm n :=
  table
    (divide (cell (residual (fstT (var 2)) (sndT (var 2)) (var 0)) (var 0) (var 1))
      (pivot (fstT (var 2)) (sndT (var 2)) (var 0)))
    p N (pairT M N)

ipra_subst schurUnitRow [subst_table, subst_divide, subst_cell, subst_residual, subst_pivot,
  subst_fstT, subst_sndT, subst_pairT]

private theorem schurUnitRow_at (M N p k c : PTm n)
    (hk : Γ ⊢[PRAAx] lt k p) (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] cell (schurUnitRow M N p) k c ≐
      divide (cell (residual M N k) k c) (pivot M N k) := by
  ipra_table hk hc [subst_divide, subst_cell, subst_residual, subst_pivot]

private def pivotSeq (M N p : PTm n) : PTm n :=
  sequence (pivot (fstT (var 1)) (sndT (var 1)) (var 0)) p (pairT M N)

ipra_subst pivotSeq [subst_sequence, subst_pivot, subst_fstT, subst_sndT, subst_pairT]

private theorem pivotSeq_at (M N p k : PTm n) (hk : Γ ⊢[PRAAx] lt k p) :
    Γ ⊢[PRAAx] entry (pivotSeq M N p) k ≐ pivot M N k := by
  refine (sequence_decode _ hk).eqTrans ?_
  simp only [inst2, subst_pivot, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (pivot (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair M N, snd_pair M N, .eqRefl k] using [subst_pivot]

private theorem schurUnitRow_factor_eq (M p q : PTm n)
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p) :
    let N := p + q
    let U := schurUnitRow M N p
    let D := diagMat p (pivotSeq M N p)
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul (transpose U p N) (matMul D U p p N) N p N) (residual M N p) N N) M N N := by
  intro N U D
  refine matEq_intro _ _ N N ?_
  let M₂ := Syn.shift (Syn.shift M)
  let p₂ := Syn.shift (Syn.shift p)
  let q₂ := Syn.shift (Syn.shift q)
  let N₂ := p₂ + q₂
  let U₂ := schurUnitRow M₂ N₂ p₂
  let D₂ := diagMat p₂ (pivotSeq M₂ N₂ p₂)
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  let Δ := lt j N₂ :: lt i N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i N₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j N₂ := Prf.hyp0
  have hPos1₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
    simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
  have hAddAt := matAdd_at (matMul (transpose U₂ p₂ N₂) (matMul D₂ U₂ p₂ p₂ N₂) N₂ p₂ N₂)
    (residual M₂ N₂ p₂) N₂ N₂ i j hi hj
  have hQuadEq : Δ ⊢[PRAAx]
      rationalEq (cell (matMul (transpose U₂ p₂ N₂) (matMul D₂ U₂ p₂ p₂ N₂) N₂ p₂ N₂) i j)
        (schurStepSum M₂ N₂ p₂ i j) := by
    have hMat := matMul_cell_embedding (Γ := Δ) (transpose U₂ p₂ N₂) (matMul D₂ U₂ p₂ p₂ N₂)
      N₂ p₂ N₂ i j hi hj
    have hSum := embed_sum (Γ := Δ) schurStepSumBody p₂ (pairT (pairT M₂ N₂) (pairT i j))
    have hBody : Δ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual scalarBody
        (embedBody schurStepSumBody) p₂
        (scalarData (RationalRowSpanGaussianEmbedding.matrix (transpose U₂ p₂ N₂) N₂ p₂)
          (RationalRowSpanGaussianEmbedding.matrix (matMul D₂ U₂ p₂ p₂ N₂) p₂ N₂) i j)
        (pairT (pairT M₂ N₂) (pairT i j)) := by
      refine .allI (.impI ?_)
      let k : PTm (n + 3) := var 0
      let M₃ := Syn.shift M₂
      let p₃ := Syn.shift p₂
      let q₃ := Syn.shift q₂
      let N₃ := p₃ + q₃
      let U₃ := schurUnitRow M₃ N₃ p₃
      let D₃ := diagMat p₃ (pivotSeq M₃ N₃ p₃)
      let i₃ := Syn.shift i
      let j₃ := Syn.shift j
      let Δ₃ := lt k p₃ :: Δ.map Fm.shift
      have hk : Δ₃ ⊢[PRAAx] lt k p₃ := Prf.hyp0
      have hi₃ : Δ₃ ⊢[PRAAx] lt i₃ N₃ := by
        simpa only [Δ₃, i₃, N₃, N₂, p₃, q₃, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using hi.shift.wk
      have hj₃ : Δ₃ ⊢[PRAAx] lt j₃ N₃ := by
        simpa only [Δ₃, j₃, N₃, N₂, p₃, q₃, Fm.shift, Syn.shift, subst_lt, PTm.subst_add] using hj.shift.wk
      have hPos1₃ : Δ₃ ⊢[PRAAx] positivePivots (subMat M₃ zero zero p₃ p₃) p₃ := by
        simpa only [Δ₃, M₃, p₃, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
          PTm.subst_zero] using hPos1₂.shift.wk
      have hPivPos := positive_pivot_sum_lt M₃ p₃ q₃ k hPos1₃ hk
      have hPivNZ : Δ₃ ⊢[PRAAx] nonzero (pivot M₃ N₃ k) := positive_nonzero hPivPos
      have hL1 := RationalRowSpanGaussianEmbedding.matrix_lookup (transpose U₃ p₃ N₃) N₃ p₃ i₃ k hi₃ hk
      have hL2 := embed_congr (transpose_lookup U₃ p₃ N₃ i₃ k hi₃ hk)
      have hUki := schurUnitRow_at M₃ N₃ p₃ k i₃ hk hi₃
      have hUkj := schurUnitRow_at M₃ N₃ p₃ k j₃ hk hj₃
      have hR1 := RationalRowSpanGaussianEmbedding.matrix_lookup (matMul D₃ U₃ p₃ p₃ N₃) p₃ N₃ k j₃ hk hj₃
      have hDiag := matMul_diag_left (pivotSeq M₃ N₃ p₃) U₃ p₃ N₃ k j₃ hk hj₃
      have hPivEq := pivotSeq_at (Γ := Δ₃) M₃ N₃ p₃ k hk
      have hMulDiv : Δ₃ ⊢[PRAAx]
          rationalEq (multiply (entry (pivotSeq M₃ N₃ p₃) k) (cell U₃ k j₃))
            (cell (residual M₃ N₃ k) k j₃) := by
        have h1 := multiply_rationalEq_congr (rationalEq_of_eq hPivEq) (rationalEq_of_eq hUkj)
        have h2 := (multiply_commutative (pivot M₃ N₃ k)
          (divide (cell (residual M₃ N₃ k) k j₃) (pivot M₃ N₃ k))).eqTrans
          (multiply_divide_cancel (cell (residual M₃ N₃ k) k j₃) (pivot M₃ N₃ k) hPivNZ)
        exact rationalEq_trans (rationalEq_of_eq (h1.eqTrans h2)) (rationalEq_recode _)
      have hProd : Δ₃ ⊢[PRAAx]
          rationalEq (multiply (cell U₃ k i₃) (cell (matMul D₃ U₃ p₃ p₃ N₃) k j₃))
            (divide (multiply (cell (residual M₃ N₃ k) k i₃) (cell (residual M₃ N₃ k) k j₃))
              (pivot M₃ N₃ k)) := by
        have h1 := multiply_rationalEq_congr (rationalEq_of_eq hUki)
          (rationalEq_trans hDiag hMulDiv)
        have h3 : Δ₃ ⊢[PRAAx]
            multiply (divide (cell (residual M₃ N₃ k) k i₃) (pivot M₃ N₃ k))
              (cell (residual M₃ N₃ k) k j₃) ≐
            divide (multiply (cell (residual M₃ N₃ k) k i₃) (cell (residual M₃ N₃ k) k j₃))
              (pivot M₃ N₃ k) := by
          have c1 := multiply_commutative (Γ := Δ₃) (divide (cell (residual M₃ N₃ k) k i₃) (pivot M₃ N₃ k))
            (cell (residual M₃ N₃ k) k j₃)
          have c2 := divide_multiply_right (Γ := Δ₃) (cell (residual M₃ N₃ k) k j₃)
            (cell (residual M₃ N₃ k) k i₃) (pivot M₃ N₃ k)
          have c3 := RationalDivision.divide_congr
            (multiply_commutative (Γ := Δ₃) (cell (residual M₃ N₃ k) k j₃) (cell (residual M₃ N₃ k) k i₃))
            (.eqRefl (pivot M₃ N₃ k))
          exact ((c1.eqTrans c2.eqSymm).eqTrans c3)
        exact rationalEq_trans (rationalEq_of_eq h1) (rationalEq_of_eq h3)
      have hRHS_term := embed_congr (schurStepSum_term (Γ := Δ₃) M₃ N₃ k i₃ j₃)
      have hLterm := scalar_body_at (Γ := Δ₃)
        (RationalRowSpanGaussianEmbedding.matrix (transpose U₃ p₃ N₃) N₃ p₃)
        (RationalRowSpanGaussianEmbedding.matrix (matMul D₃ U₃ p₃ p₃ N₃) p₃ N₃) i₃ j₃ k
      have hEmbedEq := (embed_eq_iff _ _).iffMpr hProd
      have hFin := (((hLterm.eqTrans (GaussianRationalSyntheticDivision.qmul_congr (hL1.eqTrans hL2)
        hR1)).eqTrans (embed_multiply _ _).eqSymm).eqTrans hEmbedEq).eqTrans hRHS_term.eqSymm
      simpa only [Δ₃, M₃, p₃, q₃, N₃, N₂, U₃, U₂, D₃, D₂, i₃, j₃, k, embedBody, inst2,
        RationalGaussianEmbedding.subst_embed,
        RationalFiniteSum.term, Syn.shift, subst_scalarData,
        RationalRowSpanGaussianEmbedding.subst_matrix, subst_transpose, subst_matMul,
        subst_diagMat, subst_pivotSeq, subst_schurUnitRow, subst_pairT, PTm.subst_add] using hFin
    exact (embed_eq_iff _ _).iffMp
      ((hMat.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ hBody)).eqTrans hSum.eqSymm)
  have hTele := residual_telescoping_prefix M₂ p₂ q₂ p₂ i j (le_refl p₂) hi hj
  have hFin := rationalEq_trans (rationalEq_of_eq hAddAt)
    (rationalEq_trans (rationalEq_of_eq (add_rationalEq_congr hQuadEq (rationalEq_refl _))) hTele)
  simpa only [Δ, N, U, D, M₂, p₂, q₂, N₂, U₂, D₂, i, j, Syn.shift, subst_matAdd, subst_matMul,
    subst_transpose, subst_schurUnitRow, subst_diagMat, subst_pivotSeq, subst_residual,
    PTm.subst_add] using hFin

theorem subMat_residual_eq_blockSchur (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p) :
    Γ ⊢[PRAAx] matEq (subMat (residual M (p + q) p) p p q q) (blockSchur M p q) q q := by
  let N := p + q
  let M11 := subMat M zero zero p p
  let M12 := subMat M zero p p q
  let M21 := subMat M p zero q p
  let M22 := subMat M p p q q
  let U := schurUnitRow M N p
  let U1 := subMat U zero zero p p
  let U2 := subMat U zero p p q
  let D := diagMat p (pivotSeq M N p)
  have hFac := schurUnitRow_factor_eq M p q hPos1
  have hSym11 : Γ ⊢[PRAAx] symmetric M11 p := subMat_zero_zero_symmetric M p q hSym
  have hM11NZ : Γ ⊢[PRAAx] nonzero (determinant M11 p) := symmetric_positive_nonzero M11 p hSym11 hPos1
  let UD := matMul (transpose U p N) (matMul D U p p N) N p N
  have hzpN : Γ ⊢[PRAAx] le (zero + p) N := le_congr (zero_add p).eqSymm (.eqRefl N) (le_add_right p q)
  have hNle : Γ ⊢[PRAAx] le (p + q) N := le_refl N
  have hM11_eq : Γ ⊢[PRAAx] matEq M11 (matMul (transpose U1 p p) (matMul D U1 p p p) p p p) p p := by
    have hS : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero zero p p) M11 p p :=
      matEq_subMat hzpN hzpN hFac
    have hUD11 : Γ ⊢[PRAAx] matEq (subMat UD zero zero p p)
        (matMul (transpose U1 p p) (matMul D U1 p p p) p p p) p p := by
      have s1 := subMat_matMul (Γ := Γ) (transpose U p N) (matMul D U p p N) zero zero p p N p N hzpN hzpN
      have t1 := transpose_subMat (Γ := Γ) U p N zero p hzpN
      have u1 := matMul_subMat_cols (Γ := Γ) D U p p zero p N hzpN
      exact matEq_trans s1 (matEq_matMul t1 (matEq_symm u1))
    have hZero11 : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero zero p p)
        (subMat UD zero zero p p) p p := by
      refine matEq_intro _ _ p p ?_
      let M₂ := Syn.shift (Syn.shift M)
      let p₂ := Syn.shift (Syn.shift p)
      let q₂ := Syn.shift (Syn.shift q)
      let N₂ := p₂ + q₂
      let UD₂ := Syn.shift (Syn.shift UD)
      let i : PTm (n + 2) := var 1
      let j : PTm (n + 2) := var 0
      let Δ := lt j p₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
      have hj : Δ ⊢[PRAAx] lt j p₂ := Prf.hyp0
      have hiN : Δ ⊢[PRAAx] lt i N₂ := le_trans hi (le_add_right p₂ q₂)
      have hjN : Δ ⊢[PRAAx] lt j N₂ := le_trans hj (le_add_right p₂ q₂)
      have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ N₂ := by
        simpa only [Δ, M₂, N₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
      have hPos₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
        simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
      have hsL := subMat_zero_at (matAdd UD₂ (residual M₂ N₂ p₂) N₂ N₂) p₂ p₂ i j hi hj
      have hma := matAdd_at UD₂ (residual M₂ N₂ p₂) N₂ N₂ i j hiN hjN
      have hrz := residual_zero_row_prefix_at M₂ p₂ q₂ p₂ i j hSym₂ hPos₂ (le_refl p₂) hi hjN
      have hsR := subMat_zero_at UD₂ p₂ p₂ i j hi hj
      have hAdd0 := rationalEq_trans (rationalEq_of_eq (hsL.eqTrans hma))
        (ipra_chain rationalEq_trans [
          rationalEq_of_eq (add_rationalEq_congr (rationalEq_refl _) hrz),
          rationalEq_of_eq (add_zero_right _), rationalEq_recode _, rationalEq_of_eq hsR.eqSymm])
      simpa only [Δ, UD₂, M₂, p₂, q₂, N₂, N, i, j, Syn.shift, subst_subMat, subst_matAdd, subst_residual,
        PTm.subst_zero, PTm.subst_add] using hAdd0
    exact ipra_chain matEq_trans [matEq_symm hS, hZero11, hUD11]
  have hM12_eq : Γ ⊢[PRAAx] matEq M12 (matMul (transpose U1 p p) (matMul D U2 p p q) p p q) p q := by
    have hS : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero p p q) M12 p q :=
      matEq_subMat hzpN hNle hFac
    have hUD12 : Γ ⊢[PRAAx] matEq (subMat UD zero p p q)
        (matMul (transpose U1 p p) (matMul D U2 p p q) p p q) p q := by
      have s1 := subMat_matMul (Γ := Γ) (transpose U p N) (matMul D U p p N) zero p p q N p N hzpN hNle
      have t1 := transpose_subMat (Γ := Γ) U p N zero p hzpN
      have u2 := matMul_subMat_cols (Γ := Γ) D U p p p q N hNle
      exact matEq_trans s1 (matEq_matMul t1 (matEq_symm u2))
    have hZero12 : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) zero p p q)
        (subMat UD zero p p q) p q := by
      refine matEq_intro _ _ p q ?_
      let M₂ := Syn.shift (Syn.shift M)
      let p₂ := Syn.shift (Syn.shift p)
      let q₂ := Syn.shift (Syn.shift q)
      let N₂ := p₂ + q₂
      let UD₂ := Syn.shift (Syn.shift UD)
      let i : PTm (n + 2) := var 1
      let j : PTm (n + 2) := var 0
      let Δ := lt j q₂ :: lt i p₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ ⊢[PRAAx] lt i p₂ := Prf.hyp1
      have hj : Δ ⊢[PRAAx] lt j q₂ := Prf.hyp0
      have hiN : Δ ⊢[PRAAx] lt i N₂ := le_trans hi (le_add_right p₂ q₂)
      have hpjN : Δ ⊢[PRAAx] lt (p₂ + j) N₂ := Order.add_lt_add_left p₂ hj
      have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ N₂ := by
        simpa only [Δ, M₂, N₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
      have hPos₂ : Δ ⊢[PRAAx] positivePivots (subMat M₂ zero zero p₂ p₂) p₂ := by
        simpa only [Δ, M₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
          subst_positivePivots, subst_subMat, PTm.subst_zero] using hPos1.shift.shift.wk.wk
      have hsL := (subMat_at (matAdd UD₂ (residual M₂ N₂ p₂) N₂ N₂) zero p₂ p₂ q₂ i j hi hj).eqTrans
        (cell_congr (.eqRefl _) (zero_add i) (.eqRefl _))
      have hma := matAdd_at UD₂ (residual M₂ N₂ p₂) N₂ N₂ i (p₂ + j) hiN hpjN
      have hrz := residual_zero_row_prefix_at M₂ p₂ q₂ p₂ i (p₂ + j) hSym₂ hPos₂ (le_refl p₂) hi hpjN
      have hsR := (subMat_at UD₂ zero p₂ p₂ q₂ i j hi hj).eqTrans
        (cell_congr (.eqRefl _) (zero_add i) (.eqRefl _))
      have hAdd0 := rationalEq_trans (rationalEq_of_eq (hsL.eqTrans hma))
        (ipra_chain rationalEq_trans [
          rationalEq_of_eq (add_rationalEq_congr (rationalEq_refl _) hrz),
          rationalEq_of_eq (add_zero_right _), rationalEq_recode _, rationalEq_of_eq hsR.eqSymm])
      simpa only [Δ, UD₂, M₂, p₂, q₂, N₂, N, i, j, Syn.shift, subst_subMat, subst_matAdd, subst_residual,
        PTm.subst_zero, PTm.subst_add] using hAdd0
    exact ipra_chain matEq_trans [matEq_symm hS, hZero12, hUD12]
  have hRem22 : Γ ⊢[PRAAx]
      matEq (matAdd (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) (subMat (residual M N p) p p q q) q q)
        M22 q q := by
    have hS : Γ ⊢[PRAAx] matEq (subMat (matAdd UD (residual M N p) N N) p p q q) M22 q q :=
      matEq_subMat hNle hNle hFac
    have hUD22 : Γ ⊢[PRAAx] matEq (subMat UD p p q q)
        (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) q q := by
      have s1 := subMat_matMul (Γ := Γ) (transpose U p N) (matMul D U p p N) p p q q N p N hNle hNle
      have t2 := transpose_subMat (Γ := Γ) U p N p q hNle
      have u2 := matMul_subMat_cols (Γ := Γ) D U p p p q N hNle
      exact matEq_trans s1 (matEq_matMul t2 (matEq_symm u2))
    have hSplit : Γ ⊢[PRAAx] matEq
        (matAdd (subMat UD p p q q) (subMat (residual M N p) p p q q) q q)
        (subMat (matAdd UD (residual M N p) N N) p p q q) q q := by
      refine matEq_intro _ _ q q ?_
      let M₂ := Syn.shift (Syn.shift M)
      let p₂ := Syn.shift (Syn.shift p)
      let q₂ := Syn.shift (Syn.shift q)
      let N₂ := p₂ + q₂
      let UD₂ := Syn.shift (Syn.shift UD)
      let i : PTm (n + 2) := var 1
      let j : PTm (n + 2) := var 0
      let Δ := lt j q₂ :: lt i q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hi : Δ ⊢[PRAAx] lt i q₂ := Prf.hyp1
      have hj : Δ ⊢[PRAAx] lt j q₂ := Prf.hyp0
      have hpiN : Δ ⊢[PRAAx] lt (p₂ + i) N₂ := Order.add_lt_add_left p₂ hi
      have hpjN : Δ ⊢[PRAAx] lt (p₂ + j) N₂ := Order.add_lt_add_left p₂ hj
      have hL := (matAdd_at (subMat UD₂ p₂ p₂ q₂ q₂) (subMat (residual M₂ N₂ p₂) p₂ p₂ q₂ q₂) q₂ q₂ i j hi hj).eqTrans
        (add_congr (subMat_at UD₂ p₂ p₂ q₂ q₂ i j hi hj)
          (subMat_at (residual M₂ N₂ p₂) p₂ p₂ q₂ q₂ i j hi hj))
      have hR := (subMat_at (matAdd UD₂ (residual M₂ N₂ p₂) N₂ N₂) p₂ p₂ q₂ q₂ i j hi hj).eqTrans
        (matAdd_at UD₂ (residual M₂ N₂ p₂) N₂ N₂ (p₂ + i) (p₂ + j) hpiN hpjN)
      simpa only [Δ, UD₂, M₂, p₂, q₂, N₂, N, i, j, Syn.shift, subst_matAdd, subst_subMat, subst_residual,
        PTm.subst_add] using rationalEq_of_eq (hL.eqTrans hR.eqSymm)
    exact matEq_trans (matAdd_congr_matEq (matEq_symm hUD22) (matEq_refl _ _ _)) (matEq_trans hSplit hS)
  have hU1Unit : Γ ⊢[PRAAx] matEq U1 (unitFactor M11 p) p p := by
    unfold matEq RationalMatrixAlgebra.matEqRow
    ipra_enter [hi, hj] with [hPos1₂ := hPos1] using
      [U1, U, M11, N, subst_positivePivots, subst_rationalEq, subst_cell, subst_subMat, subst_schurUnitRow,
        subst_unitFactor]
    ipra_scope [i, j] _ Δ shifting [M₂ := M, p₂ := p, q₂ := q]
    have hME := RationalPivotAgreement.residual_eq (le_add_right p₂ q₂)
      (RationalPivotAgreement.leading M₂ p₂) (.orI₂ (positive_pivots_nonzero _ _ hPos1₂)) (le_of_lt hi)
    have hsU := subMat_zero_at (schurUnitRow M₂ (p₂ + q₂) p₂) p₂ p₂ i j hi hj
    have huR := schurUnitRow_at M₂ (p₂ + q₂) p₂ i j hi (le_trans hj (le_add_right p₂ q₂))
    have hRij := matEq_at hME hi hj
    have hPiv := matEq_at hME hi hi
    have hnz11 : Δ ⊢[PRAAx] nonzero (pivot (subMat M₂ zero zero p₂ p₂) p₂ i) :=
      positive_nonzero (positive_pivot_at hPos1₂ hi)
    have hnzM := nonzero_of_rationalEq hnz11 hPiv
    have hDiv := divide_rationalEq_congr hnzM hRij hPiv
    have hUF := unit_factor_cell (subMat M₂ zero zero p₂ p₂) p₂ i j hi hj
    exact rationalEq_trans (rationalEq_of_eq (hsU.eqTrans huR))
      (rationalEq_trans hDiv (rationalEq_of_eq hUF.eqSymm))
  have hUF_NZ : Γ ⊢[PRAAx] nonzero (determinant (unitFactor M11 p) p) :=
    unit_upper_triangular_nonzero (unitFactor M11 p) p
      (unit_factor_upper_triangular M11 p hSym11 (positive_pivots_nonzero M11 p hPos1))
      (unit_factor_unit_diagonal M11 p (positive_pivots_nonzero M11 p hPos1))
  have hU1NZ : Γ ⊢[PRAAx] nonzero (determinant U1 p) :=
    nonzero_of_rationalEq hUF_NZ (determinant_congr_matEq U1 (unitFactor M11 p) p hU1Unit)
  -- Check `M11 * (U1⁻¹ * U2) = M12`, hence `U1⁻¹ * U2 = M11⁻¹ * M12`:
  have hSolve : Γ ⊢[PRAAx] matEq (matMul (ratInv M11 p) M12 p p q) (matMul (ratInv U1 p) U2 p p q) p q := by
    have solve : Γ ⊢[PRAAx] matEq
        (matMul M11 (matMul (ratInv U1 p) U2 p p q) p p q) M12 p q := by
      ipra_mat_mul [hM11_eq, hM12_eq, ratInv_mul_right U1 p hU1NZ]
    ipra_mat_mul [matEq_symm solve, ratInv_mul_left M11 p hM11NZ]
  have hM21T := RationalPositiveDefiniteInverse.symmetric_block hNle hzpN hSym
  have hM21Fac : Γ ⊢[PRAAx] matEq M21 (matMul (matMul (transpose U2 p q) D q p p) U1 q p p) q p := by
    refine matEq_trans hM21T ?_
    refine matEq_trans (transpose_congr_matEq hM12_eq) ?_
    ipra_mat_expr [transpose_diagMat p (pivotSeq M N p)]
  have hQuadSchur : Γ ⊢[PRAAx]
      matEq (matMul (matMul M21 (ratInv M11 p) q p p) M12 q p q)
        (matMul (transpose U2 p q) (matMul D U2 p p q) q p q) q q := by
    ipra_mat_mul [hM21Fac, hSolve, ratInv_mul_right U1 p hU1NZ]
  -- Now conclude `subMat (R(p)) p p q q = M22 - (M21 * M11⁻¹) * M12 = blockSchur M p q`:
  refine matEq_symm (matEq_trans (matSub_congr_matEq (matEq_symm hRem22) hQuadSchur) ?_)
  ipra_mat_expr

private theorem residual_subMat_tail (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (hPosOr : Γ ⊢[PRAAx] positivePivots (blockSchur M p q) q ⋎ positivePivots M (p + q)) :
    Γ ⊢[PRAAx]
      .all (le (var 0) (Syn.shift q) ⟶
        matEq (subMat (residual (Syn.shift M) (Syn.shift p + Syn.shift q) (Syn.shift p + var 0))
            (Syn.shift p) (Syn.shift p) (Syn.shift q) (Syn.shift q))
          (residual (blockSchur (Syn.shift M) (Syn.shift p) (Syn.shift q)) (Syn.shift q) (var 0))
          (Syn.shift q) (Syn.shift q)) := by
  have base := subMat_residual_eq_blockSchur M p q hSym hPos1
  ipra_enter [hs] with [base, hPosOr] using [subst_matEq, subst_residual, subst_blockSchur, subst_subMat,
    subst_positivePivots]
  refine RationalPivotAgreement.residual_slice (le_refl _) base ?_ hs
  exact hPosOr.orE (.orI₂ (positive_pivots_nonzero _ _ Prf.hyp0))
    (.orI₁ (positive_pivots_nonzero _ _ Prf.hyp0))

theorem positivePivots_bordered_mp (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPos1 : Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p)
    (hPosS : Γ ⊢[PRAAx] positivePivots (blockSchur M p q) q) :
    Γ ⊢[PRAAx] positivePivots M (p + q) := by
  unfold positivePivots
  refine .allI (.impI ?_)
  let k : PTm (n + 1) := var 0
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let Δ := lt k (p₁ + q₁) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k (p₁ + q₁) := Prf.hyp0
  have hSym₁ : Δ ⊢[PRAAx] symmetric M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using
      hSym.shift.wk
  have hPos1₁ : Δ ⊢[PRAAx] positivePivots (subMat M₁ zero zero p₁ p₁) p₁ := by
    simpa only [Δ, M₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
      PTm.subst_zero] using hPos1.shift.wk
  have hPosS₁ : Δ ⊢[PRAAx] positivePivots (blockSchur M₁ p₁ q₁) q₁ := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_positivePivots, subst_blockSchur] using
      hPosS.shift.wk
  refine .orE (lt_or_le k p₁) ?_ ?_
  · simpa only [Δ, M₁, p₁, q₁, k, Syn.shift, PTm.subst_add] using
      positive_pivot_sum_lt M₁ p₁ q₁ k hPos1₁.wk Prf.hyp0
  · let ΔR := le p₁ k :: Δ
    have hklt : ΔR ⊢[PRAAx] lt (PTm.monus k p₁) q₁ := Order.monus_lt_of_le_of_lt_add Prf.hyp0 hk.wk
    have hall := residual_subMat_tail (Γ := ΔR) M₁ p₁ q₁ hSym₁.wk hPos1₁.wk (.orI₁ hPosS₁.wk)
    have hm := hall.allE (PTm.monus k p₁)
    simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual, subst_blockSchur,
      subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_add] at hm
    have hME := hm.impE (le_of_lt hklt)
    have hsAt := subMat_at (residual M₁ (p₁ + q₁) (p₁ + PTm.monus k p₁)) p₁ p₁ q₁ q₁
      (PTm.monus k p₁) (PTm.monus k p₁) hklt hklt
    have hkEq : ΔR ⊢[PRAAx] p₁ + PTm.monus k p₁ ≐ k := (eq_add_of_le Prf.hyp0).eqSymm
    have hPivEq := rationalEq_trans
      (rationalEq_of_eq (cell_congr (residual_congr (.eqRefl _) (.eqRefl _) hkEq.eqSymm) hkEq.eqSymm hkEq.eqSymm))
      (rationalEq_trans (rationalEq_of_eq hsAt.eqSymm) (matEq_at hME hklt hklt))
    simpa only [ΔR, Δ, M₁, p₁, q₁, k, Syn.shift, PTm.subst_add, pivot] using
      positive_of_rationalEq (positive_pivot_at hPosS₁.wk hklt) (rationalEq_symm hPivEq)

theorem positivePivots_bordered_mpr (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (hPosM : Γ ⊢[PRAAx] positivePivots M (p + q)) :
    Γ ⊢[PRAAx] positivePivots (subMat M zero zero p p) p ⋏ positivePivots (blockSchur M p q) q := by
  have hPos1 := positivePivots_prefix_of_sum M p q hPosM
  refine .andI hPos1 ?_
  unfold positivePivots
  refine .allI (.impI ?_)
  let s : PTm (n + 1) := var 0
  let M₁ := Syn.shift M
  let p₁ := Syn.shift p
  let q₁ := Syn.shift q
  let Δ := lt s q₁ :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] lt s q₁ := Prf.hyp0
  have hSym₁ : Δ ⊢[PRAAx] symmetric M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_symmetric, PTm.subst_add] using hSym.shift.wk
  have hPos1₁ : Δ ⊢[PRAAx] positivePivots (subMat M₁ zero zero p₁ p₁) p₁ := by
    simpa only [Δ, M₁, p₁, Fm.shift, Syn.shift, subst_positivePivots, subst_subMat,
      PTm.subst_zero] using hPos1.shift.wk
  have hPosM₁ : Δ ⊢[PRAAx] positivePivots M₁ (p₁ + q₁) := by
    simpa only [Δ, M₁, p₁, q₁, Fm.shift, Syn.shift, subst_positivePivots, PTm.subst_add] using
      hPosM.shift.wk
  have hall := residual_subMat_tail M₁ p₁ q₁ hSym₁ hPos1₁ (.orI₂ hPosM₁)
  have hm := hall.allE s
  simp only [Fm.subst_imp, subst_le, subst_matEq, subst_subMat, subst_residual, subst_blockSchur,
    subst_inst_shift, Syn.subst_var, Syn.inst_zero, PTm.subst_add] at hm
  have hME := hm.impE (le_of_lt hs)
  have hsAt := subMat_at (residual M₁ (p₁ + q₁) (p₁ + s)) p₁ p₁ q₁ q₁ s s hs hs
  have hEq := rationalEq_trans (rationalEq_of_eq hsAt.eqSymm) (matEq_at hME hs hs)
  have hPivM := positive_pivot_at hPosM₁ (Order.add_lt_add_left p₁ hs)
  simpa only [Δ, M₁, p₁, q₁, s, Syn.shift, PTm.subst_add, subst_blockSchur, pivot] using
    positive_of_rationalEq hPivM hEq

theorem positivePivots_bordered (M p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q)) :
    Γ ⊢[PRAAx]
      Fm.iff (positivePivots (subMat M zero zero p p) p ⋏ positivePivots (blockSchur M p q) q)
        (positivePivots M (p + q)) :=
  .andI (.impI (positivePivots_bordered_mp M p q hSym.wk Prf.hyp0.andE₁ Prf.hyp0.andE₂))
    (.impI (positivePivots_bordered_mpr M p q hSym.wk Prf.hyp0))

/-! ## Section 1 (Batch 2): Columns, Orthogonal Residuals, Bordered Gram Pivots, and Full-Rank Completion -/

theorem subMat_hcat_left (A B M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M P Q) zero zero M P) A M P :=
  RationalLocalDefect.matEq_subMat_hcat_left A B M P Q

theorem subMat_hcat_right (A B M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M P Q) zero P M Q) B M Q :=
  RationalLocalDefect.matEq_subMat_hcat_right A B M P Q

theorem subMat_vcat_top (A B P Q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B P Q N) zero zero P N) A P N :=
  RationalLocalDefect.matEq_subMat_vcat_top A B P Q N

theorem subMat_vcat_bot (A B P Q N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (vcatMat A B P Q N) P zero Q N) B Q N :=
  RationalLocalDefect.matEq_subMat_vcat_bot A B P Q N

theorem subMat_full (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat A zero zero M N) A M N := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hi, hj] using [subst_rationalEq, subst_cell, subst_subMat, PTm.subst_zero]
  exact rationalEq_of_eq (subMat_zero_at _ _ _ _ _ hi hj)

theorem positivePivots_congr {A A' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m')
    (hPos : Γ ⊢[PRAAx] positivePivots A m) :
    Γ ⊢[PRAAx] positivePivots A' m' := by
  ipra_eqSubsts (positivePivots (var 0) (var 1) : Fm PTm 2) with [hA, hm] from hPos using
    [subst_positivePivots]

theorem metricGram_congr_cols {G V m r r' : PTm n}
    (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] metricGram G V m r ≐ metricGram G V m r' := by
  ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl G, .eqRefl V, .eqRefl m, hr] using [subst_metricGram]

open RationalGramPullback (metricGram_congr_matEq metricGram_nonzero_factors)

open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)

theorem positivePivots_one_iff (S : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (positivePivots S one) (positive (cell S zero zero)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hp := positive_pivot_at (Prf.hyp0 : (positivePivots S one :: Γ) ⊢[PRAAx] positivePivots S one)
      (zero_lt_one (Γ := positivePivots S one :: Γ))
    have hEq := cell_congr (residual_zero (Γ := positivePivots S one :: Γ) S one) (.eqRefl zero) (.eqRefl zero)
    exact positive_congr hEq hp
  · refine .allI (.impI ?_)
    let k : PTm (n + 1) := var 0
    let S₁ := Syn.shift S
    let Δ := lt k (Syn.shift (one : PTm n)) :: (positive (cell S zero zero) :: Γ).map Fm.shift
    have hk0 : Δ ⊢[PRAAx] k ≐ zero := by
      have hlt : Δ ⊢[PRAAx] lt k one := by
        simpa only [Δ, shift_one_eq] using Prf.hyp0
      exact Order.eq_zero_of_lt_one hlt
    have hP0 : Δ ⊢[PRAAx] positive (cell S₁ zero zero) := by
      simpa only [Δ, S₁, Fm.shift, Syn.shift, subst_positive, subst_cell, PTm.subst_zero] using
        (Prf.hyp0 : (positive (cell S zero zero) :: Γ) ⊢[PRAAx] positive (cell S zero zero)).shift.wk
    have hEq : Δ ⊢[PRAAx] cell S₁ zero zero ≐ pivot S₁ (Syn.shift (one : PTm n)) k := by
      have hr0 := residual_zero (Γ := Δ) S₁ (Syn.shift (one : PTm n))
      have hrk := residual_congr (.eqRefl S₁) (.eqRefl (Syn.shift (one : PTm n))) hk0.eqSymm
      have hc := cell_congr (hr0.eqSymm.eqTrans hrk) hk0.eqSymm hk0.eqSymm
      exact hc
    simpa only [Δ, S₁, k, Syn.shift] using positive_congr hEq hP0

/-- Extract column `j` of an `m`-row matrix `W` as an `m × 1` column vector. -/
def colVec (W m j : PTm n) : PTm n := subMat W zero j m one

ipra_subst colVec [subst_subMat, PTm.subst_zero, PTm.subst_succ]

theorem colVec_at (W m j i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (colVec W m j) i zero ≐ cell W i j :=
  (subMat_at W zero j m one i zero hi zero_lt_one).eqTrans
    (cell_congr (.eqRefl W) (zero_add i) (add_zero j))

theorem colVec_congr_matEq {W W' m N j : PTm n}
    (hW : Γ ⊢[PRAAx] matEq W W' m N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (colVec W m j) (colVec W' m j) m one :=
  matEq_subMat (le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m))
    (le_congr (succ_eq_add_one j) (.eqRefl N) hj) hW

/-- Append column vector `w` (`m × 1`) to matrix `V` (`m × r`), producing an `m × (r + 1)` matrix. -/
def appendCol (V w m r : PTm n) : PTm n := hcatMat V w m r one

ipra_subst appendCol [subst_hcatMat, PTm.subst_succ, PTm.subst_zero]

private theorem subMat_cols_succ (V m k : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat V zero zero m (succ k))
      (appendCol (subMat V zero zero m k) (colVec V m k) m k) m (succ k) := by
  ipra_rw [succ_eq_add_one k] using [subst_matEq, subst_subMat]
  exact RationalLocalDefect.matEq_subMat_hcat V zero zero m k one (zero_add k)

/-- Orthogonal residual `(I_m - P_{V,G}) w` of `w` (`m × 1`) relative to `V` (`m × r`) in metric `G`. -/
def orthResidual (G V w m r : PTm n) : PTm n :=
  matMul (metricComplementProjector G V m r) w m m one

ipra_subst orthResidual [subst_matMul, subst_metricComplementProjector, PTm.subst_succ, PTm.subst_zero]

/-- Squared `G`-norm `uᵀ G u` of the orthogonal residual `u = orthResidual G V w m r`. -/
def orthResidualNormSq (G V w m r : PTm n) : PTm n :=
  quadForm G (orthResidual G V w m r) m

ipra_subst orthResidualNormSq [subst_quadForm, subst_orthResidual]

theorem quadForm_pos_or_zero (G v m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric G m) (hPos : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] positive (quadForm G v m) ⋎ rationalEq (quadForm G v m) scalarZero :=
  .orE (quadForm_pos_or_vecZero G v m hSym hPos)
    (.orI₂ ((quadForm_zero_iff_vecZero G v m hSym.wk hPos.wk).iffMpr Prf.hyp0))
    (.orI₁ Prf.hyp0)

private theorem metricProjector_eq_explicit (G V m r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricProjector G V m r)
      (matMul V (matMul (ratInv (metricGram G V m r) r) (matMul (transpose V m r) G r m m) r r m) m r m)
      m m := by
  unfold metricProjector
  ipra_mat_mul

open RationalGramPrefix (metric_gram_block_code)

/-- Appending a block of columns gives the Gram matrix of its orthogonal
residual as the Schur complement. Only the first block needs an inverse. -/
theorem blockSchur_metricGram_hcat (G V W m r s : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] blockSchur (metricGram G (hcatMat V W m r s) m (r + s)) r s ≐
      metricGram G (matMul (metricComplementProjector G V m r) W m m s) m s := by
  let M := metricGram G (hcatMat V W m r s) m (r + s)
  let Q := metricComplementProjector G V m r
  have top := le_congr (zero_add r).eqSymm (.eqRefl _) (le_add_right (Γ := Γ) r s)
  have bot := le_refl (Γ := Γ) (r + s)
  have left := subMat_hcat_left (Γ := Γ) V W m r s
  have right := subMat_hcat_right (Γ := Γ) V W m r s
  have h11 := matEq_of_eq (M := r) (N := r) (metric_gram_block_code G top top left left)
  have nz : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero r r) r) :=
    nonzero_of_rationalEq hGramNZ (determinant_congr_matEq _ _ r h11)
  have inv := ratInv_congr_matEq h11 nz
  have compare : Γ ⊢[PRAAx] matEq (blockSchur M r s) (metricGram G (matMul Q W m m s) m s) s s := by
    refine matEq_trans (matSub_congr_matEq (matEq_of_eq (metric_gram_block_code G bot bot right right))
      (matEq_matMul (matEq_matMul (matEq_of_eq (metric_gram_block_code G bot top right left)) inv)
        (matEq_of_eq (metric_gram_block_code G top bot left right)))) ?_
    -- Self-adjointness and idempotence remove one copy of Q.
    refine matEq_trans (B := matMul (matMul (transpose W m s) G s m m)
      (matMul Q W m m s) s m s) ?_ ?_
    · unfold Q metricComplementProjector metricProjector
      ipra_mat_expr
    · unfold metricGram
      ipra_mat_mul [transpose_matMul Q W m m s,
        matEq_symm (metricComplement_self_adjoint G V m r hGsym hGramNZ),
        metricComplement_idempotent G V m r hGramNZ]
  exact RationalMatrixAlgebra.table_code (RationalBlockTriangular.wellFormedRect_matAdd _ _ _ _)
    (RationalMatrixAlgebra.wellFormedRect_matMul _ _ _ _ _) compare

/-- A block of new columns preserves positive pivots exactly when the old
columns and the residuals of the new columns both have positive pivots. -/
theorem gram_hcat_positivePivots_iff (G V W m r s : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric G m) :
    Γ ⊢[PRAAx] Fm.iff
      (positivePivots (metricGram G (hcatMat V W m r s) m (r + s)) (r + s))
      (positivePivots (metricGram G V m r) r ⋏ positivePivots
        (metricGram G (matMul (metricComplementProjector G V m r) W m m s) m s) s) := by
  let A := hcatMat V W m r s
  have top := le_congr (zero_add r).eqSymm (.eqRefl _) (le_add_right (Γ := Γ) r s)
  have left := subMat_hcat_left (Γ := Γ) V W m r s
  have h11 := matEq_of_eq (M := r) (N := r) (metric_gram_block_code G top top left left)
  have split := positivePivots_bordered (metricGram G A m (r + s)) r s
    (metricGram_symmetric G A m (r + s) hs)
  have sym := metricGram_symmetric G V m r hs
  refine .andI ?_ ?_
  · ipra_enter [h] with [split, h11, sym, hs]
    have both := split.iffMpr h
    have old := positivePivots_congr_matEq h11 both.andE₁
    have nz := symmetric_positive_nonzero _ _ sym old
    exact .andI old (positivePivots_congr
      (blockSchur_metricGram_hcat G V W m r s hs nz) (.eqRefl _) both.andE₂)
  · ipra_enter [h] with [split, h11, sym, hs]
    apply split.iffMp
    have nz := symmetric_positive_nonzero _ _ sym h.andE₁
    exact .andI (positivePivots_congr_matEq (matEq_symm h11) h.andE₁)
      (positivePivots_congr
        (blockSchur_metricGram_hcat G V W m r s hs nz).eqSymm (.eqRefl _) h.andE₂)

theorem blockSchur_metricGram_appendCol (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (blockSchur (metricGram G (appendCol V w m r) m (r + one)) r one) zero zero)
      (orthResidualNormSq G V w m r) := by
  exact rationalEq_of_eq (cell_congr (blockSchur_metricGram_hcat G V w m r one hGsym hGramNZ)
    (.eqRefl _) (.eqRefl _))

theorem gram_appendCol_positivePivots (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (appendCol V w m r) m (r + one)) (r + one) := by
  exact (gram_hcat_positivePivots_iff G V w m r one hGsym).iffMpr
    (.andI hGramPos ((positivePivots_one_iff _).iffMpr hResPos))

theorem gram_appendCol_positivePivots_succ (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (appendCol V w m r) m (succ r)) (succ r) :=
  positivePivots_congr (metricGram_congr_cols (succ_eq_add_one r).eqSymm) (succ_eq_add_one r).eqSymm
    (gram_appendCol_positivePivots G V w m r hGsym hGramPos hResPos)

/-- Expansion coefficients `(Vᵀ G V)⁻¹ Vᵀ G w` (`r × 1`) expressing `P_{V,G} w = V * spanCoeff`. -/
def spanCoeff (G V w m r : PTm n) : PTm n :=
  matMul (ratInv (metricGram G V m r) r) (matMul (transpose V m r) (matMul G w m m one) r m one) r r one

ipra_subst spanCoeff [subst_matMul, subst_ratInv, subst_metricGram, subst_transpose]

/-- The projection is the linear combination with the computed coefficients.
Both sides are generated products, so the codes themselves agree. -/
theorem metricProjector_mul_spanCoeff (G V w m r : PTm n) :
    Γ ⊢[PRAAx] matMul (metricProjector G V m r) w m m one ≐
      matMul V (spanCoeff G V w m r) m r one := by
  unfold metricProjector spanCoeff
  ipra_mat_mul

theorem orthResidualNormSq_zero_implies_in_span (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m r) r))
    (hz : Γ ⊢[PRAAx] rationalEq (orthResidualNormSq G V w m r) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul V (spanCoeff G V w m r) m r one) w m one := by
  have _ := hGramNZ
  let u := orthResidual G V w m r
  have hVec : Γ ⊢[PRAAx] vecZero u m :=
    (quadForm_zero_iff_vecZero G u m hGsym hGpos).iffMp hz
  have huZero : Γ ⊢[PRAAx] matEq u (zeroMat m one) m one :=
    vecZero_matEq hVec
  have res : Γ ⊢[PRAAx] matEq u
      (matSub w (matMul (metricProjector G V m r) w m m one) m one) m one := by
    unfold u orthResidual metricComplementProjector
    ipra_mat_expr
  have fix := matEq_of_matSub_zero (matEq_trans (matEq_symm res) huZero)
  ipra_rw [(metricProjector_mul_spanCoeff G V w m r).eqSymm] using [subst_matEq]
  exact matEq_symm fix

theorem metricProjector_eq_id_of_full_rank (G V m : PTm n)
    (hGramNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m m) m)) :
    Γ ⊢[PRAAx] matEq (metricProjector G V m m) (identityMat m) m m := by
  have hVnz := (metricGram_nonzero_factors hGramNZ).andE₂
  have hPV : Γ ⊢[PRAAx] matEq (matMul (metricProjector G V m m) V m m m) V m m :=
    metricProjector_mul_V G V m m hGramNZ
  have hVInv := ratInv_mul_right V m hVnz
  have s1 := matEq_symm (matMul_id_right (Γ := Γ) (metricProjector G V m m) m m)
  have s2 := matMul_congr_right (metricProjector G V m m) m m m (matEq_symm hVInv)
  have s3 := matEq_symm (matMul_assoc (Γ := Γ) (metricProjector G V m m) V (ratInv V m) m m m m)
  have s4 := matMul_congr_left (ratInv V m) m m m hPV
  exact ipra_chain matEq_trans [s1, s2, s3, s4, hVInv]

theorem metricProjector_eq_id_of_gram_pos (G V m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m m) m) :
    Γ ⊢[PRAAx] matEq (metricProjector G V m m) (identityMat m) m m :=
  metricProjector_eq_id_of_full_rank G V m
    (symmetric_positive_nonzero (metricGram G V m m) m (metricGram_symmetric G V m m hGsym) hGramPos)

/-- Bounded formula encoding positivity of a rational expression. -/
def positiveB {k : ℕ} (x : PTm k) : BFm k :=
  .lt (numeratorOf x).neg (numeratorOf x).pos

/-- Bounded formula encoding `positivePivots M m`. -/
def positivePivotsB {k : ℕ} (M m : PTm k) : BFm k :=
  .all m (positiveB (pivot (Syn.shift M) (Syn.shift m) (var 0)))

private theorem formula_positivePivotsB {k : ℕ} (M m : PTm k) :
    formula (positivePivotsB M m) = positivePivots M m := rfl

private theorem zero_row_subIdentity_mul (r k c : PTm n) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (subMat (identityMat r) zero zero r k) c r k one) k zero) scalarZero := by
  refine rationalEq_of_eq (matMul_cell_zero hk zero_lt_one ?_)
  ipra_enter [hj] with [hk] using [subst_subMat, subst_identityMat]
  ipra_scope j _ _ shifting [r, k]
  have hzero := (subMat_zero_at (identityMat r') r' k' k' j hk hj).eqTrans
    (identityMat_off r' k' j hk (Order.lt_trans hj hk) (Order.ne_symm (Common.ne_of_lt hj)))
  exact (multiply_congr hzero (.eqRefl _)).eqTrans (multiply_zero_left _)

theorem positivePivots_metricGram_of_leftInv (G L V m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hLeft : Γ ⊢[PRAAx] matEq (matMul L V r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r := by
  let G₁ := Syn.shift G
  let L₁ := Syn.shift L
  let V₁ := Syn.shift V
  let m₁ := Syn.shift m
  let r₁ := Syn.shift r
  let invFm : Fm PTm (n + 1) :=
    le (var 0) r₁ ⟶
      positivePivots (metricGram G₁ (subMat V₁ zero zero m₁ (var 0)) m₁ (var 0)) (var 0)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, G₁, L₁, V₁, m₁, r₁]
      ipra_ind_simp [subst_le, subst_positivePivots, subst_metricGram, subst_subMat,
        PTm.subst_zero, subst_inst_shift]
      exact .impI (positivePivots_zero _)
    · dsimp only [invFm, G₁, L₁, V₁, m₁, r₁]
      ipra_ind_simp [subst_le, subst_positivePivots, subst_metricGram, subst_subMat,
        PTm.subst_zero, subst_repl_shift]
      refine .impI ?_
      let k : PTm (n + 1) := var 0
      let Δ := lt k r₁ :: invFm :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] lt k r₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] positivePivots (metricGram G₁ (subMat V₁ zero zero m₁ k) m₁ k) k :=
        Prf.hyp1.impE (le_of_lt hk)
      have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hGsym.shift.wk.wk
      have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hGpos.shift.wk.wk
      have hLeft₁ : Δ ⊢[PRAAx] matEq (matMul L₁ V₁ r₁ m₁ r₁) (identityMat r₁) r₁ r₁ := by
        simpa only [Δ, L₁, V₁, r₁, m₁, Fm.shift, Syn.shift, subst_matEq, subst_matMul,
          subst_identityMat] using hLeft.shift.wk.wk
      let Vk := subMat V₁ zero zero m₁ k
      let vk := colVec V₁ m₁ k
      let Vnext := appendCol Vk vk m₁ k
      have hVsucc : Δ ⊢[PRAAx] matEq (subMat V₁ zero zero m₁ (succ k)) Vnext m₁ (succ k) :=
        subMat_cols_succ V₁ m₁ k
      have hGsucc : Δ ⊢[PRAAx]
          matEq (metricGram G₁ (subMat V₁ zero zero m₁ (succ k)) m₁ (succ k))
            (metricGram G₁ Vnext m₁ (succ k)) (succ k) (succ k) :=
        metricGram_congr_matEq (matEq_refl G₁ m₁ m₁) hVsucc
      refine .orE (quadForm_pos_or_zero G₁ (orthResidual G₁ Vk vk m₁ k) m₁ hGsym₁ hGpos₁) ?_ ?_
      · have hResPos : (positive (quadForm G₁ (orthResidual G₁ Vk vk m₁ k) m₁) :: Δ) ⊢[PRAAx]
            positive (orthResidualNormSq G₁ Vk vk m₁ k) := Prf.hyp0
        have hPosNext := gram_appendCol_positivePivots_succ G₁ Vk vk m₁ k hGsym₁.wk ih.wk hResPos
        exact positivePivots_congr_matEq (matEq_symm hGsucc.wk) hPosNext
      · let ΔZ := rationalEq (quadForm G₁ (orthResidual G₁ Vk vk m₁ k) m₁) scalarZero :: Δ
        have hGramNZ : ΔZ ⊢[PRAAx] nonzero (determinant (metricGram G₁ Vk m₁ k) k) :=
          symmetric_positive_nonzero (metricGram G₁ Vk m₁ k) k
            (metricGram_symmetric G₁ Vk m₁ k hGsym₁.wk) ih.wk
        have hz : ΔZ ⊢[PRAAx] rationalEq (orthResidualNormSq G₁ Vk vk m₁ k) scalarZero := Prf.hyp0
        have hSpan := orthResidualNormSq_zero_implies_in_span G₁ Vk vk m₁ k
          hGsym₁.wk hGpos₁.wk hGramNZ hz
        let c := spanCoeff G₁ Vk vk m₁ k
        have hMulL := matMul_congr_right L₁ r₁ m₁ one hSpan
        have hAssoc : ΔZ ⊢[PRAAx]
            matEq (matMul (matMul L₁ Vk r₁ m₁ k) c r₁ k one) (matMul L₁ vk r₁ m₁ one) r₁ one :=
          matEq_trans (matMul_assoc L₁ Vk c r₁ m₁ k one) hMulL
        have hLeSucc : ΔZ ⊢[PRAAx] le (k + one) r₁ :=
          le_congr (succ_eq_add_one k) (.eqRefl r₁) hk.wk
        have hLvk : ΔZ ⊢[PRAAx] matEq (matMul L₁ vk r₁ m₁ one) (colVec (identityMat r₁) r₁ k) r₁ one :=
          matEq_trans (matMul_subMat_cols L₁ V₁ r₁ m₁ k one r₁ hLeSucc)
            (colVec_congr_matEq hLeft₁.wk hk.wk)
        have hOne : ΔZ ⊢[PRAAx] rationalEq (cell (matMul L₁ vk r₁ m₁ one) k zero) scalarOne :=
          rationalEq_trans (matEq_at hLvk hk.wk zero_lt_one)
            (rationalEq_of_eq ((colVec_at (identityMat r₁) r₁ k k hk.wk).eqTrans
              (identityMat_diag r₁ k k hk.wk hk.wk (.eqRefl k))))
        have hLek : ΔZ ⊢[PRAAx] le (zero + k) r₁ :=
          le_congr (zero_add k).eqSymm (.eqRefl r₁) (le_of_lt hk.wk)
        have hLVk : ΔZ ⊢[PRAAx] matEq (matMul L₁ Vk r₁ m₁ k) (subMat (identityMat r₁) zero zero r₁ k) r₁ k :=
          matEq_trans (matMul_subMat_cols L₁ V₁ r₁ m₁ zero k r₁ hLek)
            (matEq_subMat (le_congr (zero_add r₁).eqSymm (.eqRefl r₁) (le_refl r₁)) hLek hLeft₁.wk)
        have hZeroRow := zero_row_subIdentity_mul (Γ := ΔZ) r₁ k c hk.wk
        have hZero := rationalEq_trans (matEq_at (matMul_congr_left c r₁ k one hLVk) hk.wk zero_lt_one) hZeroRow
        have hOneZero : ΔZ ⊢[PRAAx] rationalEq scalarOne scalarZero :=
          ipra_chain rationalEq_trans [rationalEq_symm hOne,
            rationalEq_symm (matEq_at hAssoc hk.wk zero_lt_one), hZero]
        exact not_nonzero_of_rationalEq_zero hOneZero scalar_one_nonzero
  have hr := hall.allE r
  simp only [invFm, G₁, L₁, V₁, m₁, r₁, Fm.subst_imp, subst_le, subst_positivePivots,
    subst_metricGram, subst_subMat, PTm.subst_zero, subst_inst_shift, Syn.subst_var, Syn.inst_zero] at hr
  have hSubPos := hr.impE (le_refl r)
  have hFull := metricGram_congr_matEq (matEq_refl (Γ := Γ) G m m) (subMat_full V m r)
  exact positivePivots_congr_matEq hFull hSubPos

export RationalGramPullback (matEq_gramMatrix_metricGram)

theorem positivePivots_gramMatrix_of_nonzero_det (G B m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hBnz : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] positivePivots (gramMatrix G B m) m :=
  positivePivots_metricGram_of_leftInv G (ratInv B m) B m m hGsym hGpos (ratInv_mul_left B m hBnz)

/-! ## Section 2: `G`-Orthogonal Projector Uniqueness and Subspace Algebra -/

theorem orthProjector_congr_matEq {G P P' m : PTm n}
    (hPP' : Γ ⊢[PRAAx] matEq P P' m m) (hP : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] orthProjector G P' m :=
  .andI (ipra_chain matEq_trans [matEq_matMul (matEq_symm hPP') (matEq_symm hPP'), hP.andE₁,
    hPP']) (selfAdjoint_congr_matEq hPP' hP.andE₂)

theorem orthProjector_absorb_right_of_left (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m) :
    Γ ⊢[PRAAx] matEq (matMul Q P m m m) Q m m :=
  selfAdjoint_reverse_product (symmetric_positive_nonzero G m hGsym hGpos)
    hP.andE₂ hQ.andE₂ hQ.andE₂ hPQ

theorem orthProjector_absorb_left_of_right (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hQP : Γ ⊢[PRAAx] matEq (matMul Q P m m m) Q m m) :
    Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m :=
  selfAdjoint_reverse_product (symmetric_positive_nonzero G m hGsym hGpos)
    hQ.andE₂ hP.andE₂ hQ.andE₂ hQP

theorem orthProjector_eq_of_mutual_absorb (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m)
    (hQP : Γ ⊢[PRAAx] matEq (matMul Q P m m m) P m m) :
    Γ ⊢[PRAAx] matEq P Q m m :=
  matEq_trans (matEq_symm hQP) (orthProjector_absorb_right_of_left G P Q m hGsym hGpos hP hQ hPQ)

theorem orthProjector_sub_of_absorb (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m) :
    Γ ⊢[PRAAx]
      orthProjector G (matSub P Q m m) m ⋏
      matEq (matMul (matSub P Q m m) Q m m m) (zeroMat m m) m m ⋏
      matEq (matMul Q (matSub P Q m m) m m m) (zeroMat m m) m m := by
  have hQP := orthProjector_absorb_right_of_left G P Q m hGsym hGpos hP hQ hPQ
  refine .andI (.andI ?_ (selfAdjoint_sub hP.andE₂ hQ.andE₂)) (.andI ?_ ?_) <;>
    ipra_mat_expr [hP.andE₁, hQ.andE₁, hPQ, hQP]

theorem matMul_fixed_cols {P V W m ncols j k : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul P V m m ncols) V m ncols)
    (bound : Γ ⊢[PRAAx] le (j + k) ncols)
    (cols : Γ ⊢[PRAAx] matEq (subMat V zero j m k) W m k) :
    Γ ⊢[PRAAx] matEq (matMul P W m m k) W m k := by
  have rows : Γ ⊢[PRAAx] le (zero + m) m :=
    le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)
  exact ipra_chain matEq_trans [matMul_congr_right P m m k (matEq_symm cols),
    matMul_subMat_cols P V m m j k ncols bound, matEq_subMat rows bound h, cols]

theorem metricProjector_prefix_absorb (G V1 V2 m p q : PTm n)
    (hGram12NZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G (hcatMat V1 V2 m p q) m (p + q)) (p + q))) :
    Γ ⊢[PRAAx] matEq
      (matMul (metricProjector G (hcatMat V1 V2 m p q) m (p + q)) (metricProjector G V1 m p) m m m)
      (metricProjector G V1 m p) m m := by
  let V := hcatMat V1 V2 m p q
  let P12 := metricProjector G V m (p + q)
  have hPV : Γ ⊢[PRAAx] matEq (matMul P12 V m m (p + q)) V m (p + q) :=
    metricProjector_mul_V G V m (p + q) hGram12NZ
  have hzp : Γ ⊢[PRAAx] le (zero + p) (p + q) :=
    le_congr (zero_add p).eqSymm (.eqRefl (p + q)) (le_add_right p q)
  exact metricProjector_fixed_by G (matMul_fixed_cols hPV hzp (subMat_hcat_left V1 V2 m p q))

theorem metricProjector_suffix_absorb (G V1 V2 m p q : PTm n)
    (hGram12NZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G (hcatMat V1 V2 m p q) m (p + q)) (p + q))) :
    Γ ⊢[PRAAx] matEq
      (matMul (metricProjector G (hcatMat V1 V2 m p q) m (p + q)) (metricProjector G V2 m q) m m m)
      (metricProjector G V2 m q) m m := by
  let V := hcatMat V1 V2 m p q
  let P12 := metricProjector G V m (p + q)
  have hPV : Γ ⊢[PRAAx] matEq (matMul P12 V m m (p + q)) V m (p + q) :=
    metricProjector_mul_V G V m (p + q) hGram12NZ
  have hpq : Γ ⊢[PRAAx] le (p + q) (p + q) := le_refl (p + q)
  exact metricProjector_fixed_by G (matMul_fixed_cols hPV hpq (subMat_hcat_right V1 V2 m p q))

theorem orthProjector_zero_comm (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ0 : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul Q P m m m) (zeroMat m m) m m :=
  selfAdjoint_reverse_product (symmetric_positive_nonzero G m hGsym hGpos)
    hP.andE₂ hQ.andE₂ (selfAdjoint_zero G m) hPQ0

theorem orthProjector_sum_orthogonal (G P Q m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hP : Γ ⊢[PRAAx] orthProjector G P m) (hQ : Γ ⊢[PRAAx] orthProjector G Q m)
    (hPQ0 : Γ ⊢[PRAAx] matEq (matMul P Q m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] orthProjector G (matAdd P Q m m) m := by
  have hQP0 := orthProjector_zero_comm G P Q m hGsym hGpos hP hQ hPQ0
  refine .andI ?_ (selfAdjoint_add hP.andE₂ hQ.andE₂)
  ipra_mat_expr [hP.andE₁, hQ.andE₁, hPQ0, hQP0]

/-! ## Section 3: Primitive-Recursive Column-Block Absorption and Kernel-Complement Projector -/

/-- Characteristic indicator `1` if `0 < x` (rationally), `0` otherwise. -/
def isPos (x : PTm n) : PTm n :=
  isLt (numeratorOf x).neg (numeratorOf x).pos

ipra_subst isPos [subst_isLt, numeratorOf, subst_fstT, subst_sndT]

theorem isPos_of_positive {x : PTm n} (h : Γ ⊢[PRAAx] positive x) :
    Γ ⊢[PRAAx] isPos x ≐ one :=
  isLt_of_lt h

theorem isPos_of_nonpos {x : PTm n}
    (h : Γ ⊢[PRAAx] le (numeratorOf x).pos (numeratorOf x).neg) :
    Γ ⊢[PRAAx] isPos x ≐ zero :=
  isLt_of_le h

theorem isPos_of_rationalEq_zero {x : PTm n} (h : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] isPos x ≐ zero :=
  .orE (lt_or_le (numeratorOf x).neg (numeratorOf x).pos)
    (not_positive_of_rationalEq_zero h.wk Prf.hyp0)
    (isPos_of_nonpos Prf.hyp0)

/-- Constant `1 × 1` matrix with `(0, 0)` entry equal to `c`. -/
def const1x1 (c : PTm n) : PTm n := table (var 2) one one c

ipra_subst const1x1 [subst_table, PTm.subst_succ, PTm.subst_zero]

theorem const1x1_at (c : PTm n) : Γ ⊢[PRAAx] cell (const1x1 c) zero zero ≐ c := by
  refine (table_lookup (var 2) one one c zero zero zero_lt_one zero_lt_one).eqTrans ?_
  simp only [inst3, Syn.subst_var, Matrix.cons_val_two]
  exact .eqRefl c

theorem metricProjector_zero_cols (G K m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricProjector G K m zero) (zeroMat m m) m m := by
  have hP := metricProjector_eq_explicit (Γ := Γ) G K m zero
  have hZ := matMul_zero_inner (Γ := Γ) K
    (matMul (ratInv (metricGram G K m zero) zero) (matMul (transpose K m zero) G zero m m) zero zero m) m m
  exact matEq_trans hP hZ

private theorem appendCol_prefix (V w m r : PTm n) :
    Γ ⊢[PRAAx] matEq (appendCol V w m r) V m r :=
  matEq_trans (matEq_symm (subMat_full _ m r)) (subMat_hcat_left V w m r one)

private theorem colVec_appendCol_left (V w m r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] matEq (colVec (appendCol V w m r) m j) (colVec V m j) m one :=
  colVec_congr_matEq (appendCol_prefix V w m r) hj

private theorem colVec_appendCol_right (V w m r : PTm n) :
    Γ ⊢[PRAAx] matEq (colVec (appendCol V w m r) m r) w m one :=
  subMat_hcat_right V w m r one

theorem metricProjector_congr_cols {G V m r r' : PTm n} (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] metricProjector G V m r ≐ metricProjector G V m r' := by
  ipra_congr (metricProjector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl G, .eqRefl V, .eqRefl m, hr] using [subst_metricProjector]

private theorem positive_metricGram_1x1 {G u m : PTm n}
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (huPos : Γ ⊢[PRAAx] positive (quadForm G u m)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G u m one) one ⋏
      nonzero (determinant (metricGram G u m one) one) := by
  have hp : Γ ⊢[PRAAx] positive (cell (metricGram G u m one) zero zero) := by
    unfold metricGram
    exact huPos
  have hPos : Γ ⊢[PRAAx] positivePivots (metricGram G u m one) one :=
    (positivePivots_one_iff (metricGram G u m one)).iffMpr hp
  have hNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G u m one) one) :=
    symmetric_positive_nonzero (metricGram G u m one) one (metricGram_symmetric G u m one hGsym) hPos
  exact .andI hPos hNZ

/-- A map which fixes the image of `Q` fixes every column fixed by `Q`. -/
theorem matMul_fixed_of_absorb {P Q X m k : PTm n}
    (absorb : Γ ⊢[PRAAx] matEq (matMul P Q m m m) Q m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul Q X m m k) X m k) :
    Γ ⊢[PRAAx] matEq (matMul P X m m k) X m k :=
  ipra_chain matEq_trans [matMul_congr_right P m m k (matEq_symm fixed),
    matMul_replace_left X k absorb, fixed]

private theorem orthResidual_of_orthogonal {G K u m r : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul (metricProjector G K m r) u m m one) (zeroMat m one) m one) :
    Γ ⊢[PRAAx] matEq (orthResidual G K u m r) u m one := by
  unfold orthResidual metricComplementProjector
  ipra_mat_expr [h]

/-- A projector absorbed on the right kills the orthogonal residual. -/
private theorem zero_residual_of_absorb {P G V m r : PTm n} (w : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul P (metricProjector G V m r) m m m) P m m) :
    Γ ⊢[PRAAx] matEq (matMul P (orthResidual G V w m r) m m one) (zeroMat m one) m one := by
  unfold orthResidual metricComplementProjector
  ipra_mat_expr [h]

/-- Extend the basis by `w` and the projector by its residual line.
Any representative `u` of that residual works. Keep the two fixed-image
identities needed when extending a basis one column at a time. -/
theorem metricProjector_appendCol_of_residual (G V w u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (huPos : Γ ⊢[PRAAx] positive (quadForm G u m))
    (hu : Γ ⊢[PRAAx] matEq (orthResidual G V w m r) u m one) :
    let V' := appendCol V w m r
    let PV := metricProjector G V m r
    let Pu := metricProjector G u m one
    Γ ⊢[PRAAx] positivePivots (metricGram G V' m (succ r)) (succ r) ⋏
      matEq (metricProjector G V' m (succ r)) (matAdd PV Pu m m) m m ⋏
      matEq (matMul (metricProjector G V' m (succ r)) PV m m m) PV m m ⋏
      matEq (matMul (metricProjector G V' m (succ r)) w m m one) w m one := by
  intro V' PV Pu
  ipra_rw [succ_eq_add_one r] using
    [subst_positivePivots, subst_metricGram, subst_matEq, subst_matMul, subst_metricProjector]
  let P := metricProjector G V' m (r + one)
  have hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r) :=
    positive_of_rationalEq huPos (rationalEq_symm (quadForm_congr_vec hu))
  have hPos := gram_appendCol_positivePivots G V w m r hGsym hGramPos hResPos
  have hGramNZ := symmetric_positive_nonzero _ _ (metricGram_symmetric G V m r hGsym) hGramPos
  have huNZ := (positive_metricGram_1x1 hGsym huPos).andE₂
  have hnz := symmetric_positive_nonzero _ _ (metricGram_symmetric G V' m (r + one) hGsym) hPos
  have hPV : Γ ⊢[PRAAx] orthProjector G PV m := orthProjector_metricProjector G V m r hGsym hGramNZ
  have hPu : Γ ⊢[PRAAx] orthProjector G Pu m := orthProjector_metricProjector G u m one hGsym huNZ
  have hP := orthProjector_metricProjector G V' m (r + one) hGsym hnz
  have hPVu : Γ ⊢[PRAAx] matEq (matMul PV u m m one) (zeroMat m one) m one :=
    matEq_trans (matMul_congr_right PV m m one (matEq_symm hu)) (zero_residual_of_absorb w hPV.andE₁)
  have hPVPu := matMul_metricProjector_zero G hPVu
  have hPuPV := orthProjector_zero_comm G PV Pu m hGsym hGpos hPV hPu hPVPu
  have hSum := orthProjector_sum_orthogonal G PV Pu m hGsym hGpos hPV hPu hPVPu
  have old : Γ ⊢[PRAAx] matEq (matMul P PV m m m) PV m m :=
    metricProjector_prefix_absorb G V w m r one hnz
  have last : Γ ⊢[PRAAx] matEq (matMul P w m m one) w m one :=
    matMul_fixed_cols (metricProjector_mul_V G V' m (r + one) hnz)
      (le_refl (r + one)) (subMat_hcat_right V w m r one)
  refine .andI hPos (.andI ?_ (.andI old last))
  refine orthProjector_eq_of_mutual_absorb G P (matAdd PV Pu m m) m hGsym hGpos hP hSum ?_ ?_
  · -- The new projector fixes the old image and the residual.
    have fixed : Γ ⊢[PRAAx] matEq (matMul P u m m one) u m one := by
      refine matEq_trans (matMul_congr_right P m m one (matEq_symm hu)) (matEq_trans ?_ hu)
      unfold orthResidual metricComplementProjector
      ipra_mat_expr [last, old]
    ipra_mat_expr [old, metricProjector_fixed_by G fixed]
  -- The sum fixes both parts of the new column w = PV w + u.
  have old' : Γ ⊢[PRAAx] matEq (matMul (matAdd PV Pu m m) PV m m m) PV m m := by
    ipra_mat_expr [hPV.andE₁, hPuPV]
  have decomp : Γ ⊢[PRAAx] matEq (matAdd (matMul PV w m m one) u m one) w m one := by
    refine matEq_trans (matAdd_congr_matEq (matEq_refl _ m one) (matEq_symm hu)) ?_
    unfold orthResidual metricComplementProjector
    ipra_mat_expr
  refine metricProjector_fixed_by G (V := V') (r := r + one) ?_
  refine matEq_trans (matMul_hcat_right _ V w m m r one)
    (matEq_hcatMat (matMul_fixed_of_absorb old' (metricProjector_mul_V G V m r hGramNZ)) ?_)
  refine matEq_trans (matMul_congr_right _ m m one (matEq_symm decomp)) (matEq_trans ?_ decomp)
  refine matEq_trans (matMul_add_right _ _ _ m m one)
    (matAdd_congr_matEq (matMul_replace_left w one old') ?_)
  ipra_mat_expr [hPVu, metricProjector_mul_V G u m one huNZ]

theorem metricProjector_appendCol_eq_add (G V w m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r)
    (hResPos : Γ ⊢[PRAAx] positive (orthResidualNormSq G V w m r)) :
    let u := orthResidual G V w m r
    Γ ⊢[PRAAx] matEq (metricProjector G (appendCol V w m r) m (succ r))
      (matAdd (metricProjector G V m r) (metricProjector G u m one) m m) m m := by
  intro u
  exact (metricProjector_appendCol_of_residual G V w u m r hGsym hGpos hGramPos hResPos
    (matEq_refl u m one)).andE₂.andE₁

theorem metricProjector_appendCol_orth_eq_add (G K u m r : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hGramPos : Γ ⊢[PRAAx] positivePivots (metricGram G K m r) r)
    (huPos : Γ ⊢[PRAAx] positive (quadForm G u m))
    (hOrth : Γ ⊢[PRAAx] matEq (matMul (metricProjector G K m r) u m m one) (zeroMat m one) m one) :
    Γ ⊢[PRAAx] matEq (metricProjector G (appendCol K u m r) m (succ r))
      (matAdd (metricProjector G K m r) (metricProjector G u m one) m m) m m :=
  (metricProjector_appendCol_of_residual G K u u m r hGsym hGpos hGramPos huPos
    (orthResidual_of_orthogonal hOrth)).andE₂.andE₁

/-! ### Primitive-recursive column-block absorption (`absorbCols`) -/

private def absorbBase : PTm 1 :=
  pairT (pairT (fstT (fstT (sndT (var 0)))) (sndT (fstT (sndT (var 0)))))
    (pairT (pairT (zeroMat (sndT (fstT (var 0))) zero) zero) (zeroMat one zero))

private def absorbStep : PTm 3 :=
  let t := var 0
  let st := var 1
  let param := var 2
  let G := fstT (fstT param)
  let m := sndT (fstT param)
  let W := sndT (sndT param)
  let V := fstT (fstT st)
  let r := sndT (fstT st)
  let K := fstT (fstT (sndT st))
  let gain := sndT (fstT (sndT st))
  let idx := sndT (sndT st)
  let w := colVec W m t
  let u := orthResidual G V w m r
  let flag := isPos (quadForm G u m)
  pairT
    (pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r))
    (pairT
      (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
      (condVal flag (hcatMat idx (const1x1 t) one gain one) idx))

private def absorbF : PR 2 := rec2 absorbBase absorbStep

/-- Primitive-recursive column-block absorption state `( (V, r), ( (K, gain), idx ) )` after `t` steps. -/
def absorbCols (G V₀ W m r₀ t : PTm n) : PTm n :=
  ap2 absorbF t (pairT (pairT G m) (pairT (pairT V₀ r₀) W))

ipra_subst absorbCols [subst_ap2, subst_pairT]

/-- Basis `V_t` (`m × r_t`) produced after scanning `t` columns of `W`. -/
def absorbBasis (G V₀ W m r₀ t : PTm n) : PTm n :=
  fstT (fstT (absorbCols G V₀ W m r₀ t))

ipra_subst absorbBasis [subst_absorbCols, subst_fstT]

/-- Basis rank `r_t = r₀ + gain_t` after scanning `t` columns of `W`. -/
def absorbRank (G V₀ W m r₀ t : PTm n) : PTm n :=
  sndT (fstT (absorbCols G V₀ W m r₀ t))

ipra_subst absorbRank [subst_absorbCols, subst_sndT, subst_fstT]

/-- Orthogonal complement basis `K_t` (`m × gain_t`) relative to `V₀`. -/
def kernelCompBasis (G V₀ W m r₀ t : PTm n) : PTm n :=
  fstT (fstT (sndT (absorbCols G V₀ W m r₀ t)))

ipra_subst kernelCompBasis [subst_absorbCols, subst_fstT, subst_sndT]

/-- Number `gain_t` of newly absorbed independent columns after scanning `t` columns of `W`. -/
def absorbGain (G V₀ W m r₀ t : PTm n) : PTm n :=
  sndT (fstT (sndT (absorbCols G V₀ W m r₀ t)))

ipra_subst absorbGain [subst_absorbCols, subst_sndT, subst_fstT]

/-- Selected source column index row vector `1 × gain_t` after `t` steps. -/
def absorbIdx (G V₀ W m r₀ t : PTm n) : PTm n :=
  sndT (sndT (absorbCols G V₀ W m r₀ t))

ipra_subst absorbIdx [subst_absorbCols, subst_sndT]

/-- Exact `G`-orthogonal kernel-complement projector `P_{K_t, G}`. -/
def kernelCompProj (G V₀ W m r₀ t : PTm n) : PTm n :=
  metricProjector G (kernelCompBasis G V₀ W m r₀ t) m (absorbGain G V₀ W m r₀ t)

ipra_subst kernelCompProj [subst_metricProjector, subst_kernelCompBasis, subst_absorbGain]

private theorem absorbCols_zero_pair (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbCols G V₀ W m r₀ zero ≐
      pairT (pairT V₀ r₀) (pairT (pairT (zeroMat m zero) zero) (zeroMat one zero)) := by
  let param := pairT (pairT G m) (pairT (pairT V₀ r₀) W)
  have hRec := rec2_zero (Γ := Γ) absorbBase absorbStep param
  simp only [absorbBase, subst_pairT, subst_fstT, subst_sndT, subst_zeroMat, PTm.subst_zero,
    PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero] at hRec
  have hG : Γ ⊢[PRAAx] fstT (fstT param) ≐ G := (congrFst (fst_pair _ _)).eqTrans (fst_pair G m)
  have hm : Γ ⊢[PRAAx] sndT (fstT param) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair G m)
  have hV₀ : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ V₀ :=
    (congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ W)).eqTrans (fst_pair V₀ r₀))
  have hr₀ : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ r₀ :=
    (congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ W)).eqTrans (snd_pair V₀ r₀))
  have hC := by
    ipra_congr (pairT (pairT (var 0) (var 1)) (pairT (pairT (zeroMat (var 2) zero) zero) (zeroMat one zero)) : PTm 3)
      with [hV₀, hr₀, hm] using [subst_pairT, subst_zeroMat, PTm.subst_zero, PTm.subst_succ]
  exact hRec.eqTrans hC

private theorem absorbBasis_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbBasis G V₀ W m r₀ zero ≐ V₀ := by
  unfold absorbBasis
  exact (congrFst (congrFst (absorbCols_zero_pair G V₀ W m r₀))).eqTrans
    ((congrFst (fst_pair (pairT V₀ r₀) _)).eqTrans (fst_pair V₀ r₀))

private theorem absorbRank_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbRank G V₀ W m r₀ zero ≐ r₀ := by
  unfold absorbRank
  exact (congrSnd (congrFst (absorbCols_zero_pair G V₀ W m r₀))).eqTrans
    ((congrSnd (fst_pair (pairT V₀ r₀) _)).eqTrans (snd_pair V₀ r₀))

private theorem kernelCompBasis_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] kernelCompBasis G V₀ W m r₀ zero ≐ zeroMat m zero := by
  unfold kernelCompBasis
  exact (congrFst (congrFst (congrSnd (absorbCols_zero_pair G V₀ W m r₀)))).eqTrans
    ((congrFst (congrFst (snd_pair (pairT V₀ r₀) _))).eqTrans
      ((congrFst (fst_pair (pairT (zeroMat m zero) zero) _)).eqTrans (fst_pair (zeroMat m zero) zero)))

private theorem absorbGain_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbGain G V₀ W m r₀ zero ≐ zero := by
  unfold absorbGain
  exact (congrSnd (congrFst (congrSnd (absorbCols_zero_pair G V₀ W m r₀)))).eqTrans
    ((congrSnd (congrFst (snd_pair (pairT V₀ r₀) _))).eqTrans
      ((congrSnd (fst_pair (pairT (zeroMat m zero) zero) _)).eqTrans (snd_pair (zeroMat m zero) zero)))

private theorem absorbIdx_zero (G V₀ W m r₀ : PTm n) :
    Γ ⊢[PRAAx] absorbIdx G V₀ W m r₀ zero ≐ zeroMat one zero := by
  unfold absorbIdx
  exact (congrSnd (congrSnd (absorbCols_zero_pair G V₀ W m r₀))).eqTrans
    ((congrSnd (snd_pair (pairT V₀ r₀) _)).eqTrans (snd_pair (pairT (zeroMat m zero) zero) (zeroMat one zero)))

private theorem absorbCols_succ_pair (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let K := kernelCompBasis G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let idx := absorbIdx G V₀ W m r₀ t
    let w := colVec W m t
    let u := orthResidual G V w m r
    let flag := isPos (quadForm G u m)
    Γ ⊢[PRAAx] absorbCols G V₀ W m r₀ (succ t) ≐
      pairT
        (pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r))
        (pairT
          (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
          (condVal flag (hcatMat idx (const1x1 t) one gain one) idx)) := by
  let param := pairT (pairT G m) (pairT (pairT V₀ r₀) W)
  have hRec := rec2_succ (Γ := Γ) absorbBase absorbStep t param
  simp only [absorbStep, subst_pairT, subst_condVal, subst_isPos, subst_quadForm,
    subst_orthResidual, subst_appendCol, subst_colVec, subst_hcatMat, subst_const1x1,
    subst_fstT, subst_sndT, PTm.subst_succ, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hRec
  have hG : Γ ⊢[PRAAx] fstT (fstT param) ≐ G := (congrFst (fst_pair _ _)).eqTrans (fst_pair G m)
  have hm : Γ ⊢[PRAAx] sndT (fstT param) ≐ m := (congrSnd (fst_pair _ _)).eqTrans (snd_pair G m)
  have hW : Γ ⊢[PRAAx] sndT (sndT param) ≐ W := (congrSnd (snd_pair _ _)).eqTrans (snd_pair (pairT V₀ r₀) W)
  let V := absorbBasis G V₀ W m r₀ t
  let r := absorbRank G V₀ W m r₀ t
  let K := kernelCompBasis G V₀ W m r₀ t
  let gain := absorbGain G V₀ W m r₀ t
  let idx := absorbIdx G V₀ W m r₀ t
  let G0 := fstT (fstT param)
  let m0 := sndT (fstT param)
  let W0 := sndT (sndT param)
  let w0 := colVec W0 m0 t
  let w := colVec W m t
  let u0 := orthResidual G0 V w0 m0 r
  let u := orthResidual G V w m r
  let flag0 := isPos (quadForm G0 u0 m0)
  let flag := isPos (quadForm G u m)
  have hw0 : Γ ⊢[PRAAx] w0 ≐ w := by
    ipra_congr (colVec (var 0) (var 1) (var 2) : PTm 3) with [hW, hm, .eqRefl t] using [subst_colVec]
  have hu0 : Γ ⊢[PRAAx] u0 ≐ u := by
    ipra_congr (orthResidual (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hG, .eqRefl V, hw0, hm, .eqRefl r] using [subst_orthResidual]
  have hflag0 : Γ ⊢[PRAAx] flag0 ≐ flag := by
    ipra_congr (isPos (quadForm (var 0) (var 1) (var 2)) : PTm 3)
      with [hG, hu0, hm] using [subst_isPos, subst_quadForm]
  have hAppV : Γ ⊢[PRAAx] appendCol V w0 m0 r ≐ appendCol V w m r := by
    ipra_congr (appendCol (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl V, hw0, hm, .eqRefl r] using [subst_appendCol]
  have hAppK : Γ ⊢[PRAAx] appendCol K u0 m0 gain ≐ appendCol K u m gain := by
    ipra_congr (appendCol (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K, hu0, hm, .eqRefl gain] using [subst_appendCol]
  have hLeft : Γ ⊢[PRAAx]
      pairT (condVal flag0 (appendCol V w0 m0 r) V) (condVal flag0 (succ r) r) ≐
      pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r) := by
    have p1 := condVal_congr hflag0 hAppV (.eqRefl V)
    have p2 := condVal_congr hflag0 (.eqRefl (succ r)) (.eqRefl r)
    ipra_congr (pairT (var 0) (var 1) : PTm 2) with [p1, p2] using [subst_pairT]
  have hRight : Γ ⊢[PRAAx]
      pairT (pairT (condVal flag0 (appendCol K u0 m0 gain) K) (condVal flag0 (succ gain) gain))
        (condVal flag0 (hcatMat idx (const1x1 t) one gain one) idx) ≐
      pairT (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
        (condVal flag (hcatMat idx (const1x1 t) one gain one) idx) := by
    have q1 := condVal_congr hflag0 hAppK (.eqRefl K)
    have q2 := condVal_congr hflag0 (.eqRefl (succ gain)) (.eqRefl gain)
    have q12 : Γ ⊢[PRAAx]
        pairT (condVal flag0 (appendCol K u0 m0 gain) K) (condVal flag0 (succ gain) gain) ≐
        pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain) := by
      ipra_congr (pairT (var 0) (var 1) : PTm 2) with [q1, q2] using [subst_pairT]
    have q3 := condVal_congr hflag0 (.eqRefl (hcatMat idx (const1x1 t) one gain one)) (.eqRefl idx)
    ipra_congr (pairT (var 0) (var 1) : PTm 2) with [q12, q3] using [subst_pairT]
  have hStep : Γ ⊢[PRAAx]
      pairT (pairT (condVal flag0 (appendCol V w0 m0 r) V) (condVal flag0 (succ r) r))
        (pairT (pairT (condVal flag0 (appendCol K u0 m0 gain) K) (condVal flag0 (succ gain) gain))
          (condVal flag0 (hcatMat idx (const1x1 t) one gain one) idx)) ≐
      pairT (pairT (condVal flag (appendCol V w m r) V) (condVal flag (succ r) r))
        (pairT (pairT (condVal flag (appendCol K u m gain) K) (condVal flag (succ gain) gain))
          (condVal flag (hcatMat idx (const1x1 t) one gain one) idx)) := by
    ipra_congr (pairT (var 0) (var 1) : PTm 2) with [hLeft, hRight] using [subst_pairT]
  exact hRec.eqTrans hStep

private theorem absorbBasis_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbBasis G V₀ W m r₀ (succ t) ≐ condVal flag (appendCol V w m r) V := by
  unfold absorbBasis
  exact (congrFst (congrFst (absorbCols_succ_pair G V₀ W m r₀ t))).eqTrans
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))

private theorem absorbRank_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbRank G V₀ W m r₀ (succ t) ≐ condVal flag (succ r) r := by
  unfold absorbRank
  exact (congrSnd (congrFst (absorbCols_succ_pair G V₀ W m r₀ t))).eqTrans
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _))

private theorem kernelCompBasis_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let K := kernelCompBasis G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let w := colVec W m t
    let u := orthResidual G V w m r
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] kernelCompBasis G V₀ W m r₀ (succ t) ≐ condVal flag (appendCol K u m gain) K := by
  unfold kernelCompBasis
  exact (congrFst (congrFst (congrSnd (absorbCols_succ_pair G V₀ W m r₀ t)))).eqTrans
    ((congrFst (congrFst (snd_pair _ _))).eqTrans ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)))

private theorem absorbGain_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbGain G V₀ W m r₀ (succ t) ≐ condVal flag (succ gain) gain := by
  unfold absorbGain
  exact (congrSnd (congrFst (congrSnd (absorbCols_succ_pair G V₀ W m r₀ t)))).eqTrans
    ((congrSnd (congrFst (snd_pair _ _))).eqTrans ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)))

/-- Primitive-recursive column absorption adds at most `k` columns when scanning `k` candidates. -/
theorem absorbGain_le_cols (G V₀ W m r₀ k : PTm n) :
    Γ ⊢[PRAAx] le (absorbGain G V₀ W m r₀ k) k := by
  ipra_induct k (le_QF _ _) using [subst_absorbGain]
  · exact Order.le_of_eq (absorbGain_zero G V₀ W m r₀)
  ipra_step [ih] using [subst_absorbGain]
  ipra_scope t _ Δ shifting [G, V₀, W, m, r₀]
  let V := absorbBasis G' V₀' W' m' r₀' t
  let r := absorbRank G' V₀' W' m' r₀' t
  let x := orthResidualNormSq G' V (colVec W' m' t) m' r
  have step := absorbGain_succ (Γ := Δ) G' V₀' W' m' r₀' t
  refine .orE (lt_or_le (numeratorOf x).neg (numeratorOf x).pos) ?_ ?_
  · exact le_congr (step.wk.eqTrans (condVal_one (isPos_of_positive (x := x) Prf.hyp0))).eqSymm
      (.eqRefl _) (Order.succ_le_succ ih.wk)
  · exact le_congr (step.wk.eqTrans (condVal_zero (isPos_of_nonpos (x := x) Prf.hyp0))).eqSymm
      (.eqRefl _) (le_trans ih.wk (le_succ_self t))

private theorem absorbIdx_succ (G V₀ W m r₀ t : PTm n) :
    let V := absorbBasis G V₀ W m r₀ t
    let r := absorbRank G V₀ W m r₀ t
    let gain := absorbGain G V₀ W m r₀ t
    let idx := absorbIdx G V₀ W m r₀ t
    let w := colVec W m t
    let flag := isPos (orthResidualNormSq G V w m r)
    Γ ⊢[PRAAx] absorbIdx G V₀ W m r₀ (succ t) ≐
      condVal flag (hcatMat idx (const1x1 t) one gain one) idx := by
  unfold absorbIdx
  exact (congrSnd (congrSnd (absorbCols_succ_pair G V₀ W m r₀ t))).eqTrans
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

/-- Column-index correspondence: for every newly added slot `s < gain`,
`idx[0, s] < t` and column `r₀ + s` of `V` agrees with column `idx[0, s]` of `W`. -/
def absorbIdxMatch (V W m r₀ idx gain t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift gain) ⟶
    lt (cell (Syn.shift idx) zero (var 0)) (Syn.shift t) ⋏
    matEq (colVec (Syn.shift V) (Syn.shift m) (Syn.shift r₀ + var 0))
      (colVec (Syn.shift W) (Syn.shift m) (cell (Syn.shift idx) zero (var 0)))
      (Syn.shift m) one)

ipra_subst absorbIdxMatch [subst_cell, subst_matEq, subst_colVec, PTm.subst_zero, PTm.subst_add,
  PTm.subst_succ, Syn.subst_shift, Syn.shift_subst]

theorem absorbIdxMatch_at {B W m u idx c t j : PTm n}
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c t) (hj : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] lt (cell idx zero j) t ⋏
      matEq (colVec B m (u+j)) (colVec W m (cell idx zero j)) m one := by
  ipra_elim sel at j with [hj] using [absorbIdxMatch,subst_cell,subst_colVec,subst_matEq]

private theorem absorbIdxMatch_skip {V W m r₀ idx gain t : PTm n}
    (h : Γ ⊢[PRAAx] absorbIdxMatch V W m r₀ idx gain t) :
    Γ ⊢[PRAAx] absorbIdxMatch V W m r₀ idx gain (succ t) := by
  unfold absorbIdxMatch
  ipra_enter [hs] with [h] using [subst_absorbIdxMatch]
  have old := absorbIdxMatch_at h hs
  exact .andI (Order.lt_succ_of_le (le_of_lt old.andE₁)) old.andE₂

private theorem appended_index (idx t : PTm n) {gain s : PTm n}
    (hs : Γ ⊢[PRAAx] s ≐ gain) :
    Γ ⊢[PRAAx] cell (hcatMat idx (const1x1 t) one gain one) zero s ≐ t := by
  have hlt : Γ ⊢[PRAAx] lt gain (gain + one) :=
    lt_congr (.eqRefl _) (succ_eq_add_one _) (le_refl _)
  refine (cell_congr (.eqRefl _) (.eqRefl zero) hs).eqTrans ?_
  refine (hcatMat_right _ _ _ _ _ _ _ zero_lt_one (le_refl _) hlt).eqTrans ?_
  exact (cell_congr (.eqRefl _) (.eqRefl zero) (monus_self _)).eqTrans (const1x1_at t)

private theorem absorbIdxMatch_append {V W m r₀ idx gain t r : PTm n}
    (h : Γ ⊢[PRAAx] absorbIdxMatch V W m r₀ idx gain t)
    (hr : Γ ⊢[PRAAx] r ≐ r₀ + gain) :
    Γ ⊢[PRAAx] absorbIdxMatch (appendCol V (colVec W m t) m r) W m r₀
      (hcatMat idx (const1x1 t) one gain one) (succ gain) (succ t) := by
  unfold absorbIdxMatch
  ipra_enter [hs] with [h, hr] using
    [subst_absorbIdxMatch, subst_appendCol, subst_colVec, subst_hcatMat, subst_const1x1]
  ipra_scope s _ _ shifting [V, W, m, r₀, idx, gain, t, r]
  ipra_cases (Order.lt_succ_cases hs) as [prev, last] with [h, hr]
  · have old := absorbIdxMatch_at h prev
    have bound := lt_congr (.eqRefl _) hr.eqSymm (Order.add_lt_add_left r₀' prev)
    have entry := hcatMat_left idx' (const1x1 t') one gain' one zero s zero_lt_one prev
    refine .andI (lt_congr entry.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_of_lt old.andE₁))) ?_
    ipra_rw [entry] using [subst_matEq, subst_colVec]
    exact matEq_trans (colVec_appendCol_left V' (colVec W' m' t') m' r' _ bound) old.andE₂
  have pos := (congrAdd (.eqRefl r₀') last).eqTrans hr.eqSymm
  have entry := appended_index idx' t' last
  refine .andI (lt_congr entry.eqSymm (.eqRefl _) (le_refl _)) ?_
  ipra_rw [entry, pos] using [subst_matEq, subst_colVec]
  exact colVec_appendCol_right V' (colVec W' m' t') m' r'

private def absorbInv (G V₀ W m r₀ V r K gain idx t : PTm n) : Fm PTm n :=
  positivePivots (metricGram G V m r) r ⋏
  positivePivots (metricGram G K m gain) gain ⋏
  (r ≐ r₀ + gain) ⋏
  matEq (subMat V zero zero m r₀) V₀ m r₀ ⋏
  matEq (matMul (metricProjector G V m r) (subMat W zero zero m t) m m t)
    (subMat W zero zero m t) m t ⋏
  matEq (metricProjector G V m r)
    (matAdd (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m) m m ⋏
  matEq (matMul (metricProjector G V₀ m r₀) (metricProjector G K m gain) m m m) (zeroMat m m) m m ⋏
  absorbIdxMatch V W m r₀ idx gain t

ipra_subst absorbInv [subst_positivePivots, subst_metricGram, subst_subMat, subst_matEq,
  subst_matMul, subst_metricProjector, subst_matAdd, subst_zeroMat, subst_absorbIdxMatch,
  PTm.subst_zero, PTm.subst_add]

private theorem absorbInv_congr_state {G V₀ W m r₀ V V' r r' K K' gain gain' idx idx' t : PTm n}
    (hV : Γ ⊢[PRAAx] V ≐ V') (hr : Γ ⊢[PRAAx] r ≐ r')
    (hK : Γ ⊢[PRAAx] K ≐ K') (hgain : Γ ⊢[PRAAx] gain ≐ gain')
    (hidx : Γ ⊢[PRAAx] idx ≐ idx')
    (h : Γ ⊢[PRAAx] absorbInv G V₀ W m r₀ V r K gain idx t) :
    Γ ⊢[PRAAx] absorbInv G V₀ W m r₀ V' r' K' gain' idx' t := by
  ipra_transport h with [hV, hr, hK, hgain, hidx] using [subst_absorbInv]

/-- Extend a fixed prefix of a matrix by one fixed column. -/
theorem matMul_fixed_prefix_succ {P W m t : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul P (subMat W zero zero m t) m m t) (subMat W zero zero m t) m t)
    (last : Γ ⊢[PRAAx] matEq (matMul P (colVec W m t) m m one) (colVec W m t) m one) :
    Γ ⊢[PRAAx] matEq (matMul P (subMat W zero zero m (succ t)) m m (succ t))
      (subMat W zero zero m (succ t)) m (succ t) := by
  ipra_rw [succ_eq_add_one t] using [subst_matEq, subst_matMul, subst_subMat]
  have split := RationalLocalDefect.matEq_subMat_hcat (Γ := Γ) W zero zero m t one (zero_add t)
  exact ipra_chain matEq_trans [matMul_congr_right P m m (t + one) split,
    matMul_hcat_right _ _ _ m m t one, matEq_hcatMat h last, matEq_symm split]

private theorem absorbCols_invariant (G V₀ W m r₀ k : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    Γ ⊢[PRAAx] absorbInv G V₀ W m r₀
      (absorbBasis G V₀ W m r₀ k) (absorbRank G V₀ W m r₀ k)
      (kernelCompBasis G V₀ W m r₀ k) (absorbGain G V₀ W m r₀ k)
      (absorbIdx G V₀ W m r₀ k) k := by
  let G₁ := Syn.shift G
  let V₀₁ := Syn.shift V₀
  let W₁ := Syn.shift W
  let m₁ := Syn.shift m
  let r₀₁ := Syn.shift r₀
  let k₁ := Syn.shift k
  let invFm : Fm PTm (n + 1) :=
    le (var 0) k₁ ⟶
      absorbInv G₁ V₀₁ W₁ m₁ r₀₁
        (absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (var 0))
        (kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (var 0))
        (absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (var 0)) (var 0)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_binduct_all
    · dsimp only [invFm, G₁, V₀₁, W₁, m₁, r₀₁, k₁]
      ipra_ind_simp [subst_le, subst_absorbInv, subst_absorbBasis, subst_absorbRank,
        subst_kernelCompBasis, subst_absorbGain, subst_absorbIdx, subst_inst_shift]
      refine .impI ?_
      let Δ0 := le zero k :: Γ
      have c1 : Δ0 ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀ := hPos0.wk
      have c2 : Δ0 ⊢[PRAAx] positivePivots (metricGram G (zeroMat m zero) m zero) zero :=
        positivePivots_zero _
      have c3 : Δ0 ⊢[PRAAx] r₀ ≐ r₀ + zero := (add_zero r₀).eqSymm
      have c4 : Δ0 ⊢[PRAAx] matEq (subMat V₀ zero zero m r₀) V₀ m r₀ := subMat_full V₀ m r₀
      have c5 : Δ0 ⊢[PRAAx] matEq (matMul (metricProjector G V₀ m r₀) (subMat W zero zero m zero) m m zero)
          (subMat W zero zero m zero) m zero := matEq_zero_cols _ _ m
      have c6 : Δ0 ⊢[PRAAx] matEq (metricProjector G V₀ m r₀)
          (matAdd (metricProjector G V₀ m r₀) (metricProjector G (zeroMat m zero) m zero) m m) m m :=
        matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_refl (Γ := Δ0) (metricProjector G V₀ m r₀) m m)
          (metricProjector_zero_cols G (zeroMat m zero) m)) (matAdd_zero_right _ m m))
      have c7 : Δ0 ⊢[PRAAx] matEq (matMul (metricProjector G V₀ m r₀)
          (metricProjector G (zeroMat m zero) m zero) m m m) (zeroMat m m) m m :=
        matEq_trans (matMul_congr_right (metricProjector G V₀ m r₀) m m m
          (metricProjector_zero_cols G (zeroMat m zero) m)) (matMul_zero_right m m m _)
      have c8 : Δ0 ⊢[PRAAx] absorbIdxMatch V₀ W m r₀ (zeroMat one zero) zero zero := by
        unfold absorbIdxMatch
        refine .allI (.impI ?_)
        have hzLt : (lt (var 0) (Syn.shift (zero : PTm n)) :: Δ0.map Fm.shift) ⊢[PRAAx]
            lt (var 0) zero := by
          simp only [Syn.shift, PTm.subst_zero]
          exact Prf.hyp0
        exact lt_zero_absurd _ hzLt
      have hBase : Δ0 ⊢[PRAAx] absorbInv G V₀ W m r₀ V₀ r₀ (zeroMat m zero) zero (zeroMat one zero) zero :=
        .andI c1 (.andI c2 (.andI c3 (.andI c4 (.andI c5 (.andI c6 (.andI c7 c8))))))
      exact absorbInv_congr_state
        (absorbBasis_zero G V₀ W m r₀).eqSymm (absorbRank_zero G V₀ W m r₀).eqSymm
        (kernelCompBasis_zero G V₀ W m r₀).eqSymm (absorbGain_zero G V₀ W m r₀).eqSymm
        (absorbIdx_zero G V₀ W m r₀).eqSymm hBase
    · dsimp only [invFm, G₁, V₀₁, W₁, m₁, r₀₁, k₁]
      ipra_ind_simp [subst_le, subst_absorbInv, subst_absorbBasis, subst_absorbRank,
        subst_kernelCompBasis, subst_absorbGain, subst_absorbIdx, subst_repl_shift]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t k₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t k₁ := Prf.hyp0
      let V := absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ t
      let r := absorbRank G₁ V₀₁ W₁ m₁ r₀₁ t
      let K := kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ t
      let gain := absorbGain G₁ V₀₁ W₁ m₁ r₀₁ t
      let idx := absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ t
      have ih : Δ ⊢[PRAAx] absorbInv G₁ V₀₁ W₁ m₁ r₀₁ V r K gain idx t :=
        Prf.hyp1.impE (le_of_lt ht)
      have hGsym₁ : Δ ⊢[PRAAx] symmetric G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hGsym.shift.wk.wk
      have hGpos₁ : Δ ⊢[PRAAx] positivePivots G₁ m₁ := by
        simpa only [Δ, G₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hGpos.shift.wk.wk
      have hPos0₁ : Δ ⊢[PRAAx] positivePivots (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁ := by
        simpa only [Δ, G₁, V₀₁, m₁, r₀₁, Fm.shift, Syn.shift, subst_positivePivots,
          subst_metricGram] using hPos0.shift.wk.wk
      let w := colVec W₁ m₁ t
      let u := orthResidual G₁ V w m₁ r
      let flag := isPos (quadForm G₁ u m₁)
      refine .orE (quadForm_pos_or_zero G₁ u m₁ hGsym₁ hGpos₁) ?_ ?_
      · let ΔP := positive (quadForm G₁ u m₁) :: Δ
        have hFlag : ΔP ⊢[PRAAx] flag ≐ one := isPos_of_positive Prf.hyp0
        have hV : ΔP ⊢[PRAAx] absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ appendCol V w m₁ r :=
          (absorbBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_one hFlag)
        have hr : ΔP ⊢[PRAAx] absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ succ r :=
          (absorbRank_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_one hFlag)
        have hK : ΔP ⊢[PRAAx] kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ appendCol K u m₁ gain :=
          (kernelCompBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_one hFlag)
        have hgain : ΔP ⊢[PRAAx] absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ succ gain :=
          (absorbGain_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_one hFlag)
        have hidx : ΔP ⊢[PRAAx] absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐
            hcatMat idx (const1x1 t) one gain one :=
          (absorbIdx_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_one hFlag)
        have ih1 := ih.wk (ψ := positive (quadForm G₁ u m₁))
        unfold absorbInv at ih1
        ipra_rcases ih1 as ⟨ihVpos, ihKpos, ihR, ihSub, ihW, ihAdd, ihOrth, ihIdx⟩
        let V' := appendCol V w m₁ r
        let r' := succ r
        let K' := appendCol K u m₁ gain
        let gain' := succ gain
        have hKnz : ΔP ⊢[PRAAx] nonzero (determinant (metricGram G₁ K m₁ gain) gain) :=
          symmetric_positive_nonzero (metricGram G₁ K m₁ gain) gain
            (metricGram_symmetric G₁ K m₁ gain hGsym₁.wk) ihKpos
        have hV0nz : ΔP ⊢[PRAAx] nonzero (determinant (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁) :=
          symmetric_positive_nonzero (metricGram G₁ V₀₁ m₁ r₀₁) r₀₁
            (metricGram_symmetric G₁ V₀₁ m₁ r₀₁ hGsym₁.wk) (hPos0₁.wk)
        have hPKorth : ΔP ⊢[PRAAx] orthProjector G₁ (metricProjector G₁ K m₁ gain) m₁ :=
          orthProjector_metricProjector G₁ K m₁ gain hGsym₁.wk hKnz
        have hPV0orth : ΔP ⊢[PRAAx] orthProjector G₁ (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ :=
          orthProjector_metricProjector G₁ V₀₁ m₁ r₀₁ hGsym₁.wk hV0nz
        have hPKPV0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ K m₁ gain) (metricProjector G₁ V₀₁ m₁ r₀₁) m₁ m₁ m₁)
            (zeroMat m₁ m₁) m₁ m₁ :=
          orthProjector_zero_comm G₁ (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K m₁ gain) m₁
            hGsym₁.wk hGpos₁.wk hPV0orth hPKorth ihOrth
        -- Both summands of the old projector annihilate the new residual.
        have hPKu0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ K m₁ gain) u m₁ m₁ one)
            (zeroMat m₁ one) m₁ one := by
          refine zero_residual_of_absorb w ?_
          refine matEq_trans (matMul_congr_right _ _ _ _ ihAdd) ?_
          ipra_mat_expr [hPKPV0, hPKorth.andE₁]
        have hPV0u0 : ΔP ⊢[PRAAx] matEq (matMul (metricProjector G₁ V₀₁ m₁ r₀₁) u m₁ m₁ one)
            (zeroMat m₁ one) m₁ one := by
          refine zero_residual_of_absorb w ?_
          refine matEq_trans (matMul_congr_right _ _ _ _ ihAdd) ?_
          ipra_mat_expr [hPV0orth.andE₁, ihOrth]
        have hu : ΔP ⊢[PRAAx] positive (quadForm G₁ u m₁) := Prf.hyp0
        ipra_rcases metricProjector_appendCol_of_residual G₁ V w u m₁ r hGsym₁.wk hGpos₁.wk
          ihVpos hu (matEq_refl _ m₁ one) as ⟨hc1, hc6PV', old, last⟩
        ipra_rcases metricProjector_appendCol_of_residual G₁ K u u m₁ gain hGsym₁.wk hGpos₁.wk
          ihKpos hu (orthResidual_of_orthogonal hPKu0) as ⟨hc2, hc6PK', _, _⟩
        have hc3 : ΔP ⊢[PRAAx] r' ≐ r₀₁ + gain' :=
          (congrSucc ihR).eqTrans (add_succ r₀₁ gain).eqSymm
        have hc4 : ΔP ⊢[PRAAx] matEq (subMat V' zero zero m₁ r₀₁) V₀₁ m₁ r₀₁ := by
          have hzm : ΔP ⊢[PRAAx] le (zero + m₁) m₁ := le_congr (zero_add m₁).eqSymm (.eqRefl m₁) (le_refl m₁)
          have hr0r : ΔP ⊢[PRAAx] le (zero + r₀₁) r :=
            le_congr (zero_add r₀₁).eqSymm ihR.eqSymm (le_add_right r₀₁ gain)
          exact matEq_trans (matEq_subMat hzm hr0r (appendCol_prefix V w m₁ r)) ihSub
        have hc5 := matMul_fixed_prefix_succ (matMul_fixed_of_absorb old ihW) last
        have hc6 : ΔP ⊢[PRAAx] matEq (metricProjector G₁ V' m₁ r')
            (matAdd (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K' m₁ gain') m₁ m₁) m₁ m₁ :=
          matEq_trans hc6PV'
            (matEq_trans (matAdd_congr_matEq ihAdd (matEq_refl _ m₁ m₁))
              (matEq_trans (matAdd_assoc (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K m₁ gain)
                  (metricProjector G₁ u m₁ one) m₁ m₁)
                (matAdd_congr_matEq (matEq_refl _ m₁ m₁) (matEq_symm hc6PK'))))
        have hc7 : ΔP ⊢[PRAAx] matEq
            (matMul (metricProjector G₁ V₀₁ m₁ r₀₁) (metricProjector G₁ K' m₁ gain') m₁ m₁ m₁)
            (zeroMat m₁ m₁) m₁ m₁ := by
          refine matEq_trans (matMul_congr_right _ _ _ _ hc6PK') ?_
          ipra_mat_expr [ihOrth, matMul_metricProjector_zero G₁ hPV0u0]
        have hc8 := absorbIdxMatch_append ihIdx ihR
        exact absorbInv_congr_state hV.eqSymm hr.eqSymm hK.eqSymm hgain.eqSymm hidx.eqSymm
          (.andI hc1 (.andI hc2 (.andI hc3 (.andI hc4 (.andI hc5 (.andI hc6 (.andI hc7 hc8)))))))
      · let ΔZ := rationalEq (quadForm G₁ u m₁) scalarZero :: Δ
        have hFlag : ΔZ ⊢[PRAAx] flag ≐ zero := isPos_of_rationalEq_zero Prf.hyp0
        have hV : ΔZ ⊢[PRAAx] absorbBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ V :=
          (absorbBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_zero hFlag)
        have hr : ΔZ ⊢[PRAAx] absorbRank G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ r :=
          (absorbRank_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_zero hFlag)
        have hK : ΔZ ⊢[PRAAx] kernelCompBasis G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ K :=
          (kernelCompBasis_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_zero hFlag)
        have hgain : ΔZ ⊢[PRAAx] absorbGain G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ gain :=
          (absorbGain_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_zero hFlag)
        have hidx : ΔZ ⊢[PRAAx] absorbIdx G₁ V₀₁ W₁ m₁ r₀₁ (succ t) ≐ idx :=
          (absorbIdx_succ G₁ V₀₁ W₁ m₁ r₀₁ t).eqTrans (condVal_zero hFlag)
        have ih2 := ih.wk (ψ := rationalEq (quadForm G₁ u m₁) scalarZero)
        unfold absorbInv at ih2
        ipra_rcases ih2 as ⟨ihVpos, ihKpos, ihR, ihSub, ihWt, ihAdd, ihOrth, ihIdx⟩
        have hVnz : ΔZ ⊢[PRAAx] nonzero (determinant (metricGram G₁ V m₁ r) r) :=
          symmetric_positive_nonzero (metricGram G₁ V m₁ r) r
            (metricGram_symmetric G₁ V m₁ r hGsym₁.wk) ihVpos
        have hSpan : ΔZ ⊢[PRAAx] matEq (matMul V (spanCoeff G₁ V w m₁ r) m₁ r one) w m₁ one :=
          orthResidualNormSq_zero_implies_in_span G₁ V w m₁ r hGsym₁.wk hGpos₁.wk hVnz Prf.hyp0
        have hPVw : ΔZ ⊢[PRAAx] matEq (matMul (metricProjector G₁ V m₁ r) w m₁ m₁ one) w m₁ one :=
          matEq_trans (matEq_of_eq (metricProjector_mul_spanCoeff G₁ V w m₁ r)) hSpan
        have hc5 := matMul_fixed_prefix_succ ihWt hPVw
        have hc8 := absorbIdxMatch_skip ihIdx
        exact absorbInv_congr_state hV.eqSymm hr.eqSymm hK.eqSymm hgain.eqSymm hidx.eqSymm
          (.andI ihVpos (.andI ihKpos (.andI ihR (.andI ihSub (.andI hc5 (.andI ihAdd (.andI ihOrth hc8)))))))
  ipra_elim hall at k with [le_refl k] using
    [invFm, G₁, V₀₁, W₁, m₁, r₀₁, k₁, subst_le, subst_absorbInv, subst_absorbBasis, subst_absorbRank,
      subst_kernelCompBasis, subst_absorbGain, subst_absorbIdx]

/-- Main invariant and kernel-complement package for primitive-recursive column-block absorption. -/
theorem absorbCols_kernel_complement (G V₀ W m r₀ k : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    let V := absorbBasis G V₀ W m r₀ k
    let r := absorbRank G V₀ W m r₀ k
    let K := kernelCompBasis G V₀ W m r₀ k
    let gain := absorbGain G V₀ W m r₀ k
    let idx := absorbIdx G V₀ W m r₀ k
    let C := kernelCompProj G V₀ W m r₀ k
    Γ ⊢[PRAAx]
      positivePivots (metricGram G V m r) r ⋏
      positivePivots (metricGram G K m gain) gain ⋏
      (r ≐ r₀ + gain) ⋏
      matEq (subMat V zero zero m r₀) V₀ m r₀ ⋏
      matEq (matMul (metricProjector G V m r) (subMat W zero zero m k) m m k)
        (subMat W zero zero m k) m k ⋏
      orthProjector G C m ⋏
      matEq (metricProjector G V m r) (matAdd (metricProjector G V₀ m r₀) C m m) m m ⋏
      matEq C (matSub (metricProjector G V m r) (metricProjector G V₀ m r₀) m m) m m ⋏
      matEq (matMul (metricProjector G V₀ m r₀) C m m m) (zeroMat m m) m m ⋏
      matEq (matMul C (metricProjector G V₀ m r₀) m m m) (zeroMat m m) m m ⋏
      (matTrace C m ≐ natCode gain) ⋏
      absorbIdxMatch V W m r₀ idx gain k := by
  intro V r K gain idx C
  have hInv := absorbCols_invariant G V₀ W m r₀ k hGsym hGpos hPos0
  unfold absorbInv at hInv
  ipra_rcases hInv as ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hKnz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G K m gain) gain) :=
    symmetric_positive_nonzero (metricGram G K m gain) gain (metricGram_symmetric G K m gain hGsym) h2
  have hV0nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V₀ m r₀) r₀) :=
    symmetric_positive_nonzero (metricGram G V₀ m r₀) r₀ (metricGram_symmetric G V₀ m r₀ hGsym) hPos0
  have hCorth : Γ ⊢[PRAAx] orthProjector G C m := orthProjector_metricProjector G K m gain hGsym hKnz
  have hPV0orth : Γ ⊢[PRAAx] orthProjector G (metricProjector G V₀ m r₀) m :=
    orthProjector_metricProjector G V₀ m r₀ hGsym hV0nz
  have hSub : Γ ⊢[PRAAx] matEq C (matSub (metricProjector G V m r) (metricProjector G V₀ m r₀) m m) m m := by
    ipra_mat_expr [h6]
  have hComm : Γ ⊢[PRAAx] matEq (matMul C (metricProjector G V₀ m r₀) m m m) (zeroMat m m) m m :=
    orthProjector_zero_comm G (metricProjector G V₀ m r₀) C m hGsym hGpos hPV0orth hCorth h7
  have hTr : Γ ⊢[PRAAx] matTrace C m ≐ natCode gain := metricProjector_trace G K m gain hKnz
  exact .andI h1 (.andI h2 (.andI h3 (.andI h4 (.andI h5 (.andI hCorth
    (.andI h6 (.andI hSub (.andI h7 (.andI hComm (.andI hTr h8))))))))))

/-- `(0, 0)` entry of a `1 × 1` matrix product equals the product of `(0, 0)` entries. -/
theorem matMul_1x1_at (A B : PTm n) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A B one one one) zero zero)
      (multiply (cell A zero zero) (cell B zero zero)) := by
  refine rationalEq_of_eq (matMul_cell_single zero_lt_one zero_lt_one zero_lt_one ?_)
  ipra_enter [hk, hne]
  exact .botE _ (.impE hne (Order.eq_zero_of_lt_one hk))

/-- Trace of a `1 × 1` matrix equals its `(0, 0)` entry. -/
theorem matTrace_one (A : PTm n) :
    Γ ⊢[PRAAx] rationalEq (matTrace A one) (cell A zero zero) := by
  have hSucc : Γ ⊢[PRAAx] matTrace A one ≐
      add (sum RationalMatrixTraceAndProjectors.diagSumBody zero A)
        (term RationalMatrixTraceAndProjectors.diagSumBody zero A) :=
    RationalFiniteSum.sum_succ RationalMatrixTraceAndProjectors.diagSumBody zero A
  have hZero : Γ ⊢[PRAAx] sum RationalMatrixTraceAndProjectors.diagSumBody zero A ≐ scalarZero :=
    rational_sum_zero RationalMatrixTraceAndProjectors.diagSumBody A
  have hTerm : term RationalMatrixTraceAndProjectors.diagSumBody zero A = cell A zero zero := by
    rw [RationalFiniteSum.term, RationalMatrixTraceAndProjectors.inst2_diagSumBody]
  have hEq : Γ ⊢[PRAAx] matTrace A one ≐ recode (cell A zero zero) :=
    (hSucc.eqTrans (add_congr hZero (by rw [hTerm]; exact .eqRefl _))).eqTrans
      (add_zero_left (cell A zero zero))
  exact rationalEq_trans (rationalEq_of_eq hEq) (rationalEq_recode (cell A zero zero))

/-- `(0, 0)` entry of `ratInv A one` equals the reciprocal of `cell A zero zero`. -/
theorem ratInv_1x1 (A : PTm n) (hDet : Γ ⊢[PRAAx] nonzero (determinant A one))
    (hNZ : Γ ⊢[PRAAx] nonzero (cell A zero zero)) :
    Γ ⊢[PRAAx] rationalEq (cell (ratInv A one) zero zero) (reciprocal (cell A zero zero)) := by
  have hInvL := ratInv_mul_left A one hDet
  have hAt := matEq_at hInvL zero_lt_one zero_lt_one
  have hId : Γ ⊢[PRAAx] cell (identityMat one) zero zero ≐ scalarOne :=
    identityMat_diag one zero zero zero_lt_one zero_lt_one (.eqRefl _)
  have hMul : Γ ⊢[PRAAx] rationalEq (multiply (cell (ratInv A one) zero zero) (cell A zero zero)) scalarOne :=
    rationalEq_trans (rationalEq_symm (matMul_1x1_at (Γ := Γ) (ratInv A one) A))
      (rationalEq_trans hAt (RationalDivision.rationalEq_of_eq hId))
  have hR := RationalDivision.rationalEq_multiply_congr hMul (rationalEq_refl (reciprocal (cell A zero zero)))
  have hL : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (cell (ratInv A one) zero zero) (cell A zero zero)) (reciprocal (cell A zero zero)))
      (cell (ratInv A one) zero zero) :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq
      ((multiply_associative _ _ _).eqTrans
        ((multiply_congr (.eqRefl _) (RationalDivision.multiply_reciprocal_right _ hNZ)).eqTrans
          (RationalDivision.multiply_one_right _))))
      (rationalEq_recode _)
  have hRhs : Γ ⊢[PRAAx] rationalEq (multiply scalarOne (reciprocal (cell A zero zero)))
      (reciprocal (cell A zero zero)) :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq (RationalDivision.multiply_one_left _))
      (rationalEq_recode _)
  exact ipra_chain rationalEq_trans [rationalEq_symm hL, hR, hRhs]

/-- Cyclic trace formula for a rank-1 `G`-orthogonal projector times a matrix `A`:
`tr(P_u A) ≈ ⟨u, A u⟩_G / ⟨u, u⟩_G`. -/
theorem rankOne_projector_trace_eq (G u A m : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (huPos : Γ ⊢[PRAAx] positive (quadForm G u m)) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matMul (metricProjector G u m one) A m m m) m)
      (divide (bilinearForm G u (matMul A u m m one) m) (quadForm G u m)) := by
  let M1 := metricGram G u m one
  let Au := matMul A u m m one
  let GTu := matMul (transpose u m one) G one m m
  let B1 := matMul (ratInv M1 one) GTu one one m
  have huNZ : Γ ⊢[PRAAx] nonzero (quadForm G u m) := RationalDivision.positive_nonzero huPos
  have hGramNZ : Γ ⊢[PRAAx] nonzero (determinant M1 one) := (positive_metricGram_1x1 hGsym huPos).andE₂
  have hP := metricProjector_eq_explicit (Γ := Γ) G u m one
  have hPA : Γ ⊢[PRAAx] matEq (matMul (metricProjector G u m one) A m m m)
      (matMul u (matMul B1 A one m m) m one m) m m :=
    matEq_trans (matMul_congr_left A m m m hP) (matMul_assoc (Γ := Γ) u B1 A m one m m)
  have hCyc : Γ ⊢[PRAAx] rationalEq (matTrace (matMul (metricProjector G u m one) A m m m) m)
      (matTrace (matMul (matMul B1 A one m m) u one m one) one) :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq (matTrace_congr_matEq hPA))
      (RationalDivision.rationalEq_of_eq (matTrace_mul_cyclic u (matMul B1 A one m m) m one))
  have hTr1 := matTrace_one (Γ := Γ) (matMul (matMul B1 A one m m) u one m one)
  have hReassoc : Γ ⊢[PRAAx] matEq (matMul (matMul B1 A one m m) u one m one)
      (matMul (ratInv M1 one) (matMul GTu Au one m one) one one one) one one :=
    matEq_trans (matMul_assoc (Γ := Γ) B1 A u one m m one)
      (matMul_assoc (Γ := Γ) (ratInv M1 one) GTu Au one one m one)
  have hCell1 := matEq_at hReassoc zero_lt_one zero_lt_one
  have hProd := matMul_1x1_at (Γ := Γ) (ratInv M1 one) (matMul GTu Au one m one)
  have hInv : Γ ⊢[PRAAx] rationalEq (cell (ratInv M1 one) zero zero) (reciprocal (quadForm G u m)) := by
    have hM1nz : Γ ⊢[PRAAx] nonzero (cell M1 zero zero) := huNZ
    exact ratInv_1x1 M1 hGramNZ hM1nz
  have hBilEq : cell (matMul GTu Au one m one) zero zero = bilinearForm G u Au m := rfl
  have hMulEq : Γ ⊢[PRAAx] rationalEq
      (multiply (cell (ratInv M1 one) zero zero) (cell (matMul GTu Au one m one) zero zero))
      (divide (bilinearForm G u Au m) (quadForm G u m)) := by
    have h1 := RationalDivision.rationalEq_multiply_congr hInv
      (rationalEq_refl (cell (matMul GTu Au one m one) zero zero))
    have h2 : Γ ⊢[PRAAx] multiply (reciprocal (quadForm G u m)) (bilinearForm G u Au m) ≐
        divide (bilinearForm G u Au m) (quadForm G u m) := by
      unfold divide
      exact multiply_commutative _ _
    rw [hBilEq] at h1 ⊢
    exact rationalEq_trans h1 (RationalDivision.rationalEq_of_eq h2)
  exact ipra_chain rationalEq_trans [hCyc, hTr1, hCell1, hProd, hMulEq]

private theorem rationalLE_sub_of_add_eq (q0 q c d : PTm n)
    (hAdd : Γ ⊢[PRAAx] rationalEq q0 (add q c))
    (hLe : Γ ⊢[PRAAx] rationalLE d c) :
    Γ ⊢[PRAAx] rationalLE q (subtract q0 d) := by
  have hToLe : Γ ⊢[PRAAx] zle (numeratorOf d * ZT.ofNat (denominatorOf c))
      (numeratorOf c * ZT.ofNat (denominatorOf d)) := RationalArgmin.to_zle d c hLe
  let uQC := numeratorOf q * ZT.ofNat (denominatorOf c) + numeratorOf c * ZT.ofNat (denominatorOf q)
  let dQC := denominatorOf q * denominatorOf c
  have hRepQC : Γ ⊢[PRAAx] represents (add q c) uQC dQC :=
    represents_add q c (numeratorOf q) (numeratorOf c) (denominatorOf q) (denominatorOf c)
      (represents_self q) (represents_self c)
  have hdQC : Γ ⊢[PRAAx] le one dQC :=
    positive_product (RationalNormalForm.denominator_positive q) (RationalNormalForm.denominator_positive c)
  let uSub := uQC * ZT.ofNat (denominatorOf d) + (-(numeratorOf d)) * ZT.ofNat dQC
  let dSub := dQC * denominatorOf d
  have hRepSub : Γ ⊢[PRAAx] represents (subtract (add q c) d) uSub dSub :=
    represents_add (add q c) (negative d) uQC (-(numeratorOf d)) dQC (denominatorOf d)
      hRepQC (RationalArithmetic.negative_value d)
  have hdSub : Γ ⊢[PRAAx] le one dSub :=
    positive_product hdQC (RationalNormalForm.denominator_positive d)
  have hSubLe : Γ ⊢[PRAAx] rationalLE q (subtract (add q c) d) := by
    refine order_of_representations q (subtract (add q c) d) (numeratorOf q) uSub (denominatorOf q) dSub
      (represents_self q) hRepSub (RationalNormalForm.denominator_positive q) hdSub ?_
    let lhs := numeratorOf d * ZT.ofNat (denominatorOf c)
    let rhs := numeratorOf c * ZT.ofNat (denominatorOf d)
    let gap := monus (rhs.pos + lhs.neg) (lhs.pos + rhs.neg)
    have hZ := zle_toZ hToLe
    refine zle_of_toZ ((denominatorOf q * denominatorOf q) * gap) ?_
    change ZT.toZ Γ lhs + Groth.ι (Q.mk Γ gap) = ZT.toZ Γ rhs at hZ
    simp only [uSub, uQC, dSub, dQC, lhs, rhs,
      ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul] at hZ ⊢
    linear_combination Groth.ι (Q.mk Γ (denominatorOf q)) * Groth.ι (Q.mk Γ (denominatorOf q)) * hZ
  exact rationalLE_of_rationalEq_right
    (RationalDivision.rationalEq_subtract_congr (rationalEq_symm hAdd) (rationalEq_refl d)) hSubLe

private theorem rationalEq_sub_of_add_eq (q0 q c : PTm n)
    (hAdd : Γ ⊢[PRAAx] rationalEq q0 (add q c)) :
    Γ ⊢[PRAAx] rationalEq q (subtract q0 c) := by
  have hSubSelf : Γ ⊢[PRAAx] add c (negative c) ≐ scalarZero := RationalDivision.subtract_self c
  have hAssoc : Γ ⊢[PRAAx] add (add q c) (negative c) ≐ add q (add c (negative c)) :=
    add_associative q c (negative c)
  have hZero : Γ ⊢[PRAAx] add q (add c (negative c)) ≐ recode q :=
    (add_congr (.eqRefl q) hSubSelf).eqTrans (RationalDivision.add_zero_right q)
  have hCancel : Γ ⊢[PRAAx] rationalEq (subtract (add q c) c) q :=
    rationalEq_trans (RationalDivision.rationalEq_of_eq (hAssoc.eqTrans hZero)) (rationalEq_recode q)
  exact rationalEq_trans (rationalEq_symm hCancel)
    (RationalDivision.rationalEq_subtract_congr (rationalEq_symm hAdd) (rationalEq_refl c))

/-- Additive trace-energy splitting across one column-block absorption step:
`tr(Q₀ A) ≈ tr(Q A) + tr(C A)` and `tr(Q A) ≈ tr(Q₀ A) - tr(C A)`. -/
theorem absorbCols_energy_split (G₁ G₂ P₀ V₀ W M m r₀ k : PTm n)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G₂ V₀ m r₀) r₀) :
    let V := absorbBasis G₂ V₀ W m r₀ k
    let r := absorbRank G₂ V₀ W m r₀ k
    let C := kernelCompProj G₂ V₀ W m r₀ k
    let Q₀ := metricComplementProjector G₂ V₀ m r₀
    let Q := metricComplementProjector G₂ V m r
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx]
      rationalEq (matTrace (matMul Q₀ A m m m) m)
        (add (matTrace (matMul Q A m m m) m) (matTrace (matMul C A m m m) m)) ⋏
      rationalEq (matTrace (matMul Q A m m m) m)
        (subtract (matTrace (matMul Q₀ A m m m) m) (matTrace (matMul C A m m m) m)) := by
  intro V r C Q₀ Q A
  have hKC := absorbCols_kernel_complement G₂ V₀ W m r₀ k hG₂sym hG₂pos hPos0
  have hAdd := hKC.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hMulSplit : Γ ⊢[PRAAx] matEq (matMul Q₀ A m m m)
      (matAdd (matMul Q A m m m) (matMul C A m m m) m m) m m := by
    unfold Q₀ Q metricComplementProjector
    ipra_mat_expr [hAdd]
  have hTrEq : Γ ⊢[PRAAx] matTrace (matMul Q₀ A m m m) m ≐
      add (matTrace (matMul Q A m m m) m) (matTrace (matMul C A m m m) m) :=
    (matTrace_congr_matEq hMulSplit).eqTrans (matTrace_add (matMul Q A m m m) (matMul C A m m m) m)
  have hREq := RationalDivision.rationalEq_of_eq hTrEq
  have hSubEq := rationalEq_sub_of_add_eq _ _ _ hREq
  exact .andI hREq hSubEq

/-- Residual Hilbert-Schmidt energy contraction across one column-block absorption step:
for any `G₂`-orthogonal projector `D` absorbed by `C`, `tr(Q A) ≤ tr(Q₀ A) - tr(D A)`. -/
theorem absorbCols_residual_energy_le (G₁ G₂ P₀ V₀ W D M m r₀ k : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G₂ V₀ m r₀) r₀)
    (hD : Γ ⊢[PRAAx] orthProjector G₂ D m)
    (hAbs : Γ ⊢[PRAAx] matEq (matMul (kernelCompProj G₂ V₀ W m r₀ k) D m m m) D m m) :
    let V := absorbBasis G₂ V₀ W m r₀ k
    let r := absorbRank G₂ V₀ W m r₀ k
    let Q₀ := metricComplementProjector G₂ V₀ m r₀
    let Q := metricComplementProjector G₂ V m r
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul Q A m m m) m)
      (subtract (matTrace (matMul Q₀ A m m m) m) (matTrace (matMul D A m m m) m)) := by
  intro V r Q₀ Q A
  have hKC := absorbCols_kernel_complement G₂ V₀ W m r₀ k hG₂sym hG₂pos hPos0
  have hCorth := hKC.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hSplit := (absorbCols_energy_split G₁ G₂ P₀ V₀ W M m r₀ k hG₂sym hG₂pos hPos0).andE₁
  have hCon := matrix_greedy_energy_contraction G₁ G₂ P₀ (kernelCompProj G₂ V₀ W m r₀ k) D M m
    hG₁sym hG₁pos hG₂sym hG₂pos hCorth hD hAbs
  exact rationalLE_sub_of_add_eq _ _ _ _ hSplit hCon

/-- Rank-1 vector specialization of residual energy contraction:
if `⟨u, u⟩_{G₂} > 0` and `C u = u`, then `tr(Q A) ≤ tr(Q₀ A) - ⟨u, A u⟩_{G₂} / ⟨u, u⟩_{G₂}`. -/
theorem absorbCols_residual_energy_le_vec (G₁ G₂ P₀ V₀ W u M m r₀ k : PTm n)
    (hG₁sym : Γ ⊢[PRAAx] symmetric G₁ M) (hG₁pos : Γ ⊢[PRAAx] positivePivots G₁ M)
    (hG₂sym : Γ ⊢[PRAAx] symmetric G₂ m) (hG₂pos : Γ ⊢[PRAAx] positivePivots G₂ m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G₂ V₀ m r₀) r₀)
    (huPos : Γ ⊢[PRAAx] positive (quadForm G₂ u m))
    (hAbsU : Γ ⊢[PRAAx] matEq (matMul (kernelCompProj G₂ V₀ W m r₀ k) u m m one) u m one) :
    let V := absorbBasis G₂ V₀ W m r₀ k
    let r := absorbRank G₂ V₀ W m r₀ k
    let Q₀ := metricComplementProjector G₂ V₀ m r₀
    let Q := metricComplementProjector G₂ V m r
    let A := matMul (rectMetricAdjoint G₁ G₂ P₀ M m) P₀ m M m
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul Q A m m m) m)
      (subtract (matTrace (matMul Q₀ A m m m) m)
        (divide (bilinearForm G₂ u (matMul A u m m one) m) (quadForm G₂ u m))) := by
  intro V r Q₀ Q A
  let D := metricProjector G₂ u m one
  let C := kernelCompProj G₂ V₀ W m r₀ k
  have huNZ : Γ ⊢[PRAAx] nonzero (determinant (metricGram G₂ u m one) one) :=
    (positive_metricGram_1x1 hG₂sym huPos).andE₂
  have hD : Γ ⊢[PRAAx] orthProjector G₂ D m := orthProjector_metricProjector G₂ u m one hG₂sym huNZ
  have hAbsD : Γ ⊢[PRAAx] matEq (matMul C D m m m) D m m := by
    let Tu := matMul (ratInv (metricGram G₂ u m one) one)
      (matMul (transpose u m one) G₂ one m m) one one m
    have hDexp := metricProjector_eq_explicit (Γ := Γ) G₂ u m one
    exact matEq_trans (matMul_congr_right C m m m hDexp)
      (matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) C u Tu m m one m))
        (matEq_trans (matMul_congr_left Tu m one m hAbsU) (matEq_symm hDexp)))
  have hLeD := absorbCols_residual_energy_le G₁ G₂ P₀ V₀ W D M m r₀ k
    hG₁sym hG₁pos hG₂sym hG₂pos hPos0 hD hAbsD
  have hTrD := rankOne_projector_trace_eq G₂ u A m hG₂sym huPos
  exact rationalLE_of_rationalEq_right
    (RationalDivision.rationalEq_subtract_congr (rationalEq_refl _) hTrD) hLeD

/-! ## Section 4: Full-Rank Auxiliary Basis Completion -/

/-- Full-rank auxiliary basis completion obtained by absorbing `identityMat m` into `V₀` (`m × r₀`). -/
def completeBasis (G V₀ m r₀ : PTm n) : PTm n :=
  absorbBasis G V₀ (identityMat m) m r₀ m

/-- Output column rank of `completeBasis G V₀ m r₀` (proved equal to `m`). -/
def completeBasisRank (G V₀ m r₀ : PTm n) : PTm n :=
  absorbRank G V₀ (identityMat m) m r₀ m

/-- Number of standard basis columns absorbed during completion (`m - r₀`). -/
def completeBasisGain (G V₀ m r₀ : PTm n) : PTm n :=
  absorbGain G V₀ (identityMat m) m r₀ m

/-- Index table recording which columns of `identityMat m` form the second cohort. -/
def completeBasisIdx (G V₀ m r₀ : PTm n) : PTm n :=
  absorbIdx G V₀ (identityMat m) m r₀ m

ipra_subst completeBasis [subst_absorbBasis, subst_identityMat]
ipra_subst completeBasisRank [subst_absorbRank, subst_identityMat]
ipra_subst completeBasisGain [subst_absorbGain, subst_identityMat]
ipra_subst completeBasisIdx [subst_absorbIdx, subst_identityMat]

/-- Column `j < m` of `identityMat m` agrees with the `j`-th standard basis vector `stdBasisVec m j`. -/
theorem colVec_identityMat_eq_stdBasisVec (m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (colVec (identityMat m) m j) (stdBasisVec m j) m one := by
  unfold matEq RationalMatrixAlgebra.matEqRow
  ipra_enter [hr, hc] with [hj] using
    [subst_colVec, subst_identityMat, subst_stdBasisVec, subst_cell, subst_rationalEq]
  ipra_rw [Order.eq_zero_of_lt_one hc] using [subst_rationalEq, subst_cell]
  exact rationalEq_of_eq ((colVec_at _ _ _ _ hr).eqTrans
    ((identityMat_at _ _ _ hr hj).eqTrans (stdBasisVec_at _ _ _ hr).eqSymm))

/-- A leading block has the same columns as the original matrix up to its width. -/
theorem colVec_eq_subMat_colVec {B V₀ m r₀ i : PTm n}
    (hSub : Γ ⊢[PRAAx] matEq (subMat B zero zero m r₀) V₀ m r₀)
    (hi : Γ ⊢[PRAAx] lt i r₀) :
    Γ ⊢[PRAAx] matEq (colVec B m i) (colVec V₀ m i) m one :=
  colVec_congr_matEq (matEq_trans (matEq_symm (subMat_full B m r₀)) hSub) hi

/-- The entry of the generated Gram matrix is the actual code of the
bilinear pairing of its two columns, including off the diagonal. -/
theorem metricGram_cell_code (G V m r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (metricGram G V m r) i j ≐ bilinearForm G (colVec V m i) (colVec V m j) m := by
  have row := le_congr (succ_eq_add_one i) (.eqRefl r) hi
  have col := le_congr (succ_eq_add_one j) (.eqRefl r) hj
  have block := metric_gram_block_code (V := V) (m := m) G row col
    (matEq_refl _ m one) (matEq_refl _ m one)
  have entry := (subMat_at (Γ := Γ) (metricGram G V m r) i j one one zero zero
    zero_lt_one zero_lt_one).eqTrans (cell_congr (.eqRefl _) (add_zero i) (add_zero j))
  exact entry.eqSymm.eqTrans (cell_congr block (.eqRefl zero) (.eqRefl zero))

/-- The `(i, i)` diagonal entry is the quadratic form on column `i`. -/
theorem metricGram_diag_eq_quadForm (G V m r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram G V m r) i i) (quadForm G (colVec V m i) m) :=
  rationalEq_of_eq (metricGram_cell_code G V m r i i hi hi)

/-- Absorbing `identityMat m` into `V₀` (`m × r₀`) reaches exact rank `m` and preserves
positive-pivots Gram conditioning. -/
theorem completeBasis_rank_eq_m (G V₀ m r₀ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    let B := completeBasis G V₀ m r₀
    let r := completeBasisRank G V₀ m r₀
    let gain := completeBasisGain G V₀ m r₀
    let idx := completeBasisIdx G V₀ m r₀
    Γ ⊢[PRAAx] (r ≐ m) ⋏ (m ≐ r₀ + gain) ⋏
      positivePivots (metricGram G B m m) m ⋏
      matEq (subMat B zero zero m r₀) V₀ m r₀ ⋏
      absorbIdxMatch B (identityMat m) m r₀ idx gain m := by
  intro B r gain idx
  have hKC := absorbCols_kernel_complement G V₀ (identityMat m) m r₀ m hGsym hGpos hPos0
  have hPosV := hKC.andE₁
  have hR := hKC.andE₂.andE₂.andE₁
  have hSub := hKC.andE₂.andE₂.andE₂.andE₁
  have hPW := hKC.andE₂.andE₂.andE₂.andE₂.andE₁
  have hIdx := hKC.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hFull := subMat_full (Γ := Γ) (identityMat m) m m
  have hIdR := matMul_id_right (Γ := Γ) (metricProjector G B m r) m m
  have hL := matMul_congr_right (metricProjector G B m r) m m m hFull
  have hPVeqId : Γ ⊢[PRAAx] matEq (metricProjector G B m r) (identityMat m) m m :=
    ipra_chain matEq_trans [matEq_symm hIdR, matEq_symm hL, hPW, hFull]
  have hVnz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G B m r) r) :=
    symmetric_positive_nonzero (metricGram G B m r) r (metricGram_symmetric G B m r hGsym) hPosV
  have hTrPV := metricProjector_trace G B m r hVnz
  have hTrId := matTrace_id (Γ := Γ) m
  have hTrEq := matTrace_congr_matEq hPVeqId
  have hRm : Γ ⊢[PRAAx] r ≐ m :=
    natCode_inj (ipra_chain rationalEq_trans [rationalEq_of_eq hTrPV.eqSymm, rationalEq_of_eq hTrEq,
      rationalEq_of_eq hTrId])
  have hM : Γ ⊢[PRAAx] m ≐ r₀ + gain := hRm.eqSymm.eqTrans hR
  have hGramEq : Γ ⊢[PRAAx] metricGram G B m r ≐ metricGram G B m m := by
    ipra_congr (metricGram (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl G, .eqRefl B, .eqRefl m, hRm] using [subst_metricGram]
  have hPosBm : Γ ⊢[PRAAx] positivePivots (metricGram G B m m) m :=
    positivePivots_congr hGramEq hRm hPosV
  exact .andI hRm (.andI hM (.andI hPosBm (.andI hSub hIdx)))

/-- The Gram matrix of `completeBasis G V₀ m r₀` has positive Schur pivots. -/
theorem completeBasis_gram_positivePivots (G V₀ m r₀ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    Γ ⊢[PRAAx] positivePivots (gramMatrix G (completeBasis G V₀ m r₀) m) m :=
  (completeBasis_rank_eq_m G V₀ m r₀ hGsym hGpos hPos0).andE₂.andE₂.andE₁

/-- The completed auxiliary basis `completeBasis G V₀ m r₀` has nonzero determinant. -/
theorem completeBasis_nonzero_det (G V₀ m r₀ : PTm n)
    (hGsym : Γ ⊢[PRAAx] symmetric G m) (hGpos : Γ ⊢[PRAAx] positivePivots G m)
    (hPos0 : Γ ⊢[PRAAx] positivePivots (metricGram G V₀ m r₀) r₀) :
    Γ ⊢[PRAAx] nonzero (determinant (completeBasis G V₀ m r₀) m) := by
  let B := completeBasis G V₀ m r₀
  have pos := completeBasis_gram_positivePivots G V₀ m r₀ hGsym hGpos hPos0
  have nz := symmetric_positive_nonzero (metricGram G B m m) m (metricGram_symmetric G B m m hGsym) pos
  exact (metricGram_nonzero_factors nz).andE₂

end LeanProofs.IPRA.Analysis.RationalOrthogonalBasis
