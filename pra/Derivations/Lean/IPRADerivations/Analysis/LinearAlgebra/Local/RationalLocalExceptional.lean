import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.SumOrder

/-!
# `p`-Local Perturbation Inversion, Elementary-Divisor Retractions, Layer Counting, and Adjugates

General `p`-local linear algebra module outside `GRH/` supplying the finite local
linear algebra mechanisms from `rh_price.tex` (§§359–378) and `rh_reference.tex` (§66):

- **Section 0 (Matrix ring distributivity & inverse uniqueness)**:
  `matMul_add_right`, `matMul_add_left`, `matNeg_eq_scaleMat`, `matMul_neg_left`,
  `matMul_neg_right`, `scaleMat_add`, `scaleMat_neg`, `matInv_unique`.
- **Section 1 (`p`-unit perturbation & near-identity unimodularity)**:
  `unit_add_atLeast_one`, `unit_sub_atLeast_one`, `unitDiagOffPDiv`, `gaussDiagOneStep`,
  `gaussDiagState`, `unitDiagOffPDiv_det_unit`, `unitDiagOffPDiv_unimodular`,
  `pDivRect`, `nearId_unimodular`, `nearId_add_unimodular`, `nearIdInv`,
  `nearId_scale_unimodular`, `exact_factor_of_near_inverse`.
- **Section 2 (Elementary-divisor retraction & exceptional-prime exact inclusion)**:
  `antitone_bool_sum_prefix`, `projCompl`, `keepCount`, `retainedCols`, `retainedCoord`,
  `omittedQuot`, `retractMat`, `edgeCoeffMat`, `retract_smith_decompose`, and
  `exceptional_prime_exact_inclusion`.
- **Section 3 (Smith layer-counting & truncated torsion-length equivalence)**:
  `truncBody`, `layerRowBody`, `layerCount`, `layerCountSum`,
  `sum_min_eq_sum_layerCount`, `sum_eq_sum_layerCount`, `sum_le_iff_trunc_le`,
  `rowLatticeVal_eq_diagValSum_smithS`, `rowLatticeVal_eq_smith_layerCount`, and
  `rowLatticeVal_le_iff_trunc`.
- **Section 4 (`p`-local adjugate & symmetric projection denominator criterion)**:
  `adjMat`, `adjMat_mul_right`, `adjMat_mul_left`, `integralRect_adjMat`,
  `inv_sandwich_integral_iff`, `scaled_inv_sandwich_integral_iff`, `symmProj`,
  and `symmProj_den_iff_adj_div`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalExceptional

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2 congrInst2 sumF sum_zero sum_succ'
  sum_congr_bounded sum_add addBody inst2_addBody term_le_sum
  sum_le_params sum_one_body sum_zero_of_bounded sum_zero_of_all)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne embed
  embed_eq_iff embed_congr embed_canonical embed_zero embed_multiply)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalAlgebra (add_congr add_commutative add_associative multiply_congr
  multiply_commutative multiply_associative multiply_add multiply_negative negative_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply negative recode subst_add subst_multiply subst_negative
  multiply_guard)
open RationalDivision (divide divide_congr subst_divide subtract subtract_self subst_subtract
  reciprocal reciprocal_nonzero reciprocal_guard subst_reciprocal add_zero_left add_zero_right
  multiply_zero_left multiply_zero_right multiply_one_left multiply_one_right
  multiply_reciprocal_right multiply_reciprocal_left multiply_divide_cancel
  divide_multiply_right rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_add_congr rationalEq_multiply_congr rationalEq_negative_congr
  add_rationalEq_congr multiply_rationalEq_congr negative_rationalEq_congr
  rationalEq_zero_of_zabs_eq_zero)
open RationalDeterminantPrimeIntegral (integral integral_add integral_multiply integral_negative
  denominator_valuation_zero subst_integral determinant_integral)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeSumFloor (atLeast subst_atLeast scale_iff floor_of_equal)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio
  value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder (value_one value_negative value_reciprocal value_divide
  atLeast_mono atLeast_congr_bound atLeast_zero_of_integral atLeast_scalarZero
  atLeast_of_rationalEq_zero atLeast_negative atLeast_add atLeast_subtract atLeast_multiply
  atLeast_divide atLeast_divide_exact integral_divide_of_le integral_divide_of_atLeast
  zle_refl zle_trans zle_congr zle_add zle_neg zle_antisymm nonzero_of_rationalEq
  not_nonzero_of_rationalEq_zero nonzero_negative nzBit subst_nzBit)
open RationalMatrixAlgebra (isLt condVal isLt_congr isLt_of_lt isLt_of_le isLt_cases
  condVal_congr condVal_one condVal_zero subst_isLt subst_condVal
  cell_congr isEq_self isEq_of_eq isEq_of_ne subst_succ_eq_shift subst_up_shift
  identityMat subst_identityMat identityMat_at identityMat_diag identityMat_off
  diagMat subst_diagMat diagMat_diag diagMat_off
  unimodular subst_unimodular unimodular_identity unimodular_comp unimodular_det_unit
  wellFormed_congr wellFormedRect wellFormedRect_intro wellFormedRect_at wellFormedRect_matMul
  wellFormedRect_identityMat subst_wellFormedRect
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq integralRect_matMul
  integralRect_identityMat integralRect_diagMat integralMatrix_of_integralRect subst_integralRect
  integral_congr integral_zero integral_one integral_of_rationalEq
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left
  matMul_id_right matMul_diag_right matMul_diag_left matMul_cell_embedding qsum_single_term
  subst_matMul determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left
  hcatMat_right integralRect_hcatMat vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  integralRect_vcatMat blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr
  blockDiagMat_bl blockDiagMat_br integralRect_blockDiagMat)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at wellFormedRect_zeroMat
  integralRect_zeroMat matNeg subst_matNeg matNeg_at wellFormedRect_matNeg integralRect_matNeg
  matNeg_congr_matEq matAdd subst_matAdd matAdd_at wellFormedRect_matAdd integralRect_matAdd
  matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc
  matEq_hcatMat matEq_vcatMat matEq_blockDiagMat matMul_zero_left matMul_zero_right
  matMul_vcat_left matMul_hcat_vcat determinant_transpose)
open RationalElementaryMatrices (negVec)
open RationalPivotElimination (colPivotElimMat subst_colPivotElimMat rowPivotElimMat
  subst_rowPivotElimMat colElimVec subst_colElimVec colElimVec_at rowElimVec subst_rowElimVec
  rowElimVec_at matMul_colPivotElim_left_miss matMul_colPivotElim_left_hit unimodular_colPivotElim
  matMul_rowPivotElim_right_miss matMul_rowPivotElim_right_hit unimodular_rowPivotElim
  packState subst_packState stS stL stLinv stR stRinv
  subst_stS subst_stL subst_stLinv subst_stR subst_stRinv
  stS_pack stL_pack stLinv_pack stR_pack stRinv_pack
  smithPrefixZero subst_smithPrefixZero smithPrefixZero_at)
open RationalLocalSmith (minNat subst_minNat minNat_congr minNat_le_left minNat_le_right
  minNat_eq_or minNat_self smithS smithL smithLinv smithR smithRinv
  subst_smithS subst_smithL subst_smithLinv subst_smithR subst_smithRinv
  local_smith_unimodular_left local_smith_unimodular_right local_smith_integral
  local_smith_factorization local_smith_off_diag_zero local_smith_diag_div
  isDiagMat isDiagMat_intro isDiagMat_at subst_isDiagMat isDiagMat_smithS
  diagValBody diagValSum subst_diagValSum toZ_diagValSum_zero toZ_diagValSum_succ
  determinant_diag_eq_prod diagProd_nonzero_iff determinant_diag_val
  nonzero_or_rationalEq_zero nonzero_multiply_iff
  local_smith_square_nonzero_iff local_smith_square_det_val)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
  integralRect_scaleMat diagInvVec diagInvVec_at diagInvMat subst_diagInvMat
  ratSmithInv subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left
  localSmithInv subst_localSmithInv localSmithInv_mul_right localSmithInv_mul_left
  unimodular_of_det_val_zero)
open RationalLocalLattice (subMat_zero_at zeroRowsFrom zeroRowsFrom_intro zeroRowsFrom_at
  matMul_zeroTail_eq_leftCols matMul_hcat_right rowBasis rowLatticeVal hasFullColRank
  rowLatticeVal_le_of_integral_comb rowLatticeVal_antitone rowBasis_det_val
  rowBasisCoord rowBasisCoord_integral rowBasis_span_eq)
open RationalLocalOptimalCarry (rowLatticeVal_mul_right integralRect_transpose
  transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalDefect (integralRect_subMat matEq_subMat matEq_vcat_subMat matEq_hcat_subMat
  matMul_subMat_rows matMul_subMat_cols matEq_identityMat_blockDiag matEq_eq_matNeg_of_matAdd_zero)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalarDot scalar_body_at)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fin_succ_zero {k : ℕ} : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := rfl
private theorem fin_succ_one {k : ℕ} : Fin.succ (1 : Fin (k + 1 + 1)) = (2 : Fin (k + 1 + 1 + 1)) := rfl
@[simp] private theorem up_inst_zero (a : PTm n) : Syn.up (Syn.inst a) (0 : Fin (n + 1 + 1)) = var 0 := rfl
@[simp] private theorem up_inst_one (a : PTm n) : Syn.up (Syn.inst a) (1 : Fin (n + 1 + 1)) = Syn.shift a := rfl
@[simp] private theorem up2_one {l : ℕ} (σ : Fin n → PTm l) :
    Syn.up (Syn.up σ) (1 : Fin (n + 1 + 1)) = var 1 := rfl
@[simp] private theorem up2_inst_one (a : PTm n) :
    Syn.up (Syn.up (Syn.inst a)) (1 : Fin (n + 1 + 1 + 1)) = var 1 := rfl
@[simp] private theorem up2_inst_two (a : PTm n) :
    Syn.up (Syn.up (Syn.inst a)) (2 : Fin (n + 1 + 1 + 1)) = Syn.shift (Syn.shift a) := rfl
@[simp] private theorem up3_zero {m : ℕ} (σ : Fin n → PTm m) :
    Syn.up (Syn.up (Syn.up σ)) (0 : Fin (n + 1 + 1 + 1)) = var 0 := rfl
@[simp] private theorem up3_one {m : ℕ} (σ : Fin n → PTm m) :
    Syn.up (Syn.up (Syn.up σ)) (1 : Fin (n + 1 + 1 + 1)) = var 1 := rfl
@[simp] private theorem up3_two {m : ℕ} (σ : Fin n → PTm m) :
    Syn.up (Syn.up (Syn.up σ)) (2 : Fin (n + 1 + 1 + 1)) = var 2 := rfl

private theorem subst_one {l : ℕ} (σ : Fin n → PTm l) : Syn.subst σ (one : PTm n) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  LeanProofs.IPRA.zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  LeanProofs.IPRA.add_zero a

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  LeanProofs.IPRA.le_add_right a b

private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  LeanProofs.IPRA.le_add_left a b

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) := by
  have sp : Γ ⊢[PRAAx] c ≐ succ b + monus c (succ b) := eq_add_of_le (Γ := Γ) h
  have eqSum : Γ ⊢[PRAAx] succ (a + b) + monus c (succ b) ≐ a + c := by
    apply deriveNat
    have hs := natEq sp
    simp only [Q.mk_add, Q.mk_succ, map_add, map_one] at hs ⊢
    linear_combination -hs
  exact le_congr (.eqRefl (succ (a + b))) eqSum (ipra_le_add_right (succ (a + b)) (monus c (succ b)))

private theorem ipra_lt_trans {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] lt a b)
    (h₂ : Γ ⊢[PRAAx] lt b c) : Γ ⊢[PRAAx] lt a c :=
  lt_of_lt_of_le h₁ (le_of_lt h₂)

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem subst_zle {l : ℕ} (σ : Fin n → PTm l) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

private theorem matEq_of_eq {A B : PTm n} (M N : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N := by
  refine matEq_intro A B M N ?_
  have h₂ : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
      Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      cell (Syn.shift (Syn.shift A)) (var 1) (var 0) ≐
      cell (Syn.shift (Syn.shift B)) (var 1) (var 0) :=
    cell_congr (by simpa only [List.map_map, Fm.shift, Syn.shift, Fm.subst_eq] using h.shift.shift.wk.wk)
      (.eqRefl (var 1)) (.eqRefl (var 0))
  exact rationalEq_of_eq h₂

private theorem matEq_subMat_zero_id (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat A zero zero M N) A M N := by
  refine matEq_intro _ A M N ?_
  simpa only [Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using
    rationalEq_of_eq (subMat_zero_at (Syn.shift (Syn.shift A))
      (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift N)) (var 1) (var 0) Prf.hyp1 Prf.hyp0)

private theorem matEq_subMat_identityMat (r M : PTm n) (hr : Γ ⊢[PRAAx] le r M) :
    Γ ⊢[PRAAx] matEq (subMat (identityMat M) zero zero r r) (identityMat r) r r := by
  refine matEq_intro _ _ r r ?_
  let r₂ := Syn.shift (Syn.shift r)
  let M₂ := Syn.shift (Syn.shift M)
  let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr₂ : Δ ⊢[PRAAx] le r₂ M₂ := by
    simpa only [Δ, r₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hr.shift.shift.wk.wk
  have hiM : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_of_lt_of_le Prf.hyp1 hr₂
  have hjM : Δ ⊢[PRAAx] lt (var 0) M₂ := lt_of_lt_of_le Prf.hyp0 hr₂
  have hsub : Δ ⊢[PRAAx] cell (subMat (identityMat M₂) zero zero r₂ r₂) (var 1) (var 0) ≐
      cell (identityMat M₂) (var 1) (var 0) :=
    subMat_zero_at (identityMat M₂) r₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hmid : Δ ⊢[PRAAx] cell (identityMat M₂) (var 1) (var 0) ≐
      cell (identityMat r₂) (var 1) (var 0) :=
    (identityMat_at M₂ (var 1) (var 0) hiM hjM).eqTrans
      (identityMat_at r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
  simpa only [Δ, r₂, M₂, Syn.shift, subst_subMat, subst_identityMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hsub.eqTrans hmid)

private theorem identityMat_diag' (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (identityMat m) i i ≐ scalarOne :=
  (identityMat_at m i i hi hi).eqTrans (condVal_one (isEq_self i))

private theorem det_val_of_matEq {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A B m m) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (value p (determinant B m)) :=
  congr_value p (determinant A m) (determinant B m) hp hB (determinant_congr_matEq A B m heq)

private theorem det_val_split_mul {p A B C m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A (matMul B C m m m) m m)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] (nonzero (determinant B m) ⋏ nonzero (determinant C m)) ⋏
      ZT.eq (value p (determinant A m)) (value p (determinant B m) + value p (determinant C m)) := by
  have hdetEq := rationalEq_trans (determinant_congr_matEq A (matMul B C m m m) m heq)
    (determinant_matMul (Γ := Γ) B C m)
  have hnzProd : Γ ⊢[PRAAx] nonzero (multiply (determinant B m) (determinant C m)) :=
    nonzero_of_rationalEq hA (rationalEq_symm hdetEq)
  have hnzBC : Γ ⊢[PRAAx] nonzero (determinant B m) ⋏ nonzero (determinant C m) :=
    (nonzero_multiply_iff (determinant B m) (determinant C m)).iffMp hnzProd
  have hvm := value_multiply p (determinant B m) (determinant C m) hp hnzBC.andE₁ hnzBC.andE₂
  have hc := congr_value p (determinant A m)
    (multiply (determinant B m) (determinant C m)) hp hvm.andE₁ hdetEq
  exact .andI hnzBC (zt_eq_trans hc.andE₂ hvm.andE₂)

private theorem ratEq_add_zero_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add scalarZero x) x :=
  rationalEq_trans (rationalEq_of_eq (add_zero_left x)) (rationalEq_recode x)

private theorem ratEq_add_zero_right (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add x scalarZero) x :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right x)) (rationalEq_recode x)

private theorem ratEq_add_zero_zero {x y : PTm n}
    (hx : Γ ⊢[PRAAx] rationalEq x scalarZero) (hy : Γ ⊢[PRAAx] rationalEq y scalarZero) :
    Γ ⊢[PRAAx] rationalEq (add x y) scalarZero :=
  rationalEq_trans (rationalEq_add_congr hx hy) (ratEq_add_zero_left scalarZero)

private theorem ratEq_mul_zero_left {x : PTm n} (y : PTm n)
    (hx : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr hx (rationalEq_refl y))
    (rationalEq_of_eq (multiply_zero_left y))

private theorem ratEq_mul_zero_right (x : PTm n) {y : PTm n}
    (hy : Γ ⊢[PRAAx] rationalEq y scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl x) hy)
    (rationalEq_of_eq (multiply_zero_right x))

private theorem ratEq_mul_neg_one_left (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (negative x) (multiply (negative scalarOne) x) := by
  have h1 : Γ ⊢[PRAAx] rationalEq (multiply (negative scalarOne) x) (negative (recode x)) :=
    rationalEq_of_eq ((multiply_commutative (negative scalarOne) x).eqTrans
      ((multiply_negative x scalarOne).eqTrans (negative_congr (multiply_one_right x))))
  exact rationalEq_trans (rationalEq_negative_congr (rationalEq_symm (rationalEq_recode x)))
    (rationalEq_symm h1)

private theorem ratEq_neg_zero : Γ ⊢[PRAAx] rationalEq (negative (scalarZero : PTm n)) scalarZero :=
  rationalEq_trans (ratEq_mul_neg_one_left scalarZero)
    (rationalEq_of_eq (multiply_zero_right (negative scalarOne)))

private theorem ratEq_add_neg_self (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add x (negative x)) scalarZero :=
  rationalEq_of_eq (subtract_self x)

private theorem ratEq_add_neg_div_mul_left (x y : PTm n) (hy : Γ ⊢[PRAAx] nonzero y) :
    Γ ⊢[PRAAx] rationalEq (add x (multiply (negative (divide x y)) y)) scalarZero := by
  have hm : Γ ⊢[PRAAx] rationalEq (multiply (negative (divide x y)) y) (negative x) := by
    have h1 : Γ ⊢[PRAAx] multiply (negative (divide x y)) y ≐ negative (recode x) :=
      (multiply_commutative _ y).eqTrans
        ((multiply_negative y (divide x y)).eqTrans
          (negative_congr ((multiply_commutative y (divide x y)).eqTrans
            (multiply_divide_cancel x y hy))))
    exact rationalEq_trans (rationalEq_of_eq h1) (rationalEq_negative_congr (rationalEq_recode x))
  exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl x) hm) (ratEq_add_neg_self x)

private theorem ratEq_add_mul_neg_div_right (x y : PTm n) (hy : Γ ⊢[PRAAx] nonzero y) :
    Γ ⊢[PRAAx] rationalEq (add x (multiply y (negative (divide x y)))) scalarZero := by
  have hm : Γ ⊢[PRAAx] multiply y (negative (divide x y)) ≐ multiply (negative (divide x y)) y :=
    multiply_commutative _ _
  exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl x) (rationalEq_of_eq hm))
    (ratEq_add_neg_div_mul_left x y hy)

private theorem ratEq_unit_of_rationalEq {p x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] rationalEq x y)
    (hy : Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p y) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (value p x) (ZT.ofNat zero) := by
  have hc := congr_value p x y hp hy.andE₁ heq
  exact .andI hc.andE₁ (zt_eq_trans hc.andE₂ hy.andE₂)

private theorem nzBit_zero' {m : PTm n} (h : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] nzBit m ≐ zero := by
  have e : Γ ⊢[PRAAx] PTm.monus one m ≐ one :=
    (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)
  exact (congrMonus (.eqRefl one) e).eqTrans (monus_self one)

private theorem nzBit_pos' {m : PTm n} (h : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] nzBit m ≐ one :=
  (congrMonus (.eqRefl one) h).eqTrans (monus_zero one)

/-! ## Section 0: Matrix Ring Distributivity & Inverse Uniqueness -/

/-- Right-distributivity of matrix multiplication over matrix addition: `A (B + C) = A B + A C`. -/
theorem matMul_add_right (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matAdd B C K N) M K N)
      (matAdd (matMul A B M K N) (matMul A C M K N) M N) M N := by
  let IK := identityMat K
  have hBC : Γ ⊢[PRAAx] matEq (matAdd B C K N)
      (matMul (hcatMat IK IK K K K) (vcatMat B C K K N) K (K + K) N) K N :=
    matEq_symm (matEq_trans (matMul_hcat_vcat IK IK B C K K K N)
      (matAdd_congr_matEq (matMul_id_left B K N) (matMul_id_left C K N)))
  have hA_hcat : Γ ⊢[PRAAx] matEq (matMul A (hcatMat IK IK K K K) M K (K + K))
      (hcatMat A A M K K) M (K + K) :=
    matEq_trans (matMul_hcat_right A IK IK M K K K)
      (matEq_hcatMat (matMul_id_right A M K) (matMul_id_right A M K))
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_right A M K N hBC
  have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc A (hcatMat IK IK K K K) (vcatMat B C K K N) M K (K + K) N)
  have p3 : Γ ⊢[PRAAx] _ := matMul_congr_left (vcatMat B C K K N) M (K + K) N hA_hcat
  have p4 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat A A B C M K K N
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))

/-- Left-distributivity of matrix multiplication over matrix addition: `(A + B) C = A C + B C`. -/
theorem matMul_add_left (A B C M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matAdd A B M K) C M K N)
      (matAdd (matMul A C M K N) (matMul B C M K N) M N) M N := by
  let IK := identityMat K
  have hAB : Γ ⊢[PRAAx] matEq (matAdd A B M K)
      (matMul (hcatMat A B M K K) (vcatMat IK IK K K K) M (K + K) K) M K :=
    matEq_symm (matEq_trans (matMul_hcat_vcat A B IK IK M K K K)
      (matAdd_congr_matEq (matMul_id_right A M K) (matMul_id_right B M K)))
  have hC_vcat : Γ ⊢[PRAAx] matEq (matMul (vcatMat IK IK K K K) C (K + K) K N)
      (vcatMat C C K K N) (K + K) N :=
    matEq_trans (matMul_vcat_left IK IK C K K K N)
      (matEq_vcatMat (matMul_id_left C K N) (matMul_id_left C K N))
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left C M K N hAB
  have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (hcatMat A B M K K) (vcatMat IK IK K K K) C M (K + K) K N
  have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right (hcatMat A B M K K) M (K + K) N hC_vcat
  have p4 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat A B C C M K K N
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))

/-- Matrix negation equals scaling by `-1`. -/
theorem matNeg_eq_scaleMat (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg A M N) (scaleMat (negative scalarOne) A M N) M N := by
  refine matEq_intro (matNeg A M N) (scaleMat (negative scalarOne) A M N) M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hL : Δ ⊢[PRAAx] cell (matNeg A₂ M₂ N₂) (var 1) (var 0) ≐
      negative (cell A₂ (var 1) (var 0)) :=
    matNeg_at A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (scaleMat (negative scalarOne) A₂ M₂ N₂) (var 1) (var 0) ≐
      multiply (negative scalarOne) (cell A₂ (var 1) (var 0)) :=
    scaleMat_at (negative scalarOne) A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hres := rationalEq_trans (rationalEq_of_eq hL)
    (rationalEq_trans (ratEq_mul_neg_one_left (cell A₂ (var 1) (var 0))) (rationalEq_of_eq hR.eqSymm))
  simpa only [Δ, A₂, M₂, N₂, Syn.shift, subst_matNeg, subst_scaleMat, subst_negative,
    subst_scalarOne] using hres

/-- Left-multiplication commutes with matrix negation: `(-A) B = -(A B)`. -/
theorem matMul_neg_left (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg A M K) B M K N) (matNeg (matMul A B M K N) M N) M N := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left B M K N (matNeg_eq_scaleMat A M K)
  have p2 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (negative scalarOne) A B M K N
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matNeg_eq_scaleMat (matMul A B M K N) M N)
  exact matEq_trans p1 (matEq_trans p2 p3)

/-- Right-multiplication commutes with matrix negation: `A (-B) = -(A B)`. -/
theorem matMul_neg_right (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (matNeg B K N) M K N) (matNeg (matMul A B M K N) M N) M N := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_congr_right A M K N (matNeg_eq_scaleMat B K N)
  have p2 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (negative scalarOne) A B M K N
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matNeg_eq_scaleMat (matMul A B M K N) M N)
  exact matEq_trans p1 (matEq_trans p2 p3)

/-- Scalar multiplication distributes over matrix addition: `s (A + B) = s A + s B`. -/
theorem scaleMat_add (s A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (matAdd A B M N) M N)
      (matAdd (scaleMat s A M N) (scaleMat s B M N) M N) M N := by
  refine matEq_intro _ _ M N ?_
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] _ := scaleMat_at s₂ (matAdd A₂ B₂ M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have h2 : Δ ⊢[PRAAx] _ := multiply_congr (.eqRefl s₂)
    (matAdd_at A₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
  have h3 := multiply_add (Γ := Δ) s₂ (cell A₂ (var 1) (var 0)) (cell B₂ (var 1) (var 0))
  have h4 : Δ ⊢[PRAAx] _ := add_congr
    (scaleMat_at s₂ A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
    (scaleMat_at s₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
  have h5 : Δ ⊢[PRAAx] _ := (matAdd_at (scaleMat s₂ A₂ M₂ N₂) (scaleMat s₂ B₂ M₂ N₂) M₂ N₂
    (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
  simpa only [Δ, s₂, A₂, B₂, M₂, N₂, Syn.shift, subst_scaleMat, subst_matAdd] using
    rationalEq_of_eq (h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5))))

/-- Scalar multiplication commutes with matrix negation: `s (-A) = -(s A)`. -/
theorem scaleMat_neg (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (matNeg A M N) M N) (matNeg (scaleMat s A M N) M N) M N := by
  have p1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl s) (matNeg_eq_scaleMat A M N)
  have p2 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat s (negative scalarOne) A M N
  have p3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
    (rationalEq_of_eq (multiply_commutative s (negative scalarOne))) (matEq_refl A M N)
  have p4 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat (negative scalarOne) s A M N)
  have p5 : Γ ⊢[PRAAx] _ := matEq_symm (matNeg_eq_scaleMat (scaleMat s A M N) M N)
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))

/-- Uniqueness of two-sided matrix inverses: if `B A = I` and `A C = I`, then `B = C`. -/
theorem matInv_unique (A B C m : PTm n)
    (hBA : Γ ⊢[PRAAx] matEq (matMul B A m m m) (identityMat m) m m)
    (hAC : Γ ⊢[PRAAx] matEq (matMul A C m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq B C m m := by
  have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right B m m)
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right B m m m (matEq_symm hAC)
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc B A C m m m m)
  have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left C m m m hBA
  have p5 : Γ ⊢[PRAAx] _ := matMul_id_left C m m
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))

/-! ## Section 1: `p`-Unit Perturbation, Gauss/Schur Diagonalization, and Near-Inverse Inversion -/

private theorem zle_ofNat {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b) :=
  le_congr (ipra_add_zero a).eqSymm (ipra_add_zero b).eqSymm h

private theorem le_of_zle_ofNat {a b : PTm n} (h : Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (ipra_add_zero a) (ipra_add_zero b) h

private theorem zt_le_zero_or_one_le (u : ZT n) :
    Γ ⊢[PRAAx] zle u (ZT.ofNat zero) ⋎ zle (ZT.ofNat one) u := by
  refine .orE (lt_or_le (zero + u.neg) (u.pos + zero)) (.orI₂ ?_) (.orI₁ Prf.hyp0)
  have hsucc : (lt (zero + u.neg) (u.pos + zero) :: Γ) ⊢[PRAAx]
      succ (zero + u.neg) ≐ (ZT.ofNat one).pos + u.neg := by
    apply deriveNat
    simp only [ZT.ofNat, one, Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    ring
  exact le_congr hsucc (.eqRefl _) Prf.hyp0

/-- Adding an element of positive `p`-adic valuation to a `p`-unit yields a `p`-unit. -/
theorem unit_add_atLeast_one (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hva : Γ ⊢[PRAAx] ZT.eq (value p a) (ZT.ofNat zero))
    (hb : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) b) :
    Γ ⊢[PRAAx] nonzero (add a b) ⋏ ZT.eq (value p (add a b)) (ZT.ofNat zero) := by
  have hrecEq : Γ ⊢[PRAAx] rationalEq (add (add a b) (negative b)) a := by
    have p1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq (add_associative a b (negative b))
    have p2 : Γ ⊢[PRAAx] _ := rationalEq_add_congr (rationalEq_refl a) (ratEq_add_neg_self b)
    exact rationalEq_trans p1 (rationalEq_trans p2 (ratEq_add_zero_right a))
  have hnz : Γ ⊢[PRAAx] nonzero (add a b) := by
    refine .orE (nonzero_or_rationalEq_zero (add a b)) Prf.hyp0 ?_
    let Δ := rationalEq (add a b) scalarZero :: Γ
    have hnegb_eq : Δ ⊢[PRAAx] rationalEq (negative b) a := by
      have p1 : Δ ⊢[PRAAx] _ := rationalEq_symm (ratEq_add_zero_left (negative b))
      have p2 : Δ ⊢[PRAAx] _ := add_rationalEq_congr (rationalEq_symm Prf.hyp0) (rationalEq_refl (negative b))
      exact rationalEq_trans p1 (rationalEq_trans (rationalEq_of_eq p2) hrecEq.wk)
    have hnb_v := congr_value p (negative b) a hp.wk ha.wk hnegb_eq
    have hnb_al : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) (negative b) := atLeast_negative hp.wk hb.wk
    have h1le0 : Δ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) :=
      zle_congr (zt_eq_refl _) (zt_eq_trans hnb_v.andE₂ hva.wk) (.impE hnb_al hnb_v.andE₁)
    exact .botE _ (lt_irrefl zero Fm.bot (le_of_zle_ofNat h1le0))
  have hva_al : Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero) a :=
    .impI (zle_congr hva.wk (zt_eq_refl _) (zle_refl (value p a)))
  have hb0_al : Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero) b :=
    atLeast_mono (zle_ofNat (zero_le one)) hb
  have hadd_al : Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero) (add a b) := atLeast_add hp hva_al hb0_al
  have hge0 : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (add a b)) := .impE hadd_al hnz
  have hle0 : Γ ⊢[PRAAx] zle (value p (add a b)) (ZT.ofNat zero) := by
    refine .orE (zt_le_zero_or_one_le (value p (add a b))) Prf.hyp0 ?_
    let Δ := zle (ZT.ofNat one) (value p (add a b)) :: Γ
    have hal1 : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) (add a b) := .impI Prf.hyp0.wk
    have hal_rec : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) (add (add a b) (negative b)) :=
      atLeast_add hp.wk hal1 (atLeast_negative hp.wk hb.wk)
    have ha_al1 : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) a :=
      floor_of_equal p a (add (add a b) (negative b)) (ZT.ofNat one) hp.wk
        (rationalEq_symm hrecEq.wk) hal_rec
    have h1le0 : Δ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) :=
      zle_congr (zt_eq_refl _) hva.wk (.impE ha_al1 ha.wk)
    exact .botE _ (lt_irrefl zero Fm.bot (le_of_zle_ofNat h1le0))
  exact .andI hnz (zle_antisymm hle0 hge0)

/-- Subtracting an element of positive `p`-adic valuation from a `p`-unit yields a `p`-unit. -/
theorem unit_sub_atLeast_one (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a) (hva : Γ ⊢[PRAAx] ZT.eq (value p a) (ZT.ofNat zero))
    (hb : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) b) :
    Γ ⊢[PRAAx] nonzero (subtract a b) ⋏ ZT.eq (value p (subtract a b)) (ZT.ofNat zero) :=
  unit_add_atLeast_one p a (negative b) hp ha hva (atLeast_negative hp hb)

/-- Predicate asserting that `A` (`m × m`) is `p`-integral, has `p`-unit diagonal entries,
and has off-diagonal entries divisible by `p` (`v_p ≥ 1`). -/
def unitDiagOffPDiv (p A m : PTm n) : Fm PTm n :=
  integralRect p A m m ⋏
    .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift A) (var 0) (var 0)) ⋏
        ZT.eq (value (Syn.shift p) (cell (Syn.shift A) (var 0) (var 0))) (ZT.ofNat zero)) ⋏
    .all (lt (var 0) (Syn.shift m) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        neg (var 1 ≐ var 0) ⟶
        atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat one)
          (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))))

@[simp] theorem subst_unitDiagOffPDiv {l : ℕ} (σ : Fin n → PTm l) (p A m : PTm n) :
    (unitDiagOffPDiv p A m).subst σ =
      unitDiagOffPDiv (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m) := by
  simp only [unitDiagOffPDiv, Fm.subst_and, Fm.subst_all, Fm.subst_imp, subst_integralRect,
    subst_lt, subst_nonzero, ZT.subst_eq, subst_value, ZT.subst_ofNat, subst_atLeast,
    subst_neg, Fm.subst_eq, subst_cell, Syn.subst_var, Syn.up_zero,
    RationalMatrixAlgebra.subst_up_shift, up2_inst_one, up2_inst_two]
  have s0 : Syn.subst σ (zero : PTm n) = zero := ConciseIPRA.PTm.subst_zero σ
  have s1 : Syn.subst σ (one : PTm n) = one := subst_one σ
  have hs0 : Syn.subst (Syn.up σ) (zero : PTm (n + 1)) = zero := ConciseIPRA.PTm.subst_zero _
  have hs1 : Syn.subst (Syn.up (Syn.up σ)) (one : PTm (n + 2)) = one := subst_one _
  simp only [ConciseIPRA.PTm.subst_zero, subst_one, Fin.isValue]
  rfl

theorem unitDiagOffPDiv_integral {p A m : PTm n} (h : Γ ⊢[PRAAx] unitDiagOffPDiv p A m) :
    Γ ⊢[PRAAx] integralRect p A m m :=
  h.andE₁

theorem unitDiagOffPDiv_diag {p A m i : PTm n} (h : Γ ⊢[PRAAx] unitDiagOffPDiv p A m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] nonzero (cell A i i) ⋏ ZT.eq (value p (cell A i i)) (ZT.ofNat zero) := by
  have hall := h.andE₂.andE₁.allE i
  have himp : Γ ⊢[PRAAx] lt i m ⟶ nonzero (cell A i i) ⋏ ZT.eq (value p (cell A i i)) (ZT.ofNat zero) := by
    simpa only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_nonzero, ZT.subst_eq, subst_value,
      ZT.subst_ofNat, subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_zero] using hall
  exact .impE himp hi

theorem unitDiagOffPDiv_off {p A m i j : PTm n} (h : Γ ⊢[PRAAx] unitDiagOffPDiv p A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell A i j) := by
  have hall₁ := h.andE₂.andE₂.allE i
  have hall₂ : Γ ⊢[PRAAx] lt i m ⟶ .all (lt (var 0) (Syn.shift m) ⟶ neg (Syn.shift i ≐ var 0) ⟶
      atLeast (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift A) (Syn.shift i) (var 0))) := by
    simpa only [Fm.subst_imp, Fm.subst_all, subst_lt, subst_neg, Fm.subst_eq, subst_atLeast,
      ZT.subst_ofNat, subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, up_inst_zero, up_inst_one, subst_one] using hall₁
  have hall₃ := (Prf.impE hall₂ hi).allE j
  have himp : Γ ⊢[PRAAx] lt j m ⟶ neg (i ≐ j) ⟶ atLeast p (ZT.ofNat one) (cell A i j) := by
    simpa only [Fm.subst_imp, subst_lt, subst_neg, Fm.subst_eq, subst_atLeast, ZT.subst_ofNat,
      subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_one] using hall₃
  exact .impE (.impE himp hj) hne

theorem unitDiagOffPDiv_intro (p A m : PTm n)
    (hInt : Γ ⊢[PRAAx] integralRect p A m m)
    (hDiag : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      nonzero (cell (Syn.shift A) (var 0) (var 0)) ⋏
        ZT.eq (value (Syn.shift p) (cell (Syn.shift A) (var 0) (var 0))) (ZT.ofNat zero))
    (hOff : (neg (var 1 ≐ var 0) :: lt (var 0) (Syn.shift (Syn.shift m)) ::
        lt (var 1) (Syn.shift (Syn.shift m)) :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat one)
        (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] unitDiagOffPDiv p A m := by
  refine .andI hInt (.andI (.allI (.impI hDiag)) (.allI (.impI (.allI (.impI (.impI ?_))))))
  simpa only [List.map_cons, List.map_map, Fm.shift, Function.comp_apply, subst_lt,
    Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using hOff

/-- One Gauss/Schur elimination step at pivot `k` for a `p`-unit-diagonal off-`p`-divisible
matrix `S = stS st`, eliminating rows below `k` in column `k` and columns right of `k` in row `k`. -/
def gaussDiagOneStep (m k st : PTm n) : PTm n :=
  let S := stS st
  let L := stL st
  let Linv := stLinv st
  let R := stR st
  let Rinv := stRinv st
  let vL := colElimVec S k m
  let EL := colPivotElimMat m k vL
  let ELinv := colPivotElimMat m k (negVec m vL)
  let S1 := matMul EL S m m m
  let vR := rowElimVec S k m
  let ER := rowPivotElimMat m k vR
  let ERinv := rowPivotElimMat m k (negVec m vR)
  let S2 := matMul S1 ER m m m
  packState S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
    (matMul R ER m m m) (matMul ERinv Rinv m m m)

ipra_subst gaussDiagOneStep [subst_stS, subst_stL, subst_stLinv, subst_stR, subst_stRinv,
  subst_colElimVec, subst_colPivotElimMat, RationalElementaryMatrices.subst_negVec,
  subst_matMul, subst_rowElimVec, subst_rowPivotElimMat, subst_packState]

private theorem gaussDiagOneStep_congr {m m' k k' st st' : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ m') (hk : Γ ⊢[PRAAx] k ≐ k') (hst : Γ ⊢[PRAAx] st ≐ st') :
    Γ ⊢[PRAAx] gaussDiagOneStep m k st ≐ gaussDiagOneStep m' k' st' := by
  ipra_congr (gaussDiagOneStep (var 0) (var 1) (var 2) : PTm 3) with [hm, hk, hst]
    using [subst_gaussDiagOneStep]

private def gaussInitBase : PTm 1 :=
  let A := fstT (var 0)
  let m := sndT (var 0)
  packState A (identityMat m) (identityMat m) (identityMat m) (identityMat m)

private def gaussRecStep : PTm 3 :=
  let m := sndT (var 2)
  gaussDiagOneStep m (var 0) (var 1)

/-- Primitive recursive iterator running `k` Gauss/Schur elimination steps on `(A, m)`. -/
def gaussDiagStateF : PR 2 := rec2 gaussInitBase gaussRecStep

/-- State `(S, L, Linv, R, Rinv)` after `k` steps of `p`-unit Gauss diagonalization. -/
def gaussDiagState (A m k : PTm n) : PTm n := ap2 gaussDiagStateF k (pairT A m)

ipra_subst gaussDiagState [subst_ap2, subst_pairT]

private theorem gaussDiagState_zero (A m : PTm n) :
    Γ ⊢[PRAAx] gaussDiagState A m zero ≐
      packState A (identityMat m) (identityMat m) (identityMat m) (identityMat m) := by
  have hrec : Γ ⊢[PRAAx] gaussDiagState A m zero ≐
      Syn.subst ![pairT A m] gaussInitBase :=
    rec2_zero (Γ := Γ) gaussInitBase gaussRecStep (pairT A m)
  have hsub : Syn.subst ![pairT A m] gaussInitBase =
      packState (fstT (pairT A m))
        (identityMat (sndT (pairT A m))) (identityMat (sndT (pairT A m)))
        (identityMat (sndT (pairT A m))) (identityMat (sndT (pairT A m))) := by
    simp only [gaussInitBase, subst_packState, subst_identityMat, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero]
  have hcon : Γ ⊢[PRAAx]
      packState (fstT (pairT A m))
        (identityMat (sndT (pairT A m))) (identityMat (sndT (pairT A m)))
        (identityMat (sndT (pairT A m))) (identityMat (sndT (pairT A m))) ≐
      packState A (identityMat m) (identityMat m) (identityMat m) (identityMat m) := by
    ipra_congr (packState (var 0) (identityMat (var 1)) (identityMat (var 1))
        (identityMat (var 1)) (identityMat (var 1)) : PTm 2)
      with [fst_pair A m, snd_pair A m] using [subst_packState, subst_identityMat]
  exact hrec.eqTrans ((Eq.mp (congrArg (fun t => Γ ⊢[PRAAx] Syn.subst ![pairT A m] gaussInitBase ≐ t) hsub)
    (.eqRefl _)).eqTrans hcon)

private theorem gaussDiagState_succ (A m k : PTm n) :
    Γ ⊢[PRAAx] gaussDiagState A m (succ k) ≐
      gaussDiagOneStep m k (gaussDiagState A m k) := by
  have hrec : Γ ⊢[PRAAx] gaussDiagState A m (succ k) ≐
      Syn.subst ![k, gaussDiagState A m k, pairT A m] gaussRecStep :=
    rec2_succ (Γ := Γ) gaussInitBase gaussRecStep k (pairT A m)
  have hsub : Syn.subst ![k, gaussDiagState A m k, pairT A m] gaussRecStep =
      gaussDiagOneStep (sndT (pairT A m)) k (gaussDiagState A m k) := by
    simp only [gaussRecStep, subst_gaussDiagOneStep, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have hcon : Γ ⊢[PRAAx] Syn.subst ![k, gaussDiagState A m k, pairT A m] gaussRecStep ≐
      gaussDiagOneStep m k (gaussDiagState A m k) := by
    rw [hsub]
    exact gaussDiagOneStep_congr (snd_pair A m) (.eqRefl k) (.eqRefl _)
  exact hrec.eqTrans hcon

private def gaussDiagInvCore (p A m S L Linv R Rinv k : PTm n) : Fm PTm n :=
  unimodular p L Linv m ⋏ unimodular p R Rinv m ⋏
    matEq S (matMul (matMul L A m m m) R m m m) m m ⋏
    unitDiagOffPDiv p S m ⋏ smithPrefixZero m m S k

private def gaussDiagInv (p A m st k : PTm n) : Fm PTm n :=
  gaussDiagInvCore p A m (stS st) (stL st) (stLinv st) (stR st) (stRinv st) k

@[simp] private theorem subst_gaussDiagInvCore {l : ℕ} (σ : Fin n → PTm l)
    (p A m S L Linv R Rinv k : PTm n) :
    (gaussDiagInvCore p A m S L Linv R Rinv k).subst σ =
      gaussDiagInvCore (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m) (Syn.subst σ S)
        (Syn.subst σ L) (Syn.subst σ Linv) (Syn.subst σ R) (Syn.subst σ Rinv) (Syn.subst σ k) := by
  simp only [gaussDiagInvCore, Fm.subst_and, subst_unimodular, subst_matEq, subst_matMul,
    subst_unitDiagOffPDiv, subst_smithPrefixZero]

@[simp] private theorem subst_gaussDiagInv {l : ℕ} (σ : Fin n → PTm l) (p A m st k : PTm n) :
    (gaussDiagInv p A m st k).subst σ =
      gaussDiagInv (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m) (Syn.subst σ st) (Syn.subst σ k) := by
  simp only [gaussDiagInv, subst_gaussDiagInvCore, subst_stS, subst_stL, subst_stLinv,
    subst_stR, subst_stRinv]

private theorem gaussDiagInv_congr_st {p A m st st' k : PTm n}
    (hst : Γ ⊢[PRAAx] st ≐ st') (h : Γ ⊢[PRAAx] gaussDiagInv p A m st k) :
    Γ ⊢[PRAAx] gaussDiagInv p A m st' k := by
  ipra_eqSubsts (gaussDiagInv (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
    with [.eqRefl p, .eqRefl A, .eqRefl m, hst, .eqRefl k] from h

private theorem gauss_vL_prop (p S m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift (colElimVec S k m)) (var 0)) ⋏
        atLeast (Syn.shift p) (ZT.ofNat one) (entry (Syn.shift (colElimVec S k m)) (var 0))) := by
  refine .allI (.impI (.impI ?_))
  let p₁ := Syn.shift p; let S₁ := Syn.shift S; let m₁ := Syn.shift m; let k₁ := Syn.shift k
  let i : PTm (n + 1) := var 0
  let Δ := lt k₁ i :: lt i m₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
  have hS₁ : Δ ⊢[PRAAx] unitDiagOffPDiv p₁ S₁ m₁ := by
    simpa only [Δ, p₁, S₁, m₁, Fm.shift, subst_unitDiagOffPDiv, Syn.shift] using hS.shift.wk.wk
  have hk₁ : Δ ⊢[PRAAx] lt k₁ m₁ := by
    simpa only [Δ, k₁, m₁, Fm.shift, subst_lt, Syn.shift] using hk.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt i m₁ := Prf.hyp1
  have hne : Δ ⊢[PRAAx] neg (i ≐ k₁) :=
    .impI (lt_irrefl k₁ Fm.bot (lt_congr (.eqRefl k₁) Prf.hyp0 Prf.hyp0.wk))
  have hdiag := unitDiagOffPDiv_diag hS₁ hk₁
  have hoff := unitDiagOffPDiv_off hS₁ hi hk₁ hne
  have hal : Δ ⊢[PRAAx] atLeast p₁ (ZT.ofNat one) (divide (cell S₁ i k₁) (cell S₁ k₁ k₁)) :=
    atLeast_congr_bound (ZT.derive (by simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.sub_zero]))
      (atLeast_divide hp₁ hdiag.andE₁ hoff (zle_congr (zt_eq_refl _) hdiag.andE₂ (zle_refl _)))
  have hvc := colElimVec_at S₁ k₁ m₁ i hi
  have hint := integral_congr (.eqRefl p₁) hvc.eqSymm
    (integral_negative p₁ _ hp₁ (integral_divide_of_atLeast hp₁ hdiag.andE₁ hoff
      (zle_congr hdiag.andE₂.eqSymm (zt_eq_refl _) (zle_ofNat (zero_le one)))))
  have halv := floor_of_equal p₁ (entry (colElimVec S₁ k₁ m₁) i)
    (negative (divide (cell S₁ i k₁) (cell S₁ k₁ k₁))) (ZT.ofNat one) hp₁
    (rationalEq_of_eq hvc) (atLeast_negative hp₁ hal)
  simpa only [Δ, p₁, S₁, m₁, k₁, i, Syn.shift, subst_entry, subst_colElimVec] using
    .andI hint halv

private theorem gauss_vR_prop (p S m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift (rowElimVec S k m)) (var 0)) ⋏
        atLeast (Syn.shift p) (ZT.ofNat one) (entry (Syn.shift (rowElimVec S k m)) (var 0))) := by
  refine .allI (.impI (.impI ?_))
  let p₁ := Syn.shift p; let S₁ := Syn.shift S; let m₁ := Syn.shift m; let k₁ := Syn.shift k
  let j : PTm (n + 1) := var 0
  let Δ := lt k₁ j :: lt j m₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
  have hS₁ : Δ ⊢[PRAAx] unitDiagOffPDiv p₁ S₁ m₁ := by
    simpa only [Δ, p₁, S₁, m₁, Fm.shift, subst_unitDiagOffPDiv, Syn.shift] using hS.shift.wk.wk
  have hk₁ : Δ ⊢[PRAAx] lt k₁ m₁ := by
    simpa only [Δ, k₁, m₁, Fm.shift, subst_lt, Syn.shift] using hk.shift.wk.wk
  have hj : Δ ⊢[PRAAx] lt j m₁ := Prf.hyp1
  have hne : Δ ⊢[PRAAx] neg (k₁ ≐ j) :=
    .impI (lt_irrefl k₁ Fm.bot (lt_congr (.eqRefl k₁) Prf.hyp0.eqSymm Prf.hyp0.wk))
  have hdiag := unitDiagOffPDiv_diag hS₁ hk₁
  have hoff := unitDiagOffPDiv_off hS₁ hk₁ hj hne
  have hal : Δ ⊢[PRAAx] atLeast p₁ (ZT.ofNat one) (divide (cell S₁ k₁ j) (cell S₁ k₁ k₁)) :=
    atLeast_congr_bound (ZT.derive (by simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.sub_zero]))
      (atLeast_divide hp₁ hdiag.andE₁ hoff (zle_congr (zt_eq_refl _) hdiag.andE₂ (zle_refl _)))
  have hvr := rowElimVec_at S₁ k₁ m₁ j hj
  have hint := integral_congr (.eqRefl p₁) hvr.eqSymm
    (integral_negative p₁ _ hp₁ (integral_divide_of_atLeast hp₁ hdiag.andE₁ hoff
      (zle_congr hdiag.andE₂.eqSymm (zt_eq_refl _) (zle_ofNat (zero_le one)))))
  have halv := floor_of_equal p₁ (entry (rowElimVec S₁ k₁ m₁) j)
    (negative (divide (cell S₁ k₁ j) (cell S₁ k₁ k₁))) (ZT.ofNat one) hp₁
    (rationalEq_of_eq hvr) (atLeast_negative hp₁ hal)
  simpa only [Δ, p₁, S₁, m₁, k₁, j, Syn.shift, subst_entry, subst_rowElimVec] using
    .andI hint halv

private theorem gauss_vProp_at {p v m k i : PTm n}
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt (Syn.shift k) (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)) ⋏
        atLeast (Syn.shift p) (ZT.ofNat one) (entry (Syn.shift v) (var 0))))
    (hi : Γ ⊢[PRAAx] lt i m) (hki : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] integral p (entry v i) ⋏ atLeast p (ZT.ofNat one) (entry v i) := by
  have h1 : Γ ⊢[PRAAx] lt i m ⟶ lt k i ⟶ integral p (entry v i) ⋏ atLeast p (ZT.ofNat one) (entry v i) := by
    simpa only [Fm.subst_imp, Fm.subst_and, subst_lt, subst_integral, subst_atLeast,
      ZT.subst_ofNat, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      subst_one] using hv.allE i
  exact .impE (.impE h1 hi) hki

private theorem gauss_S1_diag (p S m k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m) (hk : Γ ⊢[PRAAx] lt k m) (hi : Γ ⊢[PRAAx] lt i m) :
    let EL := colPivotElimMat m k (colElimVec S k m)
    let S1 := matMul EL S m m m
    Γ ⊢[PRAAx] nonzero (cell S1 i i) ⋏ ZT.eq (value p (cell S1 i i)) (ZT.ofNat zero) := by
  intro EL S1
  have hv := gauss_vL_prop p S m k hp hS hk
  refine .orE (lt_or_le k i) ?_ ?_
  · let Δ := lt k i :: Γ
    have hki : Δ ⊢[PRAAx] lt k i := Prf.hyp0
    have hmul := matMul_colPivotElim_left_hit S m m k (colElimVec S k m) i i hk.wk hi.wk hi.wk hki
    have hne : Δ ⊢[PRAAx] neg (k ≐ i) :=
      .impI (lt_irrefl k Fm.bot (lt_congr (.eqRefl k) Prf.hyp0.eqSymm hki.wk))
    have hv_i := (gauss_vProp_at hv.wk hi.wk hki).andE₂
    have hSki := unitDiagOffPDiv_off hS.wk hk.wk hi.wk hne
    have hprod_al : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) (multiply (entry (colElimVec S k m) i) (cell S k i)) :=
      atLeast_mono (zle_congr (zt_eq_refl _)
          (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_add, map_add]))
          (zle_ofNat (ipra_le_add_right one one)))
        (atLeast_multiply hp.wk hv_i hSki)
    have hSii : Δ ⊢[PRAAx] _ := unitDiagOffPDiv_diag hS.wk hi.wk
    have hu := unit_add_atLeast_one p (cell S i i)
      (multiply (entry (colElimVec S k m) i) (cell S k i)) hp.wk hSii.andE₁ hSii.andE₂ hprod_al
    exact ratEq_unit_of_rationalEq hp.wk hmul hu
  · have hmul := matMul_colPivotElim_left_miss S m m k (colElimVec S k m) i i hi.wk hi.wk Prf.hyp0
    exact ratEq_unit_of_rationalEq hp.wk hmul (unitDiagOffPDiv_diag hS.wk hi.wk)

private theorem gauss_S1_off (p S m k i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m) (hk : Γ ⊢[PRAAx] lt k m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let EL := colPivotElimMat m k (colElimVec S k m)
    let S1 := matMul EL S m m m
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell S1 i j) := by
  intro EL S1
  have hv := gauss_vL_prop p S m k hp hS hk
  refine .orE (lt_or_le k i) ?_ ?_
  · let Δ := lt k i :: Γ
    have hki : Δ ⊢[PRAAx] lt k i := Prf.hyp0
    have hmul := matMul_colPivotElim_left_hit S m m k (colElimVec S k m) i j hk.wk hi.wk hj.wk hki
    have hSij : Δ ⊢[PRAAx] _ := unitDiagOffPDiv_off hS.wk hi.wk hj.wk hne.wk
    have hv_i := (gauss_vProp_at hv.wk hi.wk hki).andE₂
    have hSkj : Δ ⊢[PRAAx] _ := atLeast_zero_of_integral hp.wk
      (integralRect_at (unitDiagOffPDiv_integral hS.wk) hk.wk hj.wk)
    have hprod_al : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) (multiply (entry (colElimVec S k m) i) (cell S k j)) :=
      atLeast_congr_bound (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]))
        (atLeast_multiply hp.wk hv_i hSkj)
    exact floor_of_equal p _ _ (ZT.ofNat one) hp.wk hmul (atLeast_add hp.wk hSij hprod_al)
  · have hmul := matMul_colPivotElim_left_miss S m m k (colElimVec S k m) i j hi.wk hj.wk Prf.hyp0
    exact floor_of_equal p _ _ (ZT.ofNat one) hp.wk hmul (unitDiagOffPDiv_off hS.wk hi.wk hj.wk hne.wk)

private theorem gauss_S1_pref_zero (S m k i j : PTm n)
    (hPref : Γ ⊢[PRAAx] smithPrefixZero m m S k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hpf : Γ ⊢[PRAAx] lt i k ⋎ lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    let EL := colPivotElimMat m k (colElimVec S k m)
    let S1 := matMul EL S m m m
    Γ ⊢[PRAAx] rationalEq (cell S1 i j) scalarZero := by
  intro EL S1
  refine .orE (lt_or_le k i) ?_ ?_
  · let Δ := lt k i :: Γ
    have hki : Δ ⊢[PRAAx] lt k i := Prf.hyp0
    have hjk : Δ ⊢[PRAAx] lt j k :=
      .orE hpf.wk (.botE _ (lt_irrefl k Fm.bot (ipra_lt_trans Prf.hyp0.wk Prf.hyp0))) Prf.hyp0
    have hmul := matMul_colPivotElim_left_hit S m m k (colElimVec S k m) i j
      (ipra_lt_trans hki hi.wk) hi.wk hj.wk hki
    have hne_kj : Δ ⊢[PRAAx] neg (k ≐ j) :=
      .impI (lt_irrefl j Fm.bot (lt_congr (.eqRefl j) Prf.hyp0 hjk.wk))
    have hSij0 := smithPrefixZero_at hPref.wk hi.wk hj.wk (.orI₂ hjk) hne.wk
    have hSkj0 := smithPrefixZero_at hPref.wk (ipra_lt_trans hki hi.wk) hj.wk (.orI₂ hjk) hne_kj
    exact rationalEq_trans hmul (ratEq_add_zero_zero hSij0 (ratEq_mul_zero_right _ hSkj0))
  · have hmul := matMul_colPivotElim_left_miss S m m k (colElimVec S k m) i j hi.wk hj.wk Prf.hyp0
    exact rationalEq_trans hmul (smithPrefixZero_at hPref.wk hi.wk hj.wk hpf.wk hne.wk)

private theorem gauss_S1_colk_zero (p S m k i j : PTm n)
    (hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m) (hk : Γ ⊢[PRAAx] lt k m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hki : Γ ⊢[PRAAx] lt k i) (hjk : Γ ⊢[PRAAx] j ≐ k) :
    let EL := colPivotElimMat m k (colElimVec S k m)
    let S1 := matMul EL S m m m
    Γ ⊢[PRAAx] rationalEq (cell S1 i j) scalarZero := by
  intro EL S1
  have hmul := matMul_colPivotElim_left_hit S m m k (colElimVec S k m) i j hk hi hj hki
  have hv := colElimVec_at S k m i hi
  have hSkk := (unitDiagOffPDiv_diag hS hk).andE₁
  have hSij := cell_congr (.eqRefl S) (.eqRefl i) hjk
  have hSkj := cell_congr (.eqRefl S) (.eqRefl k) hjk
  have heq := add_congr hSij (multiply_congr hv hSkj)
  exact rationalEq_trans hmul (rationalEq_trans (rationalEq_of_eq heq)
    (ratEq_add_neg_div_mul_left (cell S i k) (cell S k k) hSkk))

private theorem smithPrefixZero_intro (M N S k : PTm n)
    (h : let M₂ := Syn.shift (Syn.shift M)
      let N₂ := Syn.shift (Syn.shift N)
      let S₂ := Syn.shift (Syn.shift S)
      let k₂ := Syn.shift (Syn.shift k)
      let Δ := neg (var 1 ≐ var 0) :: (lt (var 1) k₂ ⋎ lt (var 0) k₂) ::
        lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      Δ ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero) :
    Γ ⊢[PRAAx] smithPrefixZero M N S k := by
  refine .allI (.impI (.allI (.impI (.impI (.impI ?_)))))
  simpa only [List.map_cons, List.map_map, Fm.shift, Function.comp_apply, subst_lt,
    Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using h

private theorem gaussDiagOneStep_preserves (p A m k st : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] lt k m)
    (hinv : Γ ⊢[PRAAx] gaussDiagInv p A m st k) :
    Γ ⊢[PRAAx] gaussDiagInv p A m (gaussDiagOneStep m k st) (succ k) := by
  let S := stS st
  let L := stL st
  let Linv := stLinv st
  let R := stR st
  let Rinv := stRinv st
  let vL := colElimVec S k m
  let EL := colPivotElimMat m k vL
  let ELinv := colPivotElimMat m k (negVec m vL)
  let S1 := matMul EL S m m m
  let vR := rowElimVec S k m
  let ER := rowPivotElimMat m k vR
  let ERinv := rowPivotElimMat m k (negVec m vR)
  let S2 := matMul S1 ER m m m
  have hUL : Γ ⊢[PRAAx] unimodular p L Linv m := hinv.andE₁
  have hUR : Γ ⊢[PRAAx] unimodular p R Rinv m := hinv.andE₂.andE₁
  have hfac : Γ ⊢[PRAAx] matEq S (matMul (matMul L A m m m) R m m m) m m := hinv.andE₂.andE₂.andE₁
  have hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m := hinv.andE₂.andE₂.andE₂.andE₁
  have hPref : Γ ⊢[PRAAx] smithPrefixZero m m S k := hinv.andE₂.andE₂.andE₂.andE₂
  have hvL := gauss_vL_prop p S m k hp hS hk
  have hvR := gauss_vR_prop p S m k hp hS hk
  have hEL : Γ ⊢[PRAAx] unimodular p EL ELinv m := by
    refine unimodular_colPivotElim p m k vL hp (.allI (.impI (.impI ?_)))
    have hvL₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        lt (Syn.shift (Syn.shift k)) (var 0) ⟶
        integral (Syn.shift (Syn.shift p)) (entry (Syn.shift (Syn.shift vL)) (var 0)) ⋏
          atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat one) (entry (Syn.shift (Syn.shift vL)) (var 0))) := by
      have s := hvL.shift
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_and, subst_lt, subst_integral,
        subst_atLeast, ZT.subst_ofNat, subst_entry, Syn.subst_var, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_one] at s
      exact s
    exact (gauss_vProp_at hvL₁.wk.wk Prf.hyp1 Prf.hyp0).andE₁
  have hER : Γ ⊢[PRAAx] unimodular p ER ERinv m := by
    refine unimodular_rowPivotElim p m k vR hp (.allI (.impI (.impI ?_)))
    have hvR₁ : Γ.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        lt (Syn.shift (Syn.shift k)) (var 0) ⟶
        integral (Syn.shift (Syn.shift p)) (entry (Syn.shift (Syn.shift vR)) (var 0)) ⋏
          atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat one) (entry (Syn.shift (Syn.shift vR)) (var 0))) := by
      have s := hvR.shift
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_and, subst_lt, subst_integral,
        subst_atLeast, ZT.subst_ofNat, subst_entry, Syn.subst_var, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_one] at s
      exact s
    exact (gauss_vProp_at hvR₁.wk.wk Prf.hyp1 Prf.hyp0).andE₁
  have hL2 := unimodular_comp p EL ELinv L Linv m hp hEL hUL
  have hR2 := unimodular_comp p R Rinv ER ERinv m hp hUR hER
  have hfac2 : Γ ⊢[PRAAx] matEq S2 (matMul (matMul (matMul EL L m m m) A m m m) (matMul R ER m m m) m m m) m m := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left ER m m m (matMul_congr_right EL m m m hfac)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left ER m m m
      (matEq_symm (matMul_assoc EL (matMul L A m m m) R m m m m))
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left ER m m m
      (matMul_congr_left R m m m (matEq_symm (matMul_assoc EL L A m m m m)))
    have q4 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul (matMul EL L m m m) A m m m) R ER m m m m
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  have hS1Int : Γ ⊢[PRAAx] integralRect p S1 m m :=
    integralRect_matMul p EL S m m m hp hEL.andE₁ (unitDiagOffPDiv_integral hS)
  have hS2Int : Γ ⊢[PRAAx] integralRect p S2 m m :=
    integralRect_matMul p S1 ER m m m hp hS1Int hER.andE₁
  have hS2Unit : Γ ⊢[PRAAx] unitDiagOffPDiv p S2 m := by
    refine unitDiagOffPDiv_intro p S2 m hS2Int ?_ ?_
    · let p₁ := Syn.shift p; let m₁ := Syn.shift m; let k₁ := Syn.shift k
      let S₁ := Syn.shift S
      let S1₁ := matMul (colPivotElimMat m₁ k₁ (colElimVec S₁ k₁ m₁)) S₁ m₁ m₁ m₁
      let vR₁ := rowElimVec S₁ k₁ m₁
      let S2₁ := matMul S1₁ (rowPivotElimMat m₁ k₁ vR₁) m₁ m₁ m₁
      let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
      have hk₁ : Δ ⊢[PRAAx] lt k₁ m₁ := by
        simpa only [Δ, k₁, m₁, Fm.shift, subst_lt, Syn.shift] using hk.shift.wk
      have hS₁ : Δ ⊢[PRAAx] unitDiagOffPDiv p₁ S₁ m₁ := by
        simpa only [Δ, p₁, S₁, m₁, Fm.shift, subst_unitDiagOffPDiv, Syn.shift] using hS.shift.wk
      have hS1D : Δ ⊢[PRAAx] nonzero (cell S1₁ (var 0) (var 0)) ⋏
          ZT.eq (value p₁ (cell S1₁ (var 0) (var 0))) (ZT.ofNat zero) :=
        gauss_S1_diag p₁ S₁ m₁ k₁ (var 0) hp₁ hS₁ hk₁ Prf.hyp0
      have hMain : Δ ⊢[PRAAx] nonzero (cell S2₁ (var 0) (var 0)) ⋏
          ZT.eq (value p₁ (cell S2₁ (var 0) (var 0))) (ZT.ofNat zero) := by
        refine .orE (lt_or_le k₁ (var 0)) ?_ ?_
        · have hmul := matMul_rowPivotElim_right_hit S1₁ m₁ m₁ k₁ vR₁ (var 0) (var 0)
            hk₁.wk Prf.hyp0.wk Prf.hyp0.wk Prf.hyp0
          have hS1ik := gauss_S1_colk_zero p₁ S₁ m₁ k₁ (var 0) k₁
            hS₁.wk hk₁.wk Prf.hyp0.wk hk₁.wk Prf.hyp0 (.eqRefl k₁)
          have hzero := ratEq_mul_zero_left (entry vR₁ (var 0)) hS1ik
          have heq := rationalEq_trans hmul
            (rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) hzero)
              (ratEq_add_zero_right (cell S1₁ (var 0) (var 0))))
          exact ratEq_unit_of_rationalEq hp₁.wk heq hS1D.wk
        · have hmul : (le (var 0) k₁ :: Δ) ⊢[PRAAx] _ :=
            matMul_rowPivotElim_right_miss S1₁ m₁ m₁ k₁ vR₁ (var 0) (var 0)
              Prf.hyp0.wk Prf.hyp0.wk Prf.hyp0
          exact ratEq_unit_of_rationalEq hp₁.wk hmul hS1D.wk
      simpa only [Δ, p₁, m₁, k₁, S₁, S1₁, vR₁, S2₁, S2, S1, EL, ER, vL, vR, S, Syn.shift,
        subst_matMul, subst_colPivotElimMat, subst_rowPivotElimMat, subst_colElimVec,
        subst_rowElimVec] using hMain
    · let p₂ := Syn.shift (Syn.shift p); let m₂ := Syn.shift (Syn.shift m)
      let k₂ := Syn.shift (Syn.shift k); let S₂ := Syn.shift (Syn.shift S)
      let S1₂ := matMul (colPivotElimMat m₂ k₂ (colElimVec S₂ k₂ m₂)) S₂ m₂ m₂ m₂
      let vR₂ := rowElimVec S₂ k₂ m₂
      let S2₂ := matMul S1₂ (rowPivotElimMat m₂ k₂ vR₂) m₂ m₂ m₂
      let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ ::
        Γ.map (Fm.shift ∘ Fm.shift)
      have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
        simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.shift.wk.wk.wk
      have hk₂ : Δ ⊢[PRAAx] lt k₂ m₂ := by
        simpa only [Δ, k₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
          hk.shift.shift.wk.wk.wk
      have hS₂ : Δ ⊢[PRAAx] unitDiagOffPDiv p₂ S₂ m₂ := by
        simpa only [Δ, p₂, S₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
          subst_unitDiagOffPDiv, Syn.shift] using hS.shift.shift.wk.wk.wk
      have hP₂ : Δ ⊢[PRAAx] smithPrefixZero m₂ m₂ S₂ k₂ := by
        simpa only [Δ, S₂, m₂, k₂, Fm.shift, List.map_map, Function.comp_apply,
          subst_smithPrefixZero, Syn.shift] using hPref.shift.shift.wk.wk.wk
      have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1.wk
      have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp1
      have hne : Δ ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ var 0) := Prf.hyp0
      have hMain : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (cell S2₂ (var 1) (var 0)) := by
        refine .orE (lt_or_le k₂ (var 0)) ?_ ?_
        · let Δj := lt k₂ (var 0) :: Δ
          have hmul : Δj ⊢[PRAAx] _ := matMul_rowPivotElim_right_hit S1₂ m₂ m₂ k₂ vR₂ (var 1) (var 0)
            hk₂.wk hi.wk hj.wk Prf.hyp0
          refine .orE (lt_or_le k₂ (var 1)) ?_ ?_
          · have hS1ik : (lt k₂ (var 1) :: Δj) ⊢[PRAAx] _ :=
              gauss_S1_colk_zero p₂ S₂ m₂ k₂ (var 1) k₂
                hS₂.wk.wk hk₂.wk.wk hi.wk.wk hk₂.wk.wk Prf.hyp0 (.eqRefl k₂)
            have heq : (lt k₂ (var 1) :: Δj) ⊢[PRAAx] _ := rationalEq_trans hmul.wk
              (rationalEq_trans (rationalEq_add_congr (rationalEq_refl _)
                (ratEq_mul_zero_left _ hS1ik)) (ratEq_add_zero_right _))
            have hal : (lt k₂ (var 1) :: Δj) ⊢[PRAAx] _ :=
              gauss_S1_off p₂ S₂ m₂ k₂ (var 1) (var 0) hp₂.wk.wk hS₂.wk.wk hk₂.wk.wk
                hi.wk.wk hj.wk.wk hne.wk.wk
            exact floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂.wk.wk heq hal
          · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
            · let Δik := lt (var 1) k₂ :: le (var 1) k₂ :: Δj
              have hne_ik : Δik ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ k₂) :=
                .impI (lt_irrefl k₂ Fm.bot (lt_congr Prf.hyp0 (.eqRefl k₂) Prf.hyp1))
              have hS1ij0 : Δik ⊢[PRAAx] _ :=
                gauss_S1_pref_zero S₂ m₂ k₂ (var 1) (var 0) hP₂.wk.wk.wk
                  hi.wk.wk.wk hj.wk.wk.wk (.orI₁ Prf.hyp0) hne.wk.wk.wk
              have hS1ik0 : Δik ⊢[PRAAx] _ :=
                gauss_S1_pref_zero S₂ m₂ k₂ (var 1) k₂ hP₂.wk.wk.wk
                  hi.wk.wk.wk hk₂.wk.wk.wk (.orI₁ Prf.hyp0) hne_ik
              have heq : Δik ⊢[PRAAx] _ := rationalEq_trans hmul.wk.wk
                (ratEq_add_zero_zero hS1ij0 (ratEq_mul_zero_left _ hS1ik0))
              exact floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂.wk.wk.wk heq
                (atLeast_scalarZero p₂ (ZT.ofNat one))
            · let Δeq := ((var 1 : PTm (n + 2)) ≐ k₂) :: le (var 1) k₂ :: Δj
              have hkEq := (Prf.hyp0 : Δeq ⊢[PRAAx] var 1 ≐ k₂)
              have hS1ij : Δeq ⊢[PRAAx] _ := rationalEq_trans
                (matMul_colPivotElim_left_miss S₂ m₂ m₂ k₂ (colElimVec S₂ k₂ m₂)
                  (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0.wk)
                (rationalEq_of_eq (cell_congr (.eqRefl S₂) hkEq (.eqRefl (var 0))))
              have hS1ik : Δeq ⊢[PRAAx] _ := rationalEq_trans
                (matMul_colPivotElim_left_miss S₂ m₂ m₂ k₂ (colElimVec S₂ k₂ m₂)
                  (var 1) k₂ hi.wk.wk.wk hk₂.wk.wk.wk Prf.hyp0.wk)
                (rationalEq_of_eq (cell_congr (.eqRefl S₂) hkEq (.eqRefl k₂)))
              have hvr : Δeq ⊢[PRAAx] _ := rowElimVec_at S₂ k₂ m₂ (var 0) hj.wk.wk.wk
              have hc : Δeq ⊢[PRAAx] _ := rationalEq_add_congr hS1ij
                (rationalEq_multiply_congr hS1ik (rationalEq_of_eq hvr))
              have hSkk : Δeq ⊢[PRAAx] _ := (unitDiagOffPDiv_diag hS₂.wk.wk.wk hk₂.wk.wk.wk).andE₁
              have hzero : Δeq ⊢[PRAAx] _ := rationalEq_trans hmul.wk.wk
                (rationalEq_trans hc (ratEq_add_mul_neg_div_right (cell S₂ k₂ (var 0)) (cell S₂ k₂ k₂) hSkk))
              exact floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂.wk.wk.wk hzero
                (atLeast_scalarZero p₂ (ZT.ofNat one))
        · have hmul : (le (var 0) k₂ :: Δ) ⊢[PRAAx] _ :=
            matMul_rowPivotElim_right_miss S1₂ m₂ m₂ k₂ vR₂ (var 1) (var 0)
              hi.wk hj.wk Prf.hyp0
          have hal : (le (var 0) k₂ :: Δ) ⊢[PRAAx] _ :=
            gauss_S1_off p₂ S₂ m₂ k₂ (var 1) (var 0) hp₂.wk hS₂.wk hk₂.wk
              hi.wk hj.wk hne.wk
          exact floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂.wk hmul hal
      simpa only [Δ, p₂, m₂, k₂, S₂, S1₂, vR₂, S2₂, S2, S1, EL, ER, vL, vR, S, Syn.shift,
        subst_matMul, subst_colPivotElimMat, subst_rowPivotElimMat, subst_colElimVec,
        subst_rowElimVec] using hMain
  have hPref2 : Γ ⊢[PRAAx] smithPrefixZero m m S2 (succ k) := by
    refine smithPrefixZero_intro m m S2 (succ k) ?_
    let p₂ := Syn.shift (Syn.shift p); let m₂ := Syn.shift (Syn.shift m)
    let k₂ := Syn.shift (Syn.shift k); let S₂ := Syn.shift (Syn.shift S)
    let S1₂ := matMul (colPivotElimMat m₂ k₂ (colElimVec S₂ k₂ m₂)) S₂ m₂ m₂ m₂
    let vR₂ := rowElimVec S₂ k₂ m₂
    let S2₂ := matMul S1₂ (rowPivotElimMat m₂ k₂ vR₂) m₂ m₂ m₂
    let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: (lt (var 1) (succ k₂) ⋎ lt (var 0) (succ k₂)) ::
      lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hk₂ : Δ ⊢[PRAAx] lt k₂ m₂ := by
      simpa only [Δ, k₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hk.shift.shift.wk.wk.wk.wk
    have hS₂ : Δ ⊢[PRAAx] unitDiagOffPDiv p₂ S₂ m₂ := by
      simpa only [Δ, p₂, S₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_unitDiagOffPDiv, Syn.shift] using hS.shift.shift.wk.wk.wk.wk
    have hP₂ : Δ ⊢[PRAAx] smithPrefixZero m₂ m₂ S₂ k₂ := by
      simpa only [Δ, S₂, m₂, k₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_smithPrefixZero, Syn.shift] using hPref.shift.shift.wk.wk.wk.wk
    have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1.wk.wk
    have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0.wk.wk
    have hne : Δ ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ var 0) := Prf.hyp0
    have hpf : Δ ⊢[PRAAx] lt (var 1) (succ k₂) ⋎ lt (var 0) (succ k₂) := Prf.hyp1
    have hMain : Δ ⊢[PRAAx] rationalEq (cell S2₂ (var 1) (var 0)) scalarZero := by
      refine .orE (lt_or_le k₂ (var 0)) ?_ ?_
      · let Δj := lt k₂ (var 0) :: Δ
        have hmul : Δj ⊢[PRAAx] _ := matMul_rowPivotElim_right_hit S1₂ m₂ m₂ k₂ vR₂ (var 1) (var 0)
          hk₂.wk hi.wk hj.wk Prf.hyp0
        have hik_succ : Δj ⊢[PRAAx] lt (var 1) (succ k₂) := by
          refine .orE hpf.wk Prf.hyp0 ?_
          exact .botE _ (lt_irrefl k₂ Fm.bot (lt_of_lt_of_le Prf.hyp1 (Order.le_of_lt_succ Prf.hyp0)))
        refine .orE (Order.lt_succ_cases hik_succ) ?_ ?_
        · let Δik := lt (var 1) k₂ :: Δj
          have hne_ik : Δik ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ k₂) :=
            .impI (lt_irrefl k₂ Fm.bot (lt_congr Prf.hyp0 (.eqRefl k₂) Prf.hyp1))
          have hS1ij0 : Δik ⊢[PRAAx] _ := gauss_S1_pref_zero S₂ m₂ k₂ (var 1) (var 0) hP₂.wk.wk
            hi.wk.wk hj.wk.wk (.orI₁ Prf.hyp0) hne.wk.wk
          have hS1ik0 : Δik ⊢[PRAAx] _ := gauss_S1_pref_zero S₂ m₂ k₂ (var 1) k₂ hP₂.wk.wk
            hi.wk.wk hk₂.wk.wk (.orI₁ Prf.hyp0) hne_ik
          exact rationalEq_trans hmul.wk (ratEq_add_zero_zero hS1ij0 (ratEq_mul_zero_left _ hS1ik0))
        · let Δeq := ((var 1 : PTm (n + 2)) ≐ k₂) :: Δj
          have hik_le : Δeq ⊢[PRAAx] le (var 1) k₂ :=
            le_congr Prf.hyp0.eqSymm (.eqRefl k₂) (le_refl k₂)
          have hS1ij : Δeq ⊢[PRAAx] _ := rationalEq_trans
            (matMul_colPivotElim_left_miss S₂ m₂ m₂ k₂ (colElimVec S₂ k₂ m₂)
              (var 1) (var 0) hi.wk.wk hj.wk.wk hik_le)
            (rationalEq_of_eq (cell_congr (.eqRefl S₂) (Prf.hyp0 : Δeq ⊢[PRAAx] var 1 ≐ k₂) (.eqRefl (var 0))))
          have hS1ik : Δeq ⊢[PRAAx] _ := rationalEq_trans
            (matMul_colPivotElim_left_miss S₂ m₂ m₂ k₂ (colElimVec S₂ k₂ m₂)
              (var 1) k₂ hi.wk.wk hk₂.wk.wk hik_le)
            (rationalEq_of_eq (cell_congr (.eqRefl S₂) (Prf.hyp0 : Δeq ⊢[PRAAx] var 1 ≐ k₂) (.eqRefl k₂)))
          have hvr : Δeq ⊢[PRAAx] _ := rowElimVec_at S₂ k₂ m₂ (var 0) hj.wk.wk
          have hc : Δeq ⊢[PRAAx] _ := rationalEq_add_congr hS1ij
            (rationalEq_multiply_congr hS1ik (rationalEq_of_eq hvr))
          have hSkk : Δeq ⊢[PRAAx] _ := (unitDiagOffPDiv_diag hS₂.wk.wk hk₂.wk.wk).andE₁
          exact rationalEq_trans hmul.wk
            (rationalEq_trans hc (ratEq_add_mul_neg_div_right (cell S₂ k₂ (var 0)) (cell S₂ k₂ k₂) hSkk))
      · have hmul : (le (var 0) k₂ :: Δ) ⊢[PRAAx] _ :=
          matMul_rowPivotElim_right_miss S1₂ m₂ m₂ k₂ vR₂ (var 1) (var 0)
            hi.wk hj.wk Prf.hyp0
        refine .orE (lt_or_le (var 0) k₂) ?_ ?_
        · have hS10 : (lt (var 0) k₂ :: le (var 0) k₂ :: Δ) ⊢[PRAAx] _ :=
            gauss_S1_pref_zero S₂ m₂ k₂ (var 1) (var 0) hP₂.wk.wk
              hi.wk.wk hj.wk.wk (.orI₂ Prf.hyp0) hne.wk.wk
          exact rationalEq_trans hmul.wk hS10
        · let Δjk := le k₂ (var 0) :: le (var 0) k₂ :: Δ
          have hj_eq : Δjk ⊢[PRAAx] var 0 ≐ k₂ := le_antisymm Prf.hyp1 Prf.hyp0
          have hne_ik : Δjk ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ k₂) :=
            .impI (.impE hne.wk.wk.wk (Prf.hyp0.eqTrans hj_eq.wk.eqSymm))
          refine .orE (lt_or_le (var 1) k₂) ?_ ?_
          · have hS10 : (lt (var 1) k₂ :: Δjk) ⊢[PRAAx] _ :=
              gauss_S1_pref_zero S₂ m₂ k₂ (var 1) (var 0) hP₂.wk.wk.wk
                hi.wk.wk.wk hj.wk.wk.wk (.orI₁ Prf.hyp0) hne.wk.wk.wk
            exact rationalEq_trans hmul.wk.wk hS10
          · refine .orE (eq_or_ne (var 1) k₂) ?_ ?_
            · exact .botE _ (.impE hne_ik.wk.wk Prf.hyp0)
            · let Δgt := neg ((var 1 : PTm (n + 2)) ≐ k₂) :: le k₂ (var 1) :: Δjk
              have hki : Δgt ⊢[PRAAx] lt k₂ (var 1) :=
                .orE (lt_or_le k₂ (var 1)) Prf.hyp0
                  (.botE _ (.impE Prf.hyp1 (le_antisymm Prf.hyp0 Prf.hyp1.wk)))
              have hS10 : Δgt ⊢[PRAAx] _ := gauss_S1_colk_zero p₂ S₂ m₂ k₂ (var 1) (var 0)
                hS₂.wk.wk.wk.wk hk₂.wk.wk.wk.wk hi.wk.wk.wk.wk hj.wk.wk.wk.wk hki hj_eq.wk.wk
              exact rationalEq_trans hmul.wk.wk.wk hS10
    simpa only [Δ, m₂, k₂, S₂, S1₂, vR₂, S2₂, S2, S1, EL, ER, vL, vR, S, Syn.shift, subst_matMul,
      subst_colPivotElimMat, subst_rowPivotElimMat, subst_colElimVec, subst_rowElimVec,
      ConciseIPRA.PTm.subst_succ] using hMain
  have hCore : Γ ⊢[PRAAx] gaussDiagInvCore p A m S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
      (matMul R ER m m m) (matMul ERinv Rinv m m m) (succ k) :=
    .andI hL2 (.andI hR2 (.andI hfac2 (.andI hS2Unit hPref2)))
  have hPack : Γ ⊢[PRAAx] gaussDiagInv p A m
      (packState S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
        (matMul R ER m m m) (matMul ERinv Rinv m m m)) (succ k) := by
    have p1 : Γ ⊢[PRAAx] _ := stS_pack S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
      (matMul R ER m m m) (matMul ERinv Rinv m m m)
    have p2 : Γ ⊢[PRAAx] _ := stL_pack S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
      (matMul R ER m m m) (matMul ERinv Rinv m m m)
    have p3 : Γ ⊢[PRAAx] _ := stLinv_pack S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
      (matMul R ER m m m) (matMul ERinv Rinv m m m)
    have p4 : Γ ⊢[PRAAx] _ := stR_pack S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
      (matMul R ER m m m) (matMul ERinv Rinv m m m)
    have p5 : Γ ⊢[PRAAx] _ := stRinv_pack S2 (matMul EL L m m m) (matMul Linv ELinv m m m)
      (matMul R ER m m m) (matMul ERinv Rinv m m m)
    unfold gaussDiagInv
    ipra_eqSubsts (gaussDiagInvCore (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) : Fm PTm 9)
      with [.eqRefl p, .eqRefl A, .eqRefl m, p1.eqSymm, p2.eqSymm, p3.eqSymm, p4.eqSymm,
        p5.eqSymm, .eqRefl (succ k)]
      from hCore using [subst_gaussDiagInvCore]
  exact hPack

private def rationalEqB {m : ℕ} (a b : PTm m) : BFm m :=
  .eq (RationalArgmin.left a b) (RationalArgmin.left b a)

private def integralB {m : ℕ} (p x : PTm m) : BFm m :=
  .not (.eq (rem (denominatorOf x) p) zero)

private def nonzeroB {m : ℕ} (x : PTm m) : BFm m :=
  BFm.le one (zabs (numeratorOf x))

private def zleB {m : ℕ} (u v : ZT m) : BFm m :=
  BFm.le (u.pos + v.neg) (v.pos + u.neg)

private def ztEqB {m : ℕ} (u v : ZT m) : BFm m :=
  .eq (u.pos + v.neg) (v.pos + u.neg)

private def atLeastB {m : ℕ} (p : PTm m) (k : ZT m) (x : PTm m) : BFm m :=
  .imp (nonzeroB x) (zleB k (value p x))

private def matEqRowB {m : ℕ} (A B N i : PTm m) : BFm m :=
  .all N (rationalEqB (cell (Syn.shift A) (Syn.shift i) (var 0))
    (cell (Syn.shift B) (Syn.shift i) (var 0)))

private def matEqB {m : ℕ} (A B M N : PTm m) : BFm m :=
  .all M (matEqRowB (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0))

private def integralRectRowB {m : ℕ} (p A N i : PTm m) : BFm m :=
  .all N (integralB (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

private def integralRectB {m : ℕ} (p A M N : PTm m) : BFm m :=
  .all M (integralRectRowB (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

private def unimodularB {m : ℕ} (p A B k : PTm m) : BFm m :=
  .and (integralRectB p A k k)
    (.and (integralRectB p B k k)
      (.and (matEqB (matMul A B k k k) (identityMat k) k k)
        (matEqB (matMul B A k k k) (identityMat k) k k)))

private def unitDiagOffPDivB {m : ℕ} (p A M : PTm m) : BFm m :=
  let s2 := fun (t : PTm m) => Syn.shift (Syn.shift t)
  .and (integralRectB p A M M)
    (.and (.all M (.and (nonzeroB (cell (Syn.shift A) (var 0) (var 0)))
        (ztEqB (value (Syn.shift p) (cell (Syn.shift A) (var 0) (var 0))) (ZT.ofNat zero))))
      (.all M (.all (Syn.shift M) (.imp (.not (.eq (var 1) (var 0)))
        (atLeastB (s2 p) (ZT.ofNat one) (cell (s2 A) (var 1) (var 0)))))))

private def smithPrefixZeroB {m : ℕ} (M N S k : PTm m) : BFm m :=
  .all M (.all (Syn.shift N)
    (.imp (.or (BFm.lt (var 1) (Syn.shift (Syn.shift k))) (BFm.lt (var 0) (Syn.shift (Syn.shift k))))
      (.imp (.not (.eq (var 1) (var 0)))
        (rationalEqB (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero))))

private def gaussDiagStepInvB {m : ℕ} (p A M k : PTm m) : BFm m :=
  let st := gaussDiagState A M k
  .imp (BFm.le k M)
    (.and (unimodularB p (stL st) (stLinv st) M)
      (.and (unimodularB p (stR st) (stRinv st) M)
        (.and (matEqB (stS st) (matMul (matMul (stL st) A M M M) (stR st) M M M) M M)
          (.and (unitDiagOffPDivB p (stS st) M)
            (smithPrefixZeroB M M (stS st) k)))))

private def gaussDiagStepInvFm (p A M k : PTm n) : Fm PTm n :=
  le k M ⟶ gaussDiagInv p A M (gaussDiagState A M k) k

@[simp] private theorem subst_gaussDiagStepInvFm {l : ℕ} (σ : Fin n → PTm l) (p A M k : PTm n) :
    (gaussDiagStepInvFm p A M k).subst σ =
      gaussDiagStepInvFm (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ M) (Syn.subst σ k) := by
  simp only [gaussDiagStepInvFm, Fm.subst_imp, subst_le, subst_gaussDiagInv, subst_gaussDiagState]

private theorem formula_gaussDiagStepInvB {m : ℕ} (p A M k : PTm m) :
    formula (gaussDiagStepInvB p A M k) = gaussDiagStepInvFm p A M k := rfl

/-- Bounded-induction invariant: for every `k ≤ m`, `k` steps of Gauss/Schur elimination preserve
`p`-unit-diagonal off-`p`-divisibility, unimodularity of the transforms, and prefix-zeroing. -/
theorem gaussDiagState_inv (p A m k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] unitDiagOffPDiv p A m)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] gaussDiagInv p A m (gaussDiagState A m k) k := by
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let B := gaussDiagStepInvB p₁ A₁ m₁ (var 0)
  have hall : Γ ⊢[PRAAx] .all (formula B) := by
    refine induction_of_formula B (formula_gaussDiagStepInvB p₁ A₁ m₁ (var 0)) ?_ ?_
    · simp only [p₁, A₁, m₁, subst_gaussDiagStepInvFm, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      refine .impI ?_
      have hUL := unimodular_identity (Γ := le zero m :: Γ) p m hp.wk
      have hfac : (le zero m :: Γ) ⊢[PRAAx]
          matEq A (matMul (matMul (identityMat m) A m m m) (identityMat m) m m m) m m :=
        matEq_symm (matEq_trans (matMul_congr_left (identityMat m) m m m (matMul_id_left A m m))
          (matMul_id_right A m m))
      have hPref : (le zero m :: Γ) ⊢[PRAAx] smithPrefixZero m m A zero := by
        refine smithPrefixZero_intro m m A zero ?_
        let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) ::
          (lt (var 1) (Syn.shift (Syn.shift (zero : PTm n))) ⋎
            lt (var 0) (Syn.shift (Syn.shift (zero : PTm n)))) ::
          lt (var 0) (Syn.shift (Syn.shift m)) ::
          lt (var 1) (Syn.shift (Syn.shift m)) :: (le zero m :: Γ).map (Fm.shift ∘ Fm.shift)
        have hltz : Δ ⊢[PRAAx] lt (var 1) zero ⋎ lt (var 0) zero := by
          simpa only [Δ, Syn.shift, ConciseIPRA.PTm.subst_zero] using (Prf.hyp1 : Δ ⊢[PRAAx] _)
        exact .orE hltz
          (.botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le (var 1)) Prf.hyp0)))
          (.botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le (var 0)) Prf.hyp0)))
      have hCore : (le zero m :: Γ) ⊢[PRAAx]
          gaussDiagInvCore p A m A (identityMat m) (identityMat m) (identityMat m) (identityMat m) zero :=
        .andI hUL (.andI hUL (.andI hfac (.andI hA.wk hPref)))
      have hPack : (le zero m :: Γ) ⊢[PRAAx]
          gaussDiagInv p A m (packState A (identityMat m) (identityMat m) (identityMat m) (identityMat m)) zero := by
        have p1 : (le zero m :: Γ) ⊢[PRAAx] _ := stS_pack A (identityMat m) (identityMat m) (identityMat m) (identityMat m)
        have p2 : (le zero m :: Γ) ⊢[PRAAx] _ := stL_pack A (identityMat m) (identityMat m) (identityMat m) (identityMat m)
        have p3 : (le zero m :: Γ) ⊢[PRAAx] _ := stLinv_pack A (identityMat m) (identityMat m) (identityMat m) (identityMat m)
        have p4 : (le zero m :: Γ) ⊢[PRAAx] _ := stR_pack A (identityMat m) (identityMat m) (identityMat m) (identityMat m)
        have p5 : (le zero m :: Γ) ⊢[PRAAx] _ := stRinv_pack A (identityMat m) (identityMat m) (identityMat m) (identityMat m)
        unfold gaussDiagInv
        ipra_eqSubsts (gaussDiagInvCore (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
            (var 6) (var 7) (var 8) : Fm PTm 9)
          with [.eqRefl p, .eqRefl A, .eqRefl m, p1.eqSymm, p2.eqSymm, p3.eqSymm, p4.eqSymm,
            p5.eqSymm, .eqRefl zero]
          from hCore using [subst_gaussDiagInvCore]
      exact gaussDiagInv_congr_st (gaussDiagState_zero A m).eqSymm hPack
    · have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
        intro t
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
              Syn.subst (fun i => Syn.repl (succ (var 0)) i.succ) t := Syn.subst_shift _ t
          _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
      have hstep : (gaussDiagStepInvFm p₁ A₁ m₁ (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
          gaussDiagStepInvFm p₁ A₁ m₁ (succ (var 0)) := by
        refine .impI ?_
        let Δ := le (succ (var 0)) m₁ :: gaussDiagStepInvFm p₁ A₁ m₁ (var 0) :: Γ.map Fm.shift
        have hltm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
        have hle : Δ ⊢[PRAAx] le (var 0) m₁ := le_of_lt hltm
        have hih : Δ ⊢[PRAAx] gaussDiagInv p₁ A₁ m₁ (gaussDiagState A₁ m₁ (var 0)) (var 0) :=
          Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) hle
        have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
          simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
        have hpres := gaussDiagOneStep_preserves p₁ A₁ m₁ (var 0) (gaussDiagState A₁ m₁ (var 0))
          hp₁ hltm hih
        exact gaussDiagInv_congr_st (gaussDiagState_succ A₁ m₁ (var 0)).eqSymm hpres
      simpa only [p₁, A₁, m₁, subst_gaussDiagStepInvFm, hrepl p, hrepl A, hrepl m,
        Syn.subst_var, Syn.repl, Fin.cases_zero] using hstep
  have hit := hall.allE k
  have hit' : Γ ⊢[PRAAx] gaussDiagStepInvFm p A m k := by
    rw [formula_gaussDiagStepInvB] at hit
    simpa only [p₁, A₁, m₁, subst_gaussDiagStepInvFm, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hit
  exact Prf.impE hit' hk

/-- Any `p`-integral square matrix whose diagonal entries are `p`-units and off-diagonal
entries have `v_p ≥ 1` has nonzero determinant with `v_p(det A) = 0`. -/
theorem unitDiagOffPDiv_det_unit (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] unitDiagOffPDiv p A m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (ZT.ofNat zero) := by
  have hinv := gaussDiagState_inv p A m m hp hA (le_refl m)
  let st := gaussDiagState A m m
  let S := stS st
  let L := stL st
  let Linv := stLinv st
  let R := stR st
  let Rinv := stRinv st
  have hUL : Γ ⊢[PRAAx] unimodular p L Linv m := hinv.andE₁
  have hUR : Γ ⊢[PRAAx] unimodular p R Rinv m := hinv.andE₂.andE₁
  have hfac : Γ ⊢[PRAAx] matEq S (matMul (matMul L A m m m) R m m m) m m := hinv.andE₂.andE₂.andE₁
  have hS : Γ ⊢[PRAAx] unitDiagOffPDiv p S m := hinv.andE₂.andE₂.andE₂.andE₁
  have hPref : Γ ⊢[PRAAx] smithPrefixZero m m S m := hinv.andE₂.andE₂.andE₂.andE₂
  have hdiag : Γ ⊢[PRAAx] isDiagMat S m := by
    refine isDiagMat_intro S m ?_
    have hPref₂ : (neg ((var 1 : PTm (n + 2)) ≐ var 0) :: lt (var 0) (Syn.shift (Syn.shift m)) ::
        lt (var 1) (Syn.shift (Syn.shift m)) :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
        smithPrefixZero (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m))
          (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift m)) := by
      simpa only [Fm.shift, List.map_map, Function.comp_apply, subst_smithPrefixZero, Syn.shift] using
        hPref.shift.shift.wk.wk.wk
    exact smithPrefixZero_at hPref₂ Prf.hyp1.wk Prf.hyp0.wk (.orI₁ Prf.hyp1.wk) Prf.hyp0
  have hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ nonzero (cell (Syn.shift S) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    have hS₁ : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
        unitDiagOffPDiv (Syn.shift p) (Syn.shift S) (Syn.shift m) := by
      simpa only [Fm.shift, subst_unitDiagOffPDiv, Syn.shift] using hS.shift.wk
    exact (unitDiagOffPDiv_diag hS₁ Prf.hyp0).andE₁
  have hSval := determinant_diag_val p S m hp hdiag hnz
  have hSval0 : Γ ⊢[PRAAx] ZT.eq (value p (determinant S m)) (ZT.ofNat zero) := by
    let p₁ := Syn.shift p; let S₁ := Syn.shift S; let m₁ := Syn.shift m
    let invFm := le (var 0) m₁ ⟶ ZT.eq (diagValSum p₁ S₁ (var 0)) (ZT.ofNat zero)
    have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
      intro t
      calc
        Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
            Syn.subst (fun i => Syn.repl (succ (var 0)) i.succ) t := Syn.subst_shift _ t
        _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
    have hall : Γ ⊢[PRAAx] .all invFm := by
      ipra_qfind (by trivial)
        [invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum,
          ZT.subst_ofNat, ConciseIPRA.PTm.subst_zero, hrepl p, hrepl S, hrepl m]
      · refine .impI (ZT.derive ?_)
        rw [toZ_diagValSum_zero, ZT.toZ_ofNat]
        simp only [Q.mk_zero, map_zero]
      · refine .impI ?_
        let Δ := le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
        have hlt : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
        have hih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ S₁ (var 0)) (ZT.ofNat zero) :=
          Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
        have hS₁ : Δ ⊢[PRAAx] unitDiagOffPDiv p₁ S₁ m₁ := by
          simpa only [Δ, p₁, S₁, m₁, Fm.shift, subst_unitDiagOffPDiv, Syn.shift] using
            hS.shift.wk.wk
        have hv0 := (unitDiagOffPDiv_diag hS₁ hlt).andE₂
        have hstep : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ S₁ (succ (var 0))) (ZT.ofNat zero) := by
          refine ZT.derive ?_
          rw [toZ_diagValSum_succ, ZT.toZ_eq hih, ZT.toZ_eq hv0, ZT.toZ_ofNat]
          simp only [Q.mk_zero, map_zero, _root_.add_zero]
        exact hstep
    have hInst : Γ ⊢[PRAAx] le m m ⟶ ZT.eq (diagValSum p S m) (ZT.ofNat zero) := by
      simpa only [invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum,
        ZT.subst_ofNat, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hall.allE m
    exact zt_eq_trans hSval.andE₂ (Prf.impE hInst (le_refl m))
  have hSp1 := det_val_split_mul hp hfac hSval.andE₁
  have hSp2 := det_val_split_mul hp (matEq_refl (matMul L A m m m) m m) hSp1.andE₁.andE₁
  have hLunit := unimodular_det_unit p L Linv m hp hUL
  have hRunit := unimodular_det_unit p R Rinv m hp hUR
  refine .andI hSp2.andE₁.andE₂ (ZT.derive ?_)
  have eS := ZT.toZ_eq hSval0
  have eSp1 := ZT.toZ_eq hSp1.andE₂
  have eSp2 := ZT.toZ_eq hSp2.andE₂
  have eL := ZT.toZ_eq hLunit.andE₂
  have eR := ZT.toZ_eq hRunit.andE₂
  simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at eSp1 eSp2 eL eR eS ⊢
  linear_combination eS - eSp1 - eSp2 - eL - eR

/-- Constructive `GL_m(ℤ_(p))` inversion for any `unitDiagOffPDiv p A m` matrix. -/
theorem unitDiagOffPDiv_unimodular (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] unitDiagOffPDiv p A m) :
    Γ ⊢[PRAAx] unimodular p A (localSmithInv p A m) m :=
  have hdet := unitDiagOffPDiv_det_unit p A m hp hA
  unimodular_of_det_val_zero p A m hp (unitDiagOffPDiv_integral hA) hdet.andE₁ hdet.andE₂

/-- `M × N` rectangular matrix whose entries are `p`-integral and divisible by `p` (`v_p ≥ 1`). -/
def pDivRect (p E M N : PTm n) : Fm PTm n :=
  integralRect p E M N ⋏
    .all (lt (var 0) (Syn.shift M) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat one)
          (cell (Syn.shift (Syn.shift E)) (var 1) (var 0))))

@[simp] theorem subst_pDivRect {l : ℕ} (σ : Fin n → PTm l) (p E M N : PTm n) :
    (pDivRect p E M N).subst σ =
      pDivRect (Syn.subst σ p) (Syn.subst σ E) (Syn.subst σ M) (Syn.subst σ N) := by
  simp only [pDivRect, Fm.subst_and, Fm.subst_all, Fm.subst_imp, subst_integralRect,
    subst_lt, subst_atLeast, ZT.subst_ofNat, subst_cell, Syn.subst_var, Syn.up_zero,
    RationalMatrixAlgebra.subst_up_shift, up2_one, subst_one]

theorem pDivRect_integral {p E M N : PTm n} (h : Γ ⊢[PRAAx] pDivRect p E M N) :
    Γ ⊢[PRAAx] integralRect p E M N :=
  h.andE₁

theorem pDivRect_at {p E M N i j : PTm n} (h : Γ ⊢[PRAAx] pDivRect p E M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell E i j) := by
  have h1 : Γ ⊢[PRAAx] lt i M ⟶ .all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift E) (Syn.shift i) (var 0))) := by
    simpa only [Fm.subst_imp, Fm.subst_all, subst_lt, subst_atLeast, ZT.subst_ofNat,
      subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
      RationalMatrixAlgebra.subst_up_shift, up_inst_zero, up_inst_one, subst_one] using h.andE₂.allE i
  have h2 : Γ ⊢[PRAAx] lt j N ⟶ atLeast p (ZT.ofNat one) (cell E i j) := by
    simpa only [Fm.subst_imp, subst_lt, subst_atLeast, ZT.subst_ofNat, subst_cell,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_one] using (Prf.impE h1 hi).allE j
  exact .impE h2 hj

theorem pDivRect_intro (p E M N : PTm n) (hInt : Γ ⊢[PRAAx] integralRect p E M N)
    (hAt : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
        Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat one)
        (cell (Syn.shift (Syn.shift E)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] pDivRect p E M N := by
  refine .andI hInt (.allI (.impI (.allI (.impI ?_))))
  simpa only [List.map_cons, List.map_map, Fm.shift, Function.comp_apply, subst_lt,
    Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using hAt

private theorem nearId_unitDiagOffPDiv (p E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] pDivRect p E m m) :
    Γ ⊢[PRAAx] unitDiagOffPDiv p (matAdd (identityMat m) (matNeg E m m) m m) m := by
  have hInt : Γ ⊢[PRAAx] integralRect p (matAdd (identityMat m) (matNeg E m m) m m) m m :=
    integralRect_matAdd p (identityMat m) (matNeg E m m) m m hp (integralRect_identityMat p m hp)
      (integralRect_matNeg p E m m hp (pDivRect_integral hE))
  refine unitDiagOffPDiv_intro p _ m hInt ?_ ?_
  · let p₁ := Syn.shift p; let E₁ := Syn.shift E; let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hE₁ : Δ ⊢[PRAAx] pDivRect p₁ E₁ m₁ m₁ := by
      simpa only [Δ, p₁, E₁, m₁, Fm.shift, subst_pDivRect, Syn.shift] using hE.shift.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (matAdd_at (identityMat m₁) (matNeg E₁ m₁ m₁) m₁ m₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0).eqTrans
        (add_congr (identityMat_diag' m₁ (var 0) Prf.hyp0) (matNeg_at E₁ m₁ m₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0))
    have hu1 := value_one p₁ hp₁
    have hu := unit_add_atLeast_one p₁ scalarOne (negative (cell E₁ (var 0) (var 0))) hp₁
      hu1.andE₁ hu1.andE₂ (atLeast_negative hp₁ (pDivRect_at hE₁ Prf.hyp0 Prf.hyp0))
    simpa only [Δ, p₁, E₁, m₁, Syn.shift, subst_matAdd, subst_identityMat, subst_matNeg] using
      ratEq_unit_of_rationalEq hp₁ (rationalEq_of_eq hc) hu
  · let p₂ := Syn.shift (Syn.shift p); let E₂ := Syn.shift (Syn.shift E); let m₂ := Syn.shift (Syn.shift m)
    let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ ::
      Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk.wk
    have hE₂ : Δ ⊢[PRAAx] pDivRect p₂ E₂ m₂ m₂ := by
      simpa only [Δ, p₂, E₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_pDivRect, Syn.shift] using hE.shift.shift.wk.wk.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (matAdd_at (identityMat m₂) (matNeg E₂ m₂ m₂) m₂ m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk).eqTrans
        (add_congr (identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0)
          (matNeg_at E₂ m₂ m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk))
    have hal := atLeast_add hp₂ (atLeast_scalarZero p₂ (ZT.ofNat one))
      (atLeast_negative hp₂ (pDivRect_at hE₂ Prf.hyp1.wk Prf.hyp0.wk))
    simpa only [Δ, p₂, E₂, m₂, Syn.shift, subst_matAdd, subst_identityMat, subst_matNeg] using
      floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂ (rationalEq_of_eq hc) hal

private theorem nearId_add_unitDiagOffPDiv (p E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] pDivRect p E m m) :
    Γ ⊢[PRAAx] unitDiagOffPDiv p (matAdd (identityMat m) E m m) m := by
  have hInt : Γ ⊢[PRAAx] integralRect p (matAdd (identityMat m) E m m) m m :=
    integralRect_matAdd p (identityMat m) E m m hp (integralRect_identityMat p m hp)
      (pDivRect_integral hE)
  refine unitDiagOffPDiv_intro p _ m hInt ?_ ?_
  · let p₁ := Syn.shift p; let E₁ := Syn.shift E; let m₁ := Syn.shift m
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hE₁ : Δ ⊢[PRAAx] pDivRect p₁ E₁ m₁ m₁ := by
      simpa only [Δ, p₁, E₁, m₁, Fm.shift, subst_pDivRect, Syn.shift] using hE.shift.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (matAdd_at (identityMat m₁) E₁ m₁ m₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0).eqTrans
        (add_congr (identityMat_diag' m₁ (var 0) Prf.hyp0) (.eqRefl _))
    have hu1 := value_one p₁ hp₁
    have hu := unit_add_atLeast_one p₁ scalarOne (cell E₁ (var 0) (var 0)) hp₁
      hu1.andE₁ hu1.andE₂ (pDivRect_at hE₁ Prf.hyp0 Prf.hyp0)
    simpa only [Δ, p₁, E₁, m₁, Syn.shift, subst_matAdd, subst_identityMat] using
      ratEq_unit_of_rationalEq hp₁ (rationalEq_of_eq hc) hu
  · let p₂ := Syn.shift (Syn.shift p); let E₂ := Syn.shift (Syn.shift E); let m₂ := Syn.shift (Syn.shift m)
    let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ ::
      Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk.wk
    have hE₂ : Δ ⊢[PRAAx] pDivRect p₂ E₂ m₂ m₂ := by
      simpa only [Δ, p₂, E₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_pDivRect, Syn.shift] using hE.shift.shift.wk.wk.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (matAdd_at (identityMat m₂) E₂ m₂ m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk).eqTrans
        (add_congr (identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0) (.eqRefl _))
    have hal := atLeast_add hp₂ (atLeast_scalarZero p₂ (ZT.ofNat one))
      (pDivRect_at hE₂ Prf.hyp1.wk Prf.hyp0.wk)
    simpa only [Δ, p₂, E₂, m₂, Syn.shift, subst_matAdd, subst_identityMat] using
      floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂ (rationalEq_of_eq hc) hal

/-- Unimodularity of `I_m - E` when every entry of `E` is `p`-integral and divisible by `p`. -/
theorem nearId_unimodular (p E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] pDivRect p E m m) :
    let M := matAdd (identityMat m) (matNeg E m m) m m
    Γ ⊢[PRAAx] unimodular p M (localSmithInv p M m) m :=
  unitDiagOffPDiv_unimodular p _ m hp (nearId_unitDiagOffPDiv p E m hp hE)

/-- Unimodularity of `I_m + E` when every entry of `E` is `p`-integral and divisible by `p`. -/
theorem nearId_add_unimodular (p E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] pDivRect p E m m) :
    let M := matAdd (identityMat m) E m m
    Γ ⊢[PRAAx] unimodular p M (localSmithInv p M m) m :=
  unitDiagOffPDiv_unimodular p _ m hp (nearId_add_unitDiagOffPDiv p E m hp hE)

/-- Explicit `ℤ_(p)`-inverse of `I_m - w D` when `v_p(w) ≥ 1` and `D` is `p`-integral. -/
def nearIdInv (p w D m : PTm n) : PTm n :=
  localSmithInv p (matAdd (identityMat m) (matNeg (scaleMat w D m m) m m) m m) m

ipra_subst nearIdInv [subst_localSmithInv, subst_matAdd, subst_identityMat, subst_matNeg, subst_scaleMat]

/-- Unimodularity of `I_m - w D` with explicit `ℤ_(p)`-inverse `nearIdInv p w D m`. -/
theorem nearId_scale_unimodular (p w D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hwInt : Γ ⊢[PRAAx] integral p w) (hwPos : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) w)
    (hD : Γ ⊢[PRAAx] integralRect p D m m) :
    Γ ⊢[PRAAx] unimodular p (matAdd (identityMat m) (matNeg (scaleMat w D m m) m m) m m)
      (nearIdInv p w D m) m := by
  have hpDiv : Γ ⊢[PRAAx] pDivRect p (scaleMat w D m m) m m := by
    refine pDivRect_intro p (scaleMat w D m m) m m
      (integralRect_scaleMat p w D m m hp hwInt hD) ?_
    let p₂ := Syn.shift (Syn.shift p); let w₂ := Syn.shift (Syn.shift w)
    let D₂ := Syn.shift (Syn.shift D); let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hwPos₂ : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) w₂ := by
      simpa only [Δ, p₂, w₂, Fm.shift, List.map_map, Function.comp_apply, subst_atLeast,
        ZT.subst_ofNat, subst_one, Syn.shift] using hwPos.shift.shift.wk.wk
    have hD₂ : Δ ⊢[PRAAx] integralRect p₂ D₂ m₂ m₂ := by
      simpa only [Δ, p₂, D₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hD.shift.shift.wk.wk
    have hD0 := atLeast_zero_of_integral hp₂ (integralRect_at hD₂ Prf.hyp1 Prf.hyp0)
    have hal := atLeast_congr_bound
      (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]) :
        Δ ⊢[PRAAx] ZT.eq (ZT.ofNat one) (ZT.ofNat one + ZT.ofNat zero))
      (atLeast_multiply hp₂ hwPos₂ hD0)
    have hsc : Δ ⊢[PRAAx] _ := scaleMat_at w₂ D₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    simpa only [Δ, p₂, w₂, D₂, m₂, Syn.shift, subst_scaleMat] using
      floor_of_equal p₂ _ _ (ZT.ofNat one) hp₂ (rationalEq_of_eq hsc) hal
  exact nearId_unimodular p (scaleMat w D m m) m hp hpDiv

/-- Exceptional-prime exact inclusion (`rh_price.tex` §374): from a near-inverse
`a I_N = G C + u₀ D` with `u₀ ~ a * w`, `v_p(w) ≥ 1`, `w` and `C, D` `p`-integral,
setting `C' := C · nearIdInv p w D N` gives `C'` `p`-integral and `a I_N = G C'`. -/
theorem exact_factor_of_near_inverse (p G C D a u₀ w L N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hwInt : Γ ⊢[PRAAx] integral p w)
    (hwPos : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) w)
    (hu : Γ ⊢[PRAAx] rationalEq u₀ (multiply a w))
    (hC : Γ ⊢[PRAAx] integralRect p C L N) (hD : Γ ⊢[PRAAx] integralRect p D N N)
    (hEq : Γ ⊢[PRAAx] matEq (scaleMat a (identityMat N) N N)
      (matAdd (matMul G C N L N) (scaleMat u₀ D N N) N N) N N) :
    let C' := matMul C (nearIdInv p w D N) L N N
    Γ ⊢[PRAAx] integralRect p C' L N ⋏
      matEq (scaleMat a (identityMat N) N N) (matMul G C' N L N) N N := by
  intro C'
  let V := nearIdInv p w D N
  have hUnim := nearId_scale_unimodular p w D N hp hwInt hwPos hD
  have hC'Int : Γ ⊢[PRAAx] integralRect p C' L N :=
    integralRect_matMul p C V L N N hp hC hUnim.andE₂.andE₁
  have huD : Γ ⊢[PRAAx] matEq (scaleMat u₀ D N N) (scaleMat a (scaleMat w D N N) N N) N N :=
    matEq_trans (scaleMat_congr_matEq hu (matEq_refl D N N))
      (matEq_symm (scaleMat_scaleMat a w D N N))
  have hSub : Γ ⊢[PRAAx] matEq (matMul G C N L N)
      (matAdd (scaleMat a (identityMat N) N N) (matNeg (scaleMat u₀ D N N) N N) N N) N N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_zero_right (matMul G C N L N) N N)
    have q2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matMul G C N L N) N N)
      (matEq_symm (matAdd_neg_cancel (scaleMat u₀ D N N) N N))
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_assoc (matMul G C N L N) (scaleMat u₀ D N N)
      (matNeg (scaleMat u₀ D N N) N N) N N)
    have q4 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_symm hEq)
      (matEq_refl (matNeg (scaleMat u₀ D N N) N N) N N)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  have hGC : Γ ⊢[PRAAx] matEq (matMul G C N L N)
      (scaleMat a (matAdd (identityMat N) (matNeg (scaleMat w D N N) N N) N N) N N) N N := by
    have q1 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (scaleMat a (identityMat N) N N) N N)
      (matNeg_congr_matEq huD)
    have q2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (scaleMat a (identityMat N) N N) N N)
      (matEq_symm (scaleMat_neg a (scaleMat w D N N) N N))
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_add a (identityMat N) (matNeg (scaleMat w D N N) N N) N N)
    exact matEq_trans hSub (matEq_trans q1 (matEq_trans q2 q3))
  have hMul : Γ ⊢[PRAAx] matEq (matMul G C' N L N) (scaleMat a (identityMat N) N N) N N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G C V N L N N)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left V N N N hGC
    have q3 : Γ ⊢[PRAAx] _ := scaleMat_mul_right a
      (matAdd (identityMat N) (matNeg (scaleMat w D N N) N N) N N) V N N N
    have q4 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl a) hUnim.andE₂.andE₂.andE₁
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  exact .andI hC'Int (matEq_symm hMul)

/-! ## Section 2: Elementary-Divisor Retraction and Exceptional-Prime Exact Inclusion -/

private theorem integralRect_subMat_zero (p A M N M' N' : PTm n)
    (hM : Γ ⊢[PRAAx] le M M') (hN : Γ ⊢[PRAAx] le N N')
    (hA : Γ ⊢[PRAAx] integralRect p A M' N') :
    Γ ⊢[PRAAx] integralRect p (subMat A zero zero M N) M N :=
  integralRect_subMat p A zero zero M N M' N'
    (le_congr (ipra_zero_add M).eqSymm (.eqRefl M') hM)
    (le_congr (ipra_zero_add N).eqSymm (.eqRefl N') hN) hA

private theorem matEq_subMat_zero {A B : PTm n} (M N M' N' : PTm n)
    (hM : Γ ⊢[PRAAx] le M M') (hN : Γ ⊢[PRAAx] le N N')
    (hAB : Γ ⊢[PRAAx] matEq A B M' N') :
    Γ ⊢[PRAAx] matEq (subMat A zero zero M N) (subMat B zero zero M N) M N :=
  matEq_subMat (le_congr (ipra_zero_add M).eqSymm (.eqRefl M') hM)
    (le_congr (ipra_zero_add N).eqSymm (.eqRefl N') hN) hAB

private theorem eq_zero_of_mul_nonzero {a b : PTm n} (hb : Γ ⊢[PRAAx] nonzero b)
    (h : Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero) :
    Γ ⊢[PRAAx] rationalEq a scalarZero := by
  have hrec : Γ ⊢[PRAAx] rationalEq a (multiply (multiply a b) (reciprocal b)) := by
    have p1 : Γ ⊢[PRAAx] rationalEq a (recode a) := rationalEq_symm (rationalEq_recode a)
    have p2 : Γ ⊢[PRAAx] rationalEq (recode a) (multiply a scalarOne) :=
      rationalEq_of_eq (multiply_one_right a).eqSymm
    have p3 : Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) (multiply a (multiply b (reciprocal b))) :=
      rationalEq_of_eq (multiply_congr (.eqRefl a) (multiply_reciprocal_right b hb).eqSymm)
    have p4 : Γ ⊢[PRAAx] rationalEq (multiply a (multiply b (reciprocal b)))
        (multiply (multiply a b) (reciprocal b)) :=
      rationalEq_of_eq (multiply_associative a b (reciprocal b)).eqSymm
    exact rationalEq_trans p1 (rationalEq_trans p2 (rationalEq_trans p3 p4))
  have hm := rationalEq_multiply_congr h (rationalEq_refl (reciprocal b))
  have hz : Γ ⊢[PRAAx] rationalEq (multiply scalarZero (reciprocal b)) scalarZero :=
    rationalEq_of_eq (multiply_zero_left (reciprocal b))
  exact rationalEq_trans hrec (rationalEq_trans hm hz)

private theorem formula_le {m : ℕ} (s t : PTm m) : formula (BFm.le s t) = le s t := rfl

private theorem shift_var0 {k : ℕ} : Syn.shift (var 0 : PTm (k + 1)) = var 1 := rfl
private theorem shift_succ {k : ℕ} (t : PTm k) : Syn.shift (succ t) = succ (Syn.shift t) :=
  ConciseIPRA.PTm.subst_succ _ t
private theorem inst_one {k : ℕ} (a : PTm (k + 1)) : Syn.inst a (1 : Fin (k + 1 + 1)) = var 0 := rfl
private theorem inst_up_shift_one {k : ℕ} (a : PTm (k + 1 + 1)) :
    Syn.subst (Syn.inst a)
      (Syn.up (fun i : Fin (k + 1) => (var i.succ : PTm (k + 1 + 1))) (1 : Fin (k + 1 + 1))) =
      var 1 := rfl

private def antitoneInvB {m : ℕ} (f : PTm 2) (M x k : PTm m) : BFm m :=
  let r := ap2 (sumF f) k x
  .imp (BFm.le k M)
    (.and (BFm.le r k)
      (.and (.all r (.eq (inst2 f (var 0) (Syn.shift x)) one))
        (.all k (.imp (BFm.le (Syn.shift r) (var 0)) (.eq (inst2 f (var 0) (Syn.shift x)) zero)))))

private def antitoneInvFm (f : PTm 2) (M x k : PTm n) : Fm PTm n :=
  formula (antitoneInvB f M x k)

@[simp] private theorem subst_antitoneInvFm {l : ℕ} (σ : Fin n → PTm l)
    (f : PTm 2) (M x k : PTm n) :
    (antitoneInvFm f M x k).subst σ =
      antitoneInvFm f (Syn.subst σ M) (Syn.subst σ x) (Syn.subst σ k) := by
  simp only [antitoneInvFm, ← formula_subst, antitoneInvB, BFm.subst, BFm.le,
    subst_ap2, subst_inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_zero, subst_one,
    Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift]

/-- Summing a `{0, 1}`-valued antitone bounded predicate computes a sharp cutoff prefix `r ≤ m`:
every `j < r` evaluates to `1`, and every `j` with `r ≤ j < m` evaluates to `0`. -/
theorem antitone_bool_sum_prefix (f : PTm 2) (m x : PTm n)
    (h01 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐ zero ⋎ inst2 f (var 0) (Syn.shift x) ≐ one)))
    (hanti : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        le (var 1) (var 0) ⟶
        le (inst2 f (var 0) (Syn.shift (Syn.shift x)))
          (inst2 f (var 1) (Syn.shift (Syn.shift x)))))) :
    let r := ap2 (sumF f) m x
    Γ ⊢[PRAAx] le r m ⋏
      .all (lt (var 0) (Syn.shift r) ⟶ inst2 f (var 0) (Syn.shift x) ≐ one) ⋏
      .all (lt (var 0) (Syn.shift m) ⟶ le (Syn.shift r) (var 0) ⟶
        inst2 f (var 0) (Syn.shift x) ≐ zero) := by
  intro r
  let m₁ := Syn.shift m; let x₁ := Syn.shift x
  let B := antitoneInvB f m₁ x₁ (var 0)
  have hall : Γ ⊢[PRAAx] .all (formula B) := by
    refine induction_of_formula B (rfl : formula B = antitoneInvFm f m₁ x₁ (var 0)) ?_ ?_
    · change Γ ⊢[PRAAx] (antitoneInvFm f m₁ x₁ (var 0)).subst (Syn.inst zero)
      rw [subst_antitoneInvFm]
      simp only [m₁, x₁, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      dsimp only [antitoneInvFm, antitoneInvB, formula, BFm.le]
      refine .impI ?_
      let Δ₀ := le zero m :: Γ
      have hr0 : Δ₀ ⊢[PRAAx] ap2 (sumF f) zero x ≐ zero := sum_zero f x
      refine .andI (le_congr hr0.eqSymm (.eqRefl zero) (le_refl zero))
        (.andI (.allI (.impI ?_)) (.allI (.impI (.impI ?_))))
      · have hlt : (lt (var 0) (Syn.shift (ap2 (sumF f) zero x)) :: Δ₀.map Fm.shift) ⊢[PRAAx]
            lt (var 0) (ap2 (sumF f) zero (Syn.shift x)) := by
          simpa only [Syn.shift, subst_ap2, ConciseIPRA.PTm.subst_zero] using
            (Prf.hyp0 : (lt (var 0) (Syn.shift (ap2 (sumF f) zero x)) :: Δ₀.map Fm.shift) ⊢[PRAAx] _)
        exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le (var 0))
          (lt_congr (.eqRefl (var 0)) (sum_zero f (Syn.shift x)) hlt)))
      · have hlt : (le (Syn.shift (ap2 (sumF f) zero x)) (var 0) :: lt (var 0) (Syn.shift zero) :: Δ₀.map Fm.shift) ⊢[PRAAx]
            lt (var 0) zero := by
          simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using
            (Prf.hyp1 : (le (Syn.shift (ap2 (sumF f) zero x)) (var 0) :: lt (var 0) (Syn.shift zero) :: Δ₀.map Fm.shift) ⊢[PRAAx] _)
        exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le (var 0)) hlt))
    · have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
        intro t
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
              Syn.subst (fun i => Syn.repl (succ (var 0)) i.succ) t := Syn.subst_shift _ t
          _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
      have hstep : (antitoneInvFm f m₁ x₁ (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
          antitoneInvFm f m₁ x₁ (succ (var 0)) := by
        refine .impI ?_
        let Δ := le (succ (var 0)) m₁ :: antitoneInvFm f m₁ x₁ (var 0) :: Γ.map Fm.shift
        have hltm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
        have hlem : Δ ⊢[PRAAx] le (var 0) m₁ := le_of_lt hltm
        have hih_raw : Δ ⊢[PRAAx] le (var 0) m₁ ⟶
            le (ap2 (sumF f) (var 0) x₁) (var 0) ⋏
              .all (lt (var 0) (Syn.shift (ap2 (sumF f) (var 0) x₁)) ⟶
                inst2 f (var 0) (Syn.shift x₁) ≐ one) ⋏
              .all (lt (var 0) (Syn.shift (var 0)) ⟶
                le (Syn.shift (ap2 (sumF f) (var 0) x₁)) (var 0) ⟶
                inst2 f (var 0) (Syn.shift x₁) ≐ zero) := Prf.hyp1
        have hih := Prf.impE hih_raw hlem
        have h01₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
            (inst2 f (var 0) (Syn.shift x₁) ≐ zero ⋎ inst2 f (var 0) (Syn.shift x₁) ≐ one)) := by
          simpa only [Δ, m₁, x₁, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
            subst_lt, subst_inst2, ConciseIPRA.PTm.subst_zero, subst_one, Syn.subst_var,
            Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
            h01.shift.wk.wk
        have hanti₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
            .all (lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶ le (var 1) (var 0) ⟶
              le (inst2 f (var 0) (Syn.shift (Syn.shift x₁)))
                (inst2 f (var 1) (Syn.shift (Syn.shift x₁))))) := by
          simpa only [Δ, m₁, x₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le,
            subst_inst2, Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
            up2_one, subst_succ_eq_shift] using hanti.shift.wk.wk
        have hfk01 : Δ ⊢[PRAAx] inst2 f (var 0) x₁ ≐ zero ⋎ inst2 f (var 0) x₁ ≐ one := by
          have hallE : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶
              (inst2 f (var 0) x₁ ≐ zero ⋎ inst2 f (var 0) x₁ ≐ one) := by
            simpa only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2,
              ConciseIPRA.PTm.subst_zero, subst_one, Syn.subst_var, Syn.inst_zero,
              Syn.subst_inst_shift] using h01₁.allE (var 0)
          exact .impE hallE hltm
        let rk := ap2 (sumF f) (var 0) x₁
        let rk' := ap2 (sumF f) (succ (var 0)) x₁
        have hsuccEq : Δ ⊢[PRAAx] rk' ≐ rk + inst2 f (var 0) x₁ := sum_succ' f (var 0) x₁
        refine .orE hfk01 ?_ ?_
        · let Δ0 := (inst2 f (var 0) x₁ ≐ zero) :: Δ
          have heq_r : Δ0 ⊢[PRAAx] rk' ≐ rk :=
            hsuccEq.wk.eqTrans ((congrAdd (.eqRefl rk) Prf.hyp0).eqTrans (ipra_add_zero rk))
          have hle_succ : Δ0 ⊢[PRAAx] le rk' (succ (var 0)) :=
            le_congr heq_r.eqSymm (.eqRefl (succ (var 0)))
              (le_trans hih.andE₁.wk (le_succ_self (var 0)))
          have hp1 : Δ0 ⊢[PRAAx] .all (lt (var 0) (Syn.shift rk') ⟶
              inst2 f (var 0) (Syn.shift x₁) ≐ one) := by
            refine .allI (.impI ?_)
            let Δj := lt (var 0) (Syn.shift rk') :: Δ0.map Fm.shift
            have hlt_rk : Δj ⊢[PRAAx] lt (var 0) (Syn.shift rk) :=
              lt_congr (.eqRefl (var 0)) heq_r.shift.wk Prf.hyp0
            have hallE : Δj ⊢[PRAAx] lt (var 0) (Syn.shift rk) ⟶
                inst2 f (var 0) (Syn.shift x₁) ≐ one := by
              simpa only [Δj, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
                subst_inst2, subst_one, Syn.subst_var, Syn.up_zero,
                RationalMatrixAlgebra.subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift,
                subst_succ_eq_shift] using (hih.andE₂.andE₁.wk : Δ0 ⊢[PRAAx] _).shift.wk.allE (var 0)
            exact .impE hallE hlt_rk
          have hp2 : Δ0 ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (var 0))) ⟶
              le (Syn.shift rk') (var 0) ⟶ inst2 f (var 0) (Syn.shift x₁) ≐ zero) := by
            refine .allI (.impI (.impI ?_))
            let Δj := le (Syn.shift rk') (var 0) :: lt (var 0) (Syn.shift (succ (var 0))) :: Δ0.map Fm.shift
            have hsuc_v0 : Syn.shift (succ (var 0 : PTm (n + 1))) = succ (Syn.shift (var 0 : PTm (n + 1))) :=
              shift_succ (var 0)
            have hlt_s : Δj ⊢[PRAAx] lt (var 0) (succ (Syn.shift (var 0))) := by
              rw [← hsuc_v0]
              exact Prf.hyp1
            have hlerk : Δj ⊢[PRAAx] le (Syn.shift rk) (var 0) :=
              le_congr heq_r.shift.wk.wk (.eqRefl (var 0)) Prf.hyp0
            refine .orE (Order.lt_succ_cases hlt_s) ?_ ?_
            · have hallE : (lt (var 0) (Syn.shift (var 0)) :: Δj) ⊢[PRAAx]
                  lt (var 0) (Syn.shift (var 0)) ⟶ le (Syn.shift rk) (var 0) ⟶
                  inst2 f (var 0) (Syn.shift x₁) ≐ zero := by
                have hs : Δ0 ⊢[PRAAx] .all (lt (var 0) (Syn.shift (var 0)) ⟶
                    le (Syn.shift rk) (var 0) ⟶ inst2 f (var 0) (Syn.shift x₁) ≐ zero) :=
                  hih.andE₂.andE₂.wk
                simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le,
                  subst_inst2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up_zero,
                  RationalMatrixAlgebra.subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift,
                  subst_succ_eq_shift, shift_var0, fin_succ_zero, inst_up_shift_one] using
                  hs.shift.wk.wk.wk.allE (var 0)
              exact .impE (.impE hallE Prf.hyp0) hlerk.wk
            · have hfk : (((var 0 : PTm (n + 2)) ≐ Syn.shift (var 0)) :: Δj) ⊢[PRAAx]
                  inst2 f (var 0) (Syn.shift x₁) ≐ inst2 f (Syn.shift (var 0)) (Syn.shift x₁) := by
                ipra_congr (inst2 f (var 0) (var 1) : PTm 2)
                  with [Prf.hyp0, .eqRefl (Syn.shift x₁)] using [subst_inst2]
              have hfkz : (((var 0 : PTm (n + 2)) ≐ Syn.shift (var 0)) :: Δj) ⊢[PRAAx]
                  inst2 f (Syn.shift (var 0)) (Syn.shift x₁) ≐ zero := by
                simpa only [Fm.shift, Fm.subst_eq, subst_inst2, ConciseIPRA.PTm.subst_zero,
                  Syn.subst_var, subst_succ_eq_shift, shift_var0, fin_succ_zero] using
                  (Prf.hyp0 : Δ0 ⊢[PRAAx] inst2 f (var 0) x₁ ≐ zero).shift.wk.wk.wk
              exact hfk.eqTrans hfkz
          exact .andI hle_succ (.andI hp1 hp2)
        · let Δ1 := (inst2 f (var 0) x₁ ≐ one) :: Δ
          have hAllPrev : Δ1 ⊢[PRAAx] .all (lt (var 0) (Syn.shift (var 0)) ⟶
              inst2 f (var 0) (Syn.shift x₁) ≐ one) := by
            refine .allI (.impI ?_)
            let Δj := lt (var 0) (Syn.shift (var 0)) :: Δ1.map Fm.shift
            have hk_lt_m : Δj ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift m₁) := by
              simpa only [Fm.shift, subst_lt, Syn.subst_var, subst_succ_eq_shift, shift_var0,
                fin_succ_zero] using (hltm.wk : Δ1 ⊢[PRAAx] _).shift.wk
            have hj_lt_m : Δj ⊢[PRAAx] lt (var 0) (Syn.shift m₁) := ipra_lt_trans Prf.hyp0 hk_lt_m
            have hj_le_k : Δj ⊢[PRAAx] le (var 0) (Syn.shift (var 0)) := le_of_lt Prf.hyp0
            have hanti_j1 : Δj ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶
                le (var 1) (var 0) ⟶
                le (inst2 f (var 0) (Syn.shift (Syn.shift x₁)))
                  (inst2 f (var 1) (Syn.shift (Syn.shift x₁)))) := by
              have h1 : Δj ⊢[PRAAx] lt (var 0) (Syn.shift m₁) ⟶
                  .all (lt (var 0) (Syn.shift (Syn.shift m₁)) ⟶ le (var 1) (var 0) ⟶
                    le (inst2 f (var 0) (Syn.shift (Syn.shift x₁)))
                      (inst2 f (var 1) (Syn.shift (Syn.shift x₁)))) := by
                simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le, subst_inst2,
                  Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, Syn.inst_zero,
                  Syn.subst_inst_shift, up_inst_zero, up_inst_one, up2_one, subst_succ_eq_shift,
                  shift_var0, fin_succ_zero] using (hanti₁.wk : Δ1 ⊢[PRAAx] _).shift.wk.allE (var 0)
              exact .impE h1 hj_lt_m
            have hle_j : Δj ⊢[PRAAx] le (inst2 f (Syn.shift (var 0)) (Syn.shift x₁))
                (inst2 f (var 0) (Syn.shift x₁)) := by
              have h2 : Δj ⊢[PRAAx] lt (Syn.shift (var 0)) (Syn.shift m₁) ⟶
                  le (var 0) (Syn.shift (var 0)) ⟶
                  le (inst2 f (Syn.shift (var 0)) (Syn.shift x₁)) (inst2 f (var 0) (Syn.shift x₁)) := by
                simpa only [Fm.subst_imp, subst_lt, subst_le, subst_inst2, Syn.subst_var,
                  Syn.inst_zero, Syn.subst_inst_shift, inst_one, subst_succ_eq_shift] using
                  hanti_j1.allE (Syn.shift (var 0))
              exact .impE (.impE h2 hk_lt_m) hj_le_k
            have hfk1 : Δj ⊢[PRAAx] inst2 f (Syn.shift (var 0)) (Syn.shift x₁) ≐ one := by
              simpa only [Fm.shift, Fm.subst_eq, subst_inst2, subst_one, Syn.subst_var,
                subst_succ_eq_shift, shift_var0, fin_succ_zero] using
                (Prf.hyp0 : Δ1 ⊢[PRAAx] inst2 f (var 0) x₁ ≐ one).shift.wk
            have h1le : Δj ⊢[PRAAx] le one (inst2 f (var 0) (Syn.shift x₁)) :=
              le_congr hfk1 (.eqRefl _) hle_j
            have h01j : Δj ⊢[PRAAx] inst2 f (var 0) (Syn.shift x₁) ≐ zero ⋎
                inst2 f (var 0) (Syn.shift x₁) ≐ one := by
              have h3 : Δj ⊢[PRAAx] lt (var 0) (Syn.shift m₁) ⟶
                  (inst2 f (var 0) (Syn.shift x₁) ≐ zero ⋎
                    inst2 f (var 0) (Syn.shift x₁) ≐ one) := by
                simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
                  subst_lt, subst_inst2, ConciseIPRA.PTm.subst_zero, subst_one, Syn.subst_var,
                  Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, Syn.inst_zero,
                  Syn.subst_inst_shift, subst_succ_eq_shift] using
                  (h01₁.wk : Δ1 ⊢[PRAAx] _).shift.wk.allE (var 0)
              exact .impE h3 hj_lt_m
            exact .orE h01j
              (.botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) Prf.hyp0 h1le.wk)))
              Prf.hyp0
          have hr_eq : Δ1 ⊢[PRAAx] rk ≐ var 0 := by
            have hcb := sum_congr_bounded (Γ := Δ1) f (one : PTm 2) x₁ x₁ (var 0) (by
              refine .allI (.impI ?_)
              have hallE : (lt (var 0) (Syn.shift (var 0)) :: Δ1.map Fm.shift) ⊢[PRAAx]
                  lt (var 0) (Syn.shift (var 0)) ⟶ inst2 f (var 0) (Syn.shift x₁) ≐ one := by
                simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
                  subst_inst2, subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
                  Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift,
                  shift_var0, fin_succ_zero, inst_up_shift_one] using
                  hAllPrev.shift.wk.allE (var 0)
              have hone : inst2 (one : PTm 2) (var 0) (Syn.shift x₁) = one := subst_one _
              rw [hone]
              exact Prf.impE hallE Prf.hyp0)
            exact hcb.eqTrans (sum_one_body (var 0) x₁)
          have hr'_eq : Δ1 ⊢[PRAAx] rk' ≐ succ (var 0) := by
            refine hsuccEq.wk.eqTrans ((congrAdd hr_eq Prf.hyp0).eqTrans ?_)
            apply deriveNat
            simp only [one, Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
            ring
          have hle_succ : Δ1 ⊢[PRAAx] le rk' (succ (var 0)) :=
            le_congr hr'_eq.eqSymm (.eqRefl _) (le_refl (succ (var 0)))
          have hp1 : Δ1 ⊢[PRAAx] .all (lt (var 0) (Syn.shift rk') ⟶
              inst2 f (var 0) (Syn.shift x₁) ≐ one) := by
            refine .allI (.impI ?_)
            let Δj := lt (var 0) (Syn.shift rk') :: Δ1.map Fm.shift
            have hlt_s : Δj ⊢[PRAAx] lt (var 0) (succ (Syn.shift (var 0))) :=
              lt_congr (.eqRefl (var 0))
                (by simpa only [Fm.shift, Fm.subst_eq, subst_succ_eq_shift, shift_succ] using hr'_eq.shift.wk)
                Prf.hyp0
            refine .orE (Order.lt_succ_cases hlt_s) ?_ ?_
            · have hallE : (lt (var 0) (Syn.shift (var 0)) :: Δj) ⊢[PRAAx]
                  lt (var 0) (Syn.shift (var 0)) ⟶ inst2 f (var 0) (Syn.shift x₁) ≐ one := by
                simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt,
                  subst_inst2, subst_one, Syn.subst_var, Syn.up_zero,
                  RationalMatrixAlgebra.subst_up_shift, Syn.inst_zero, Syn.subst_inst_shift,
                  subst_succ_eq_shift, shift_var0, fin_succ_zero, inst_up_shift_one] using
                  hAllPrev.shift.wk.wk.allE (var 0)
              exact .impE hallE Prf.hyp0
            · have hfk : (((var 0 : PTm (n + 2)) ≐ Syn.shift (var 0)) :: Δj) ⊢[PRAAx]
                  inst2 f (var 0) (Syn.shift x₁) ≐ inst2 f (Syn.shift (var 0)) (Syn.shift x₁) := by
                ipra_congr (inst2 f (var 0) (var 1) : PTm 2)
                  with [Prf.hyp0, .eqRefl (Syn.shift x₁)] using [subst_inst2]
              have hfk1 : (((var 0 : PTm (n + 2)) ≐ Syn.shift (var 0)) :: Δj) ⊢[PRAAx]
                  inst2 f (Syn.shift (var 0)) (Syn.shift x₁) ≐ one := by
                simpa only [Fm.shift, Fm.subst_eq, subst_inst2, subst_one, Syn.subst_var,
                  subst_succ_eq_shift, shift_var0, fin_succ_zero] using
                  (Prf.hyp0 : Δ1 ⊢[PRAAx] inst2 f (var 0) x₁ ≐ one).shift.wk.wk
              exact hfk.eqTrans hfk1
          have hp2 : Δ1 ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (var 0))) ⟶
              le (Syn.shift rk') (var 0) ⟶ inst2 f (var 0) (Syn.shift x₁) ≐ zero) := by
            refine .allI (.impI (.impI ?_))
            let Δj := le (Syn.shift rk') (var 0) :: lt (var 0) (Syn.shift (succ (var 0))) :: Δ1.map Fm.shift
            have hs_le : Δj ⊢[PRAAx] le (succ (Syn.shift (var 0))) (var 0) :=
              le_congr
                (by simpa only [Fm.shift, Fm.subst_eq, subst_succ_eq_shift, shift_succ] using hr'_eq.shift.wk.wk)
                (.eqRefl (var 0)) Prf.hyp0
            have hsuc_v0 : Syn.shift (succ (var 0 : PTm (n + 1))) = succ (Syn.shift (var 0 : PTm (n + 1))) :=
              shift_succ (var 0)
            have hj_lt : Δj ⊢[PRAAx] lt (var 0) (succ (Syn.shift (var 0))) := by
              rw [← hsuc_v0]
              exact Prf.hyp1
            exact .botE _ (lt_irrefl (var 0) Fm.bot (lt_of_lt_of_le hj_lt hs_le))
          exact .andI hle_succ (.andI hp1 hp2)
      change (antitoneInvFm f m₁ x₁ (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
        (antitoneInvFm f m₁ x₁ (var 0)).subst (Syn.repl (succ (var 0)))
      simpa only [m₁, x₁, subst_antitoneInvFm, hrepl m, hrepl x, Syn.subst_var, Syn.repl,
        Fin.cases_zero] using hstep
  have hit := hall.allE m
  have hit' : Γ ⊢[PRAAx] antitoneInvFm f m x m := by
    change Γ ⊢[PRAAx] (antitoneInvFm f m₁ x₁ (var 0)).subst (Syn.inst m) at hit
    simpa only [m₁, x₁, subst_antitoneInvFm, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hit
  simpa only [antitoneInvFm, formula, antitoneInvB, formula_le, r] using Prf.impE hit' (le_refl m)

/-- Projection off the image of split inclusion `Q₀` along left inverse `P₀`:
`projCompl Q₀ P₀ B₀ := B₀ - Q₀ (P₀ B₀)`. -/
def projCompl (Q0 P0 B0 N R K : PTm n) : PTm n :=
  matAdd B0 (matNeg (matMul Q0 (matMul P0 B0 R N K) N R K) N K) N K

ipra_subst projCompl [subst_matAdd, subst_matNeg, subst_matMul]

/-- `projCompl Q₀ P₀ B₀` is `p`-integral whenever `Q₀`, `P₀`, and `B₀` are `p`-integral. -/
theorem projCompl_integral (p Q0 P0 B0 N R K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hQ : Γ ⊢[PRAAx] integralRect p Q0 N R) (hP : Γ ⊢[PRAAx] integralRect p P0 R N)
    (hB : Γ ⊢[PRAAx] integralRect p B0 N K) :
    Γ ⊢[PRAAx] integralRect p (projCompl Q0 P0 B0 N R K) N K :=
  integralRect_matAdd p B0 _ N K hp hB
    (integralRect_matNeg p _ N K hp (integralRect_matMul p Q0 (matMul P0 B0 R N K) N R K hp hQ
      (integralRect_matMul p P0 B0 R N K hp hP hB)))

/-- When `P₀ · Q₀ = I_R`, `P₀ · projCompl Q₀ P₀ B₀ = 0`. -/
theorem projCompl_left_zero (Q0 P0 B0 N R K : PTm n)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P0 Q0 R N R) (identityMat R) R R) :
    Γ ⊢[PRAAx] matEq (matMul P0 (projCompl Q0 P0 B0 N R K) R N K) (zeroMat R K) R K := by
  let PB := matMul P0 B0 R N K
  let QPB := matMul Q0 PB N R K
  have hdist : Γ ⊢[PRAAx] _ := matMul_add_right P0 B0 (matNeg QPB N K) R N K
  have hneg : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl PB R K) (matMul_neg_right P0 QPB R N K)
  have hassoc : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl PB R K)
    (matNeg_congr_matEq (matEq_symm (matMul_assoc P0 Q0 PB R N R K)))
  have hmul : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl PB R K)
    (matNeg_congr_matEq (matMul_congr_left PB R R K hPQ))
  have hid : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl PB R K)
    (matNeg_congr_matEq (matMul_id_left PB R K))
  exact matEq_trans hdist (matEq_trans hneg (matEq_trans hassoc
    (matEq_trans hmul (matEq_trans hid (matAdd_neg_cancel PB R K)))))

/-- Canonical splitting identity `B₀ = Q₀ (P₀ B₀) + projCompl Q₀ P₀ B₀`. -/
theorem projCompl_decomp (Q0 P0 B0 N R K : PTm n) :
    Γ ⊢[PRAAx] matEq B0
      (matAdd (matMul Q0 (matMul P0 B0 R N K) N R K) (projCompl Q0 P0 B0 N R K) N K) N K := by
  let QPB := matMul Q0 (matMul P0 B0 R N K) N R K
  have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_zero_left B0 N K)
  have q2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_symm (matAdd_neg_cancel QPB N K)) (matEq_refl B0 N K)
  have q3 : Γ ⊢[PRAAx] _ := matAdd_assoc QPB (matNeg QPB N K) B0 N K
  have q4 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl QPB N K) (matAdd_comm (matNeg QPB N K) B0 N K)
  exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))

/-- Nonnegative integer `p`-adic valuation `(value p x).pos ∸ (value p x).neg` (exact on `p`-integral
nonzero `x`). -/
def natVal (p x : PTm n) : PTm n :=
  monus (value p x).pos (value p x).neg

@[simp] theorem subst_natVal {l : ℕ} (σ : Fin n → PTm l) (p x : PTm n) :
    Syn.subst σ (natVal p x) = natVal (Syn.subst σ p) (Syn.subst σ x) := by
  have hpv : Syn.subst σ (value p x).pos = (value (Syn.subst σ p) (Syn.subst σ x)).pos := by
    simpa only [ZT.subst] using congrArg ZT.pos (subst_value σ p x)
  have hnv : Syn.subst σ (value p x).neg = (value (Syn.subst σ p) (Syn.subst σ x)).neg := by
    simpa only [ZT.subst] using congrArg ZT.neg (subst_value σ p x)
  simp only [natVal, PTm.subst_monus, hpv, hnv]

private theorem natVal_congr {p p' x x' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] natVal p x ≐ natVal p' x' := by
  ipra_congr (natVal (var 0) (var 1) : PTm 2) with [hp, hx]

private theorem natVal_eq_value {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hint : Γ ⊢[PRAAx] integral p x) (hnz : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p x)) (value p x) := by
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p x) :=
    .impE (atLeast_zero_of_integral hp hint) hnz
  have hle : Γ ⊢[PRAAx] le (value p x).neg (value p x).pos :=
    le_congr (ipra_zero_add _) (ipra_add_zero _) hz
  have hsum := eq_add_of_le (Γ := Γ) hle
  apply ZT.derive
  have e := natEq hsum
  simp only [natVal, ZT.toZ, ZT.ofNat, Q.mk_add, Q.mk_zero, map_add, map_zero, _root_.sub_zero] at e ⊢
  linear_combination -e

private theorem le_natVal_of_atLeast {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (haInt : Γ ⊢[PRAAx] integral p a) (haNz : Γ ⊢[PRAAx] nonzero a)
    (hbInt : Γ ⊢[PRAAx] integral p b) (hbNz : Γ ⊢[PRAAx] nonzero b)
    (h : Γ ⊢[PRAAx] atLeast p (value p a) b) :
    Γ ⊢[PRAAx] le (natVal p a) (natVal p b) := by
  have hva := natVal_eq_value hp haInt haNz
  have hvb := natVal_eq_value hp hbInt hbNz
  have hz := zle_congr hva.eqSymm hvb.eqSymm (.impE h hbNz)
  exact le_of_zle_ofNat hz

private theorem atLeast_of_le_natVal {p a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (haInt : Γ ⊢[PRAAx] integral p a) (haNz : Γ ⊢[PRAAx] nonzero a)
    (hbInt : Γ ⊢[PRAAx] integral p b)
    (hle : Γ ⊢[PRAAx] le (natVal p a) (natVal p b)) :
    Γ ⊢[PRAAx] atLeast p (value p a) b := by
  refine .impI ?_
  have hva : (nonzero b :: Γ) ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p a)) (value p a) :=
    (natVal_eq_value hp haInt haNz).wk
  have hvb := natVal_eq_value hp.wk hbInt.wk Prf.hyp0
  exact zle_congr hva hvb (zle_ofNat hle.wk)

private def keepBody : PTm 2 :=
  let p := fstT (var 1)
  let S := fstT (sndT (var 1))
  let u0 := sndT (sndT (var 1))
  let s := cell S (var 0) (var 0)
  isLt zero (zabs (numeratorOf s)) * isLt (natVal p s) (natVal p u0)

private theorem keepBody_at (p S u0 i : PTm n) :
    Γ ⊢[PRAAx] inst2 keepBody i (pairT p (pairT S u0)) ≐
      isLt zero (zabs (numeratorOf (cell S i i))) * isLt (natVal p (cell S i i)) (natVal p u0) := by
  have hsnd : Γ ⊢[PRAAx] sndT (pairT p (pairT S u0)) ≐ pairT S u0 := snd_pair p (pairT S u0)
  have hS : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT S u0))) ≐ S := by
    have h1 : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT S u0))) ≐ fstT (pairT S u0) := by
      ipra_congr (fstT (var 0) : PTm 1) with [hsnd] using [subst_fstT]
    exact h1.eqTrans (fst_pair S u0)
  have hu0 : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT S u0))) ≐ u0 := by
    have h1 : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT S u0))) ≐ sndT (pairT S u0) := by
      ipra_congr (sndT (var 0) : PTm 1) with [hsnd] using [subst_sndT]
    exact h1.eqTrans (snd_pair S u0)
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT p (pairT S u0)] keepBody ≐ _
  simp only [keepBody, PTm.subst_mul, subst_isLt, subst_zabs, subst_numeratorOf,
    subst_natVal, subst_cell, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine congrMul (isLt_congr (.eqRefl zero) ?_) (isLt_congr ?_ ?_)
  · ipra_congr (zabs (numeratorOf (cell (var 0) (var 1) (var 1))) : PTm 2)
      with [hS, .eqRefl i] using [subst_zabs, subst_numeratorOf, subst_cell]
  · ipra_congr (natVal (var 0) (cell (var 1) (var 2) (var 2)) : PTm 3)
      with [fst_pair p (pairT S u0), hS, .eqRefl i] using [subst_natVal, subst_cell]
  · ipra_congr (natVal (var 0) (var 1) : PTm 2)
      with [fst_pair p (pairT S u0), hu0] using [subst_natVal]

/-- Number of retained elementary-divisor columns `j < minNat N K` with `cell S j j ≠ 0` and
`v_p(cell S j j) < v_p(u₀)` where `S = smithS p B' N K`. -/
def keepCount (p B' N K u0 : PTm n) : PTm n :=
  ap2 (sumF keepBody) (minNat N K) (pairT p (pairT (smithS p B' N K) u0))

ipra_subst keepCount [subst_ap2, subst_minNat, subst_pairT, subst_smithS]

/-- Retained elementary-divisor basis columns `V := subMat (smithLinv p B' N K) 0 0 N r`
for `B' = projCompl Q₀ P₀ B₀ N R K` and `r = keepCount p B' N K u₀`. -/
def retainedCols (p Q0 P0 B0 N R K u0 : PTm n) : PTm n :=
  let B' := projCompl Q0 P0 B0 N R K
  subMat (smithLinv p B' N K) zero zero N (keepCount p B' N K u0)

ipra_subst retainedCols [subst_projCompl, subst_subMat, subst_smithLinv, subst_keepCount,
  ConciseIPRA.PTm.subst_zero]

/-- Top `r` rows of `smithS p B' N K · smithRinv p B' N K`: coordinate block for `V` in `B₀`. -/
def retainedCoord (p Q0 P0 B0 N R K u0 : PTm n) : PTm n :=
  let B' := projCompl Q0 P0 B0 N R K
  subMat (matMul (smithS p B' N K) (smithRinv p B' N K) N K K) zero zero (keepCount p B' N K u0) K

ipra_subst retainedCoord [subst_projCompl, subst_subMat, subst_matMul, subst_smithS,
  subst_smithRinv, subst_keepCount, ConciseIPRA.PTm.subst_zero]

/-- Quotient `u₀⁻¹ · tail(B')` of the omitted elementary-divisor summand of `B'`. -/
def omittedQuot (p Q0 P0 B0 N R K u0 : PTm n) : PTm n :=
  let B' := projCompl Q0 P0 B0 N R K
  let r := keepCount p B' N K u0
  scaleMat (reciprocal u0)
    (matMul (subMat (smithLinv p B' N K) zero r N (monus N r))
      (subMat (matMul (smithS p B' N K) (smithRinv p B' N K) N K K) r zero (monus N r) K)
      N (monus N r) K) N K

ipra_subst omittedQuot [subst_projCompl, subst_keepCount, subst_scaleMat, subst_reciprocal,
  subst_matMul, subst_subMat, subst_smithLinv, subst_smithS, subst_smithRinv,
  PTm.subst_monus, ConciseIPRA.PTm.subst_zero]

/-- Retraction `(R + r) × N` satisfying `retractMat · hcatMat Q₀ V = I_{R+r}`. -/
def retractMat (p Q0 P0 B0 N R K u0 : PTm n) : PTm n :=
  let B' := projCompl Q0 P0 B0 N R K
  let r := keepCount p B' N K u0
  vcatMat P0
    (matMul (subMat (smithL p B' N K) zero zero r N)
      (matAdd (identityMat N) (matNeg (matMul Q0 P0 N R N) N N) N N) r N N)
    R r N

ipra_subst retractMat [subst_projCompl, subst_keepCount, subst_vcatMat, subst_matMul,
  subst_subMat, subst_smithL, subst_matAdd, subst_identityMat, subst_matNeg,
  ConciseIPRA.PTm.subst_zero]

private def edgeDiagBody : PTm 2 :=
  divide (fstT (var 1)) (cell (sndT (var 1)) (var 0) (var 0))

/-- Edge coefficient witness `K × r` mapping `B'` to `u₀ · V`: `subMat R 0 0 K r · diag(u₀ / S[j,j])`. -/
def edgeCoeffMat (p Q0 P0 B0 N R K u0 : PTm n) : PTm n :=
  let B' := projCompl Q0 P0 B0 N R K
  let r := keepCount p B' N K u0
  matMul (subMat (smithR p B' N K) zero zero K r)
    (diagMat r (sequence edgeDiagBody r (pairT u0 (smithS p B' N K)))) K r r

ipra_subst edgeCoeffMat [subst_projCompl, subst_keepCount, subst_matMul, subst_subMat,
  subst_smithR, subst_diagMat, subst_sequence, subst_pairT, subst_smithS,
  ConciseIPRA.PTm.subst_zero]

private theorem edgeDiagBody_at (u0 S r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (sequence edgeDiagBody r (pairT u0 S)) j ≐ divide u0 (cell S j j) := by
  have h : Γ ⊢[PRAAx] entry (sequence edgeDiagBody r (pairT u0 S)) j ≐
      divide (fstT (pairT u0 S)) (cell (sndT (pairT u0 S)) j j) := by
    simpa only [edgeDiagBody, inst2, subst_divide, subst_fstT, subst_cell, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      sequence_decode (x := pairT u0 S) edgeDiagBody hj
  have h1 : Γ ⊢[PRAAx] divide (fstT (pairT u0 S)) (cell (sndT (pairT u0 S)) j j) ≐
      divide u0 (cell S j j) :=
    divide_congr (fst_pair u0 S) (cell_congr (snd_pair u0 S) (.eqRefl j) (.eqRefl j))
  exact h.eqTrans h1

/-- Right-multiplying `U` (`P × N`) by a rectangular matrix `S` (`N × K`) whose off-diagonal
entries are zero yields `(U · S)[i, j] ~ U[i, j] * S[j, j]` for all `i < P` and `j < minNat N K`. -/
theorem matMul_rectDiag_right_at (U S P N K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i P) (hj : Γ ⊢[PRAAx] lt j (minNat N K))
    (hoff : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift K)) ⟶
        neg (var 1 ≐ var 0) ⟶
        rationalEq (cell (Syn.shift (Syn.shift S)) (var 1) (var 0)) scalarZero))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul U S P N K) i j) (multiply (cell U i j) (cell S j j)) := by
  have hjN : Γ ⊢[PRAAx] lt j N := lt_of_lt_of_le hj (minNat_le_left N K)
  have hjK : Γ ⊢[PRAAx] lt j K := lt_of_lt_of_le hj (minNat_le_right N K)
  have hit : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix U P N) (matrix S N K) i j) ≐
      embed (multiply (cell U i j) (cell S j j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix U P N) (matrix S N K) i j j
    have hU := matrix_lookup U P N i j hi hjN
    have hS := matrix_lookup S N K j j hjN hjK
    exact hbody.eqTrans ((qmul_congr hU hS).eqTrans (embed_multiply (cell U i j) (cell S j j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix U P N) (matrix S N K) i j)) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let U₁ := Syn.shift U; let S₁ := Syn.shift S; let P₁ := Syn.shift P
    let N₁ := Syn.shift N; let K₁ := Syn.shift K; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ j₁) :: lt k N₁ :: Γ.map Fm.shift
    have hj₁K : Δ ⊢[PRAAx] lt j₁ K₁ := by
      simpa only [Δ, j₁, K₁, Fm.shift, subst_lt, Syn.shift] using hjK.shift.wk.wk
    have hk₁N : Δ ⊢[PRAAx] lt k N₁ := Prf.hyp1
    have hS0 : Δ ⊢[PRAAx] rationalEq (cell S₁ k j₁) scalarZero := by
      have h1 : Δ ⊢[PRAAx] lt k N₁ ⟶ .all (lt (var 0) (Syn.shift K₁) ⟶
          neg (Syn.shift k ≐ var 0) ⟶
          rationalEq (cell (Syn.shift S₁) (Syn.shift k) (var 0)) scalarZero) := by
        simpa only [Δ, S₁, N₁, K₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_neg, Fm.subst_eq,
          subst_lt, RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero,
          Syn.subst_var, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
          Syn.inst_zero, Syn.subst_inst_shift, up_inst_zero, up_inst_one, up2_one,
          subst_succ_eq_shift] using hoff.shift.wk.wk.allE k
      have h2 : Δ ⊢[PRAAx] lt j₁ K₁ ⟶ neg (k ≐ j₁) ⟶ rationalEq (cell S₁ k j₁) scalarZero := by
        simpa only [Fm.subst_imp, subst_neg, Fm.subst_eq, subst_lt,
          RationalArgmin.subst_rationalEq, subst_cell, subst_scalarZero,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using (Prf.impE h1 hk₁N).allE j₁
      exact .impE (.impE h2 hj₁K) Prf.hyp0
    have hSemb : Δ ⊢[PRAAx] cell (matrix S₁ N₁ K₁) k j₁ ≐ qzero :=
      ((matrix_lookup S₁ N₁ K₁ k j₁ hk₁N hj₁K).eqTrans ((embed_eq_iff _ _).iffMpr hS0)).eqTrans embed_zero
    have hbody := scalar_body_at (Γ := Δ) (matrix U₁ P₁ N₁) (matrix S₁ N₁ K₁) i₁ j₁ k
    simpa only [Δ, U₁, S₁, P₁, N₁, K₁, i₁, j₁, k, Syn.shift,
      GaussianRationalMatrixFiniteSums.subst_scalarData,
      RationalRowSpanGaussianEmbedding.subst_matrix] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hSemb).eqTrans (qmul_zero_right _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix U P N) (matrix S N K) N i j ≐
      embed (multiply (cell U i j) (cell S j j)) :=
    qsum_single_term scalarBody N j (scalarData (matrix U P N) (matrix S N K) i j)
      (embed (multiply (cell U i j) (cell S j j))) hjN (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding U S P N K i j hi hjK).eqTrans hsum)

/-- If every entry of `X` (`M × K`) satisfies `atLeast p b` and `Y` (`K × N`) is `p`-integral,
then every entry of `matMul X Y M K N` satisfies `atLeast p b`. -/
theorem matMul_atLeast_left (p : PTm n) (b : ZT n) (X Y M K N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hX : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift K)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift b.pos), Syn.shift (Syn.shift b.neg)⟩
          (cell (Syn.shift (Syn.shift X)) (var 1) (var 0)))))
    (hY : Γ ⊢[PRAAx] integralRect p Y K N) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        atLeast (Syn.shift (Syn.shift p)) ⟨Syn.shift (Syn.shift b.pos), Syn.shift (Syn.shift b.neg)⟩
          (cell (Syn.shift (Syn.shift (matMul X Y M K N))) (var 1) (var 0)))) := by
  let s := ratio p b.neg b.pos
  have hsX : Γ ⊢[PRAAx] integralRect p (scaleMat s X M K) M K := by
    refine integralRect_intro p (scaleMat s X M K) M K ?_
    let p₂ := Syn.shift (Syn.shift p); let s₂ := Syn.shift (Syn.shift s)
    let X₂ := Syn.shift (Syn.shift X); let M₂ := Syn.shift (Syn.shift M); let K₂ := Syn.shift (Syn.shift K)
    let b₂ : ZT (n + 1 + 1) := ⟨Syn.shift (Syn.shift b.pos), Syn.shift (Syn.shift b.neg)⟩
    let Δ := lt (var 0) K₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hX₂ : Δ ⊢[PRAAx] atLeast p₂ b₂ (cell X₂ (var 1) (var 0)) := by
      have h1 : Δ ⊢[PRAAx] lt (var 1) M₂ ⟶ .all (lt (var 0) (Syn.shift K₂) ⟶
          atLeast (Syn.shift p₂) ⟨Syn.shift b₂.pos, Syn.shift b₂.neg⟩
            (cell (Syn.shift X₂) (Syn.shift (var 1)) (var 0))) := by
        simpa only [Δ, p₂, X₂, M₂, K₂, b₂, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_atLeast, ZT.subst, subst_cell, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
          up_inst_zero, up_inst_one, up2_one, subst_succ_eq_shift] using hX.shift.shift.wk.wk.allE (var 1)
      have h2 : Δ ⊢[PRAAx] lt (var 0) K₂ ⟶ atLeast p₂ b₂ (cell X₂ (var 1) (var 0)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_atLeast, ZT.subst, subst_cell, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift, b₂] using (Prf.impE h1 Prf.hyp1).allE (var 0)
      exact .impE h2 Prf.hyp0
    have hint := (scale_iff p₂ (cell X₂ (var 1) (var 0)) b₂ hp₂).iffMp hX₂
    have hsc : Δ ⊢[PRAAx] cell (scaleMat s₂ X₂ M₂ K₂) (var 1) (var 0) ≐
        multiply s₂ (cell X₂ (var 1) (var 0)) :=
      scaleMat_at s₂ X₂ M₂ K₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hint' : Δ ⊢[PRAAx] integral p₂ (cell (scaleMat s₂ X₂ M₂ K₂) (var 1) (var 0)) :=
      integral_congr (.eqRefl p₂) hsc.eqSymm
        (by simpa only [s₂, s, ZT.subst, b₂, p₂, Syn.shift, subst_ratio] using hint)
    simpa only [Δ, p₂, s₂, X₂, M₂, K₂, Syn.shift, subst_scaleMat] using hint'
  have hsMul : Γ ⊢[PRAAx] integralRect p (scaleMat s (matMul X Y M K N) M N) M N := by
    have hInt := integralRect_matMul p (scaleMat s X M K) Y M K N hp hsX hY
    exact integralRect_congr_matEq p _ (matMul (scaleMat s X M K) Y M K N) M N hp
      (wellFormedRect_scaleMat s (matMul X Y M K N) M N)
      (matEq_symm (scaleMat_mul_right s X Y M K N)) hInt
  refine .allI (.impI (.allI (.impI ?_)))
  let p₂ := Syn.shift (Syn.shift p); let s₂ := Syn.shift (Syn.shift s)
  let X₂ := Syn.shift (Syn.shift X); let Y₂ := Syn.shift (Syn.shift Y)
  let M₂ := Syn.shift (Syn.shift M); let K₂ := Syn.shift (Syn.shift K); let N₂ := Syn.shift (Syn.shift N)
  let b₂ : ZT (n + 1 + 1) := ⟨Syn.shift (Syn.shift b.pos), Syn.shift (Syn.shift b.neg)⟩
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hsMul₂ : Δ ⊢[PRAAx] integralRect p₂ (scaleMat s₂ (matMul X₂ Y₂ M₂ K₂ N₂) M₂ N₂) M₂ N₂ := by
    simpa only [Δ, p₂, s₂, X₂, Y₂, M₂, K₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, subst_scaleMat, subst_matMul, Syn.shift] using hsMul.shift.shift.wk.wk
  have hcell := integralRect_at hsMul₂ Prf.hyp1 Prf.hyp0
  have hsc : Δ ⊢[PRAAx] _ := scaleMat_at s₂ (matMul X₂ Y₂ M₂ K₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hint : Δ ⊢[PRAAx] integral p₂ (multiply s₂ (cell (matMul X₂ Y₂ M₂ K₂ N₂) (var 1) (var 0))) :=
    integral_congr (.eqRefl p₂) hsc hcell
  have res := (scale_iff p₂ (cell (matMul X₂ Y₂ M₂ K₂ N₂) (var 1) (var 0)) b₂ hp₂).iffMpr
    (by simpa only [s₂, s, ZT.subst, b₂, p₂, Syn.shift, subst_ratio] using hint)
  have hmEq : Syn.shift (Syn.shift (matMul X Y M K N)) = matMul X₂ Y₂ M₂ K₂ N₂ := by
    simp only [X₂, Y₂, M₂, K₂, N₂, Syn.shift, subst_matMul]
  simpa only [Δ, p₂, M₂, N₂, hmEq, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
    subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using res

private theorem local_smith_off_diag_all (p B' N K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB' : Γ ⊢[PRAAx] integralRect p B' N K) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift K)) ⟶ neg (var 1 ≐ var 0) ⟶
        rationalEq (cell (Syn.shift (Syn.shift (smithS p B' N K))) (var 1) (var 0)) scalarZero)) := by
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let p₂ := Syn.shift (Syn.shift p); let B'₂ := Syn.shift (Syn.shift B')
  let N₂ := Syn.shift (Syn.shift N); let K₂ := Syn.shift (Syn.shift K)
  let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: lt (var 0) K₂ ::
    lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk.wk
  have hB'₂ : Δ ⊢[PRAAx] integralRect p₂ B'₂ N₂ K₂ := by
    simpa only [Δ, p₂, B'₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hB'.shift.shift.wk.wk.wk
  have hiN : Δ ⊢[PRAAx] lt (var 1) N₂ := Prf.hyp1.wk
  have res := local_smith_off_diag_zero p₂ B'₂ N₂ K₂ (var 1) (var 0) hp₂ hB'₂ hiN Prf.hyp1 Prf.hyp0
  have hSEq : Syn.shift (Syn.shift (smithS p B' N K)) = smithS p₂ B'₂ N₂ K₂ := by
    simp only [p₂, B'₂, N₂, K₂, Syn.shift, subst_smithS]
  simpa only [Δ, hSEq, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
    subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using res

private theorem keepCount_props (p B' N K u0 : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] nonzero u0)
    (huInt : Γ ⊢[PRAAx] integral p u0) (hB'Int : Γ ⊢[PRAAx] integralRect p B' N K) :
    let S := smithS p B' N K
    let r := keepCount p B' N K u0
    Γ ⊢[PRAAx] le r (minNat N K) ⋏
      .all (lt (var 0) (Syn.shift r) ⟶
        nonzero (cell (Syn.shift S) (var 0) (var 0)) ⋏
          lt (natVal (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0)))
            (natVal (Syn.shift p) (Syn.shift u0))) ⋏
      .all (lt (var 0) (Syn.shift (minNat N K)) ⟶
        le (Syn.shift r) (var 0) ⟶
        atLeast (Syn.shift p) (value (Syn.shift p) (Syn.shift u0))
          (cell (Syn.shift S) (var 0) (var 0))) := by
  intro S r
  have hSInt : Γ ⊢[PRAAx] integralRect p S N K := local_smith_integral p B' N K hp hB'Int
  have hKeepProp : Γ ⊢[PRAAx] le r (minNat N K) ⋏
      .all (lt (var 0) (Syn.shift r) ⟶
        inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐ one) ⋏
      .all (lt (var 0) (Syn.shift (minNat N K)) ⟶
        le (Syn.shift r) (var 0) ⟶
        inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐ zero) := by
    refine antitone_bool_sum_prefix keepBody (minNat N K) (pairT p (pairT S u0)) ?_ ?_
    · refine .allI (.impI ?_)
      let p₁ := Syn.shift p; let S₁ := Syn.shift S; let u0₁ := Syn.shift u0
      let Δ := lt (var 0) (Syn.shift (minNat N K)) :: Γ.map Fm.shift
      have hk : Δ ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₁ (pairT S₁ u0₁)) ≐
          isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
            isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) :=
        keepBody_at p₁ S₁ u0₁ (var 0 : PTm (n + 1))
      have hk' : Δ ⊢[PRAAx] inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐
          isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
            isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) := by
        simpa only [Δ, p₁, S₁, u0₁, Syn.shift, subst_pairT] using hk
      refine .orE (isLt_cases zero (zabs (numeratorOf (cell S₁ (var 0) (var 0))))) ?_ ?_
      · have hk'' : ((isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) ≐ zero) :: Δ) ⊢[PRAAx]
            inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐
              isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
                isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) := hk'.wk
        exact .orI₁ (hk''.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))
      · refine .orE (isLt_cases (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁)) ?_ ?_
        · have hk'' : ((isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) ≐ zero) ::
              (isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) ≐ one) :: Δ) ⊢[PRAAx]
              inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐
                isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
                  isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) := hk'.wk.wk
          exact .orI₁ (hk''.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)))
        · have hk'' : ((isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) ≐ one) ::
              (isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) ≐ one) :: Δ) ⊢[PRAAx]
              inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐
                isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
                  isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) := hk'.wk.wk
          exact .orI₂ (hk''.eqTrans ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one)))
    · refine .allI (.impI (.allI (.impI (.impI ?_))))
      let p₂ := Syn.shift (Syn.shift p); let B'₂ := Syn.shift (Syn.shift B')
      let N₂ := Syn.shift (Syn.shift N); let K₂ := Syn.shift (Syn.shift K); let u0₂ := Syn.shift (Syn.shift u0)
      let S₂ := smithS p₂ B'₂ N₂ K₂
      let Δ := le (var 1) (var 0) :: lt (var 0) (minNat N₂ K₂) ::
        lt (var 1) (minNat N₂ K₂) :: Γ.map (Fm.shift ∘ Fm.shift)
      have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
        simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.shift.wk.wk.wk
      have hB'₂ : Δ ⊢[PRAAx] integralRect p₂ B'₂ N₂ K₂ := by
        simpa only [Δ, p₂, B'₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply,
          subst_integralRect, Syn.shift] using hB'Int.shift.shift.wk.wk.wk
      have hiMin : Δ ⊢[PRAAx] lt (var 1) (minNat N₂ K₂) := Prf.hyp1.wk
      have hjMin : Δ ⊢[PRAAx] lt (var 0) (minNat N₂ K₂) := Prf.hyp1
      have hiN : Δ ⊢[PRAAx] lt (var 1) N₂ := lt_of_lt_of_le hiMin (minNat_le_left N₂ K₂)
      have hiK : Δ ⊢[PRAAx] lt (var 1) K₂ := lt_of_lt_of_le hiMin (minNat_le_right N₂ K₂)
      have hjN : Δ ⊢[PRAAx] lt (var 0) N₂ := lt_of_lt_of_le hjMin (minNat_le_left N₂ K₂)
      have hjK : Δ ⊢[PRAAx] lt (var 0) K₂ := lt_of_lt_of_le hjMin (minNat_le_right N₂ K₂)
      have hS₂Int := local_smith_integral p₂ B'₂ N₂ K₂ hp₂ hB'₂
      have hkj_eq : Δ ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₂ (pairT S₂ u0₂)) ≐
          isLt zero (zabs (numeratorOf (cell S₂ (var 0) (var 0)))) *
            isLt (natVal p₂ (cell S₂ (var 0) (var 0))) (natVal p₂ u0₂) :=
        keepBody_at p₂ S₂ u0₂ (var 0 : PTm (n + 2))
      have hki_eq : Δ ⊢[PRAAx] inst2 keepBody (var 1) (pairT p₂ (pairT S₂ u0₂)) ≐
          isLt zero (zabs (numeratorOf (cell S₂ (var 1) (var 1)))) *
            isLt (natVal p₂ (cell S₂ (var 1) (var 1))) (natVal p₂ u0₂) :=
        keepBody_at p₂ S₂ u0₂ (var 1 : PTm (n + 2))
      have hMain : Δ ⊢[PRAAx] le (inst2 keepBody (var 0) (pairT p₂ (pairT S₂ u0₂)))
          (inst2 keepBody (var 1) (pairT p₂ (pairT S₂ u0₂))) := by
        refine .orE (lt_or_le zero (zabs (numeratorOf (cell S₂ (var 0) (var 0))))) ?_ ?_
        · let Δnz := lt zero (zabs (numeratorOf (cell S₂ (var 0) (var 0)))) :: Δ
          have hnzj : Δnz ⊢[PRAAx] nonzero (cell S₂ (var 0) (var 0)) := Prf.hyp0
          refine .orE (lt_or_le (natVal p₂ (cell S₂ (var 0) (var 0))) (natVal p₂ u0₂)) ?_ ?_
          · let Δlt := lt (natVal p₂ (cell S₂ (var 0) (var 0))) (natVal p₂ u0₂) :: Δnz
            have hdiv : Δlt ⊢[PRAAx] _ := local_smith_diag_div p₂ B'₂ N₂ K₂ (var 1) (var 0)
              (hp₂.wk.wk : Δlt ⊢[PRAAx] _) (hB'₂.wk.wk : Δlt ⊢[PRAAx] _)
              (hiMin.wk.wk : Δlt ⊢[PRAAx] _) (hjMin.wk.wk : Δlt ⊢[PRAAx] _)
              ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δlt ⊢[PRAAx] _)
            have hnzi : Δlt ⊢[PRAAx] nonzero (cell S₂ (var 1) (var 1)) := by
              refine .orE (nonzero_or_rationalEq_zero (cell S₂ (var 1) (var 1))) Prf.hyp0 ?_
              have hsz := Prf.impE hdiv.andE₂.wk Prf.hyp0
              exact .botE _ (not_nonzero_of_rationalEq_zero hsz hnzj.wk.wk)
            have hS₂Int' : Δlt ⊢[PRAAx] integralRect p₂ S₂ N₂ K₂ := hS₂Int.wk.wk
            have hSiInt : Δlt ⊢[PRAAx] integral p₂ (cell S₂ (var 1) (var 1)) :=
              integralRect_at hS₂Int' hiN.wk.wk hiK.wk.wk
            have hSjInt : Δlt ⊢[PRAAx] integral p₂ (cell S₂ (var 0) (var 0)) :=
              integralRect_at hS₂Int' hjN.wk.wk hjK.wk.wk
            have hnatLe := le_natVal_of_atLeast hp₂.wk.wk hSiInt hnzi hSjInt hnzj.wk hdiv.andE₁
            have hnati : Δlt ⊢[PRAAx] lt (natVal p₂ (cell S₂ (var 1) (var 1))) (natVal p₂ u0₂) :=
              lt_of_le_of_lt hnatLe Prf.hyp0
            have hnzj_lt : Δlt ⊢[PRAAx] lt zero (zabs (numeratorOf (cell S₂ (var 0) (var 0)))) :=
              hnzj.wk
            have hnzi_lt : Δlt ⊢[PRAAx] lt zero (zabs (numeratorOf (cell S₂ (var 1) (var 1)))) :=
              hnzi
            have hkj1 : Δlt ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₂ (pairT S₂ u0₂)) ≐ one :=
              hkj_eq.wk.wk.eqTrans ((congrMul (isLt_of_lt hnzj_lt) (isLt_of_lt Prf.hyp0)).eqTrans (one_mul one))
            have hki1 : Δlt ⊢[PRAAx] inst2 keepBody (var 1) (pairT p₂ (pairT S₂ u0₂)) ≐ one :=
              hki_eq.wk.wk.eqTrans ((congrMul (isLt_of_lt hnzi_lt) (isLt_of_lt hnati)).eqTrans (one_mul one))
            exact le_congr hkj1.eqSymm hki1.eqSymm (le_refl one)
          · have hltz : (le (natVal p₂ u0₂) (natVal p₂ (cell S₂ (var 0) (var 0))) :: Δnz) ⊢[PRAAx]
                isLt (natVal p₂ (cell S₂ (var 0) (var 0))) (natVal p₂ u0₂) ≐ zero :=
              isLt_of_le Prf.hyp0
            have hkz := hkj_eq.wk.wk.eqTrans ((congrMul (.eqRefl _) hltz).eqTrans (mul_zero _))
            exact le_congr hkz.eqSymm (.eqRefl _) (zero_le _)
        · have hkz := hkj_eq.wk.eqTrans ((congrMul (isLt_of_le Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _))
          exact le_congr hkz.eqSymm (.eqRefl _) (zero_le _)
      have hS₂Eq : Syn.shift (Syn.shift S) = S₂ := by
        simp only [S, S₂, p₂, B'₂, N₂, K₂, Syn.shift, subst_smithS]
      have hmin₂Eq : Syn.shift (Syn.shift (minNat N K)) = minNat N₂ K₂ := by
        simp only [N₂, K₂, Syn.shift, subst_minNat]
      have hp₂Eq : Syn.shift (Syn.shift (pairT p (pairT S u0))) = pairT p₂ (pairT S₂ u0₂) := by
        rw [← hS₂Eq]
        simp only [p₂, u0₂, Syn.shift, subst_pairT]
      simpa only [Δ, hmin₂Eq, hp₂Eq, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
        subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using hMain
  have hr : Γ ⊢[PRAAx] le r (minNat N K) := hKeepProp.andE₁
  have hKeepLt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0)) ⋏
        lt (natVal (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0)))
          (natVal (Syn.shift p) (Syn.shift u0))) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let S₁ := Syn.shift S; let u0₁ := Syn.shift u0
    let Δ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
    have hk : Δ ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₁ (pairT S₁ u0₁)) ≐
        isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
          isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) :=
      keepBody_at p₁ S₁ u0₁ (var 0 : PTm (n + 1))
    have hallE : Δ ⊢[PRAAx] lt (var 0) (Syn.shift r) ⟶
        inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐ one := by
      simpa only [Δ, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_inst2, subst_one,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
        hKeepProp.andE₂.andE₁.shift.wk.allE (var 0)
    have hkeq1 : Δ ⊢[PRAAx] isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
        isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) ≐ one := by
      have h1 := Prf.impE hallE Prf.hyp0
      have h1' : Δ ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₁ (pairT S₁ u0₁)) ≐ one := by
        simpa only [p₁, S₁, u0₁, Syn.shift, subst_pairT] using h1
      exact hk.eqSymm.eqTrans h1'
    have hnzj : Δ ⊢[PRAAx] nonzero (cell S₁ (var 0) (var 0)) := by
      refine .orE (lt_or_le zero (zabs (numeratorOf (cell S₁ (var 0) (var 0))))) Prf.hyp0 ?_
      have h01 := ((zero_mul _).eqSymm.eqTrans (congrMul (isLt_of_le Prf.hyp0).eqSymm (.eqRefl _))).eqTrans hkeq1.wk
      exact .botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) h01.eqSymm (le_refl one)))
    have hltj : Δ ⊢[PRAAx] lt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) := by
      refine .orE (lt_or_le (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁)) Prf.hyp0 ?_
      have h01 := ((mul_zero _).eqSymm.eqTrans (congrMul (.eqRefl _) (isLt_of_le Prf.hyp0).eqSymm)).eqTrans hkeq1.wk
      exact .botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) h01.eqSymm (le_refl one)))
    exact .andI hnzj hltj
  have hKeepGe : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (minNat N K)) ⟶
      le (Syn.shift r) (var 0) ⟶
      atLeast (Syn.shift p) (value (Syn.shift p) (Syn.shift u0))
        (cell (Syn.shift S) (var 0) (var 0))) := by
    refine .allI (.impI (.impI ?_))
    let p₁ := Syn.shift p; let S₁ := Syn.shift S; let u0₁ := Syn.shift u0
    let N₁ := Syn.shift N; let K₁ := Syn.shift K
    let Δ := le (Syn.shift r) (var 0) :: lt (var 0) (Syn.shift (minNat N K)) :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
    have hu0₁Int : Δ ⊢[PRAAx] integral p₁ u0₁ := by
      simpa only [Δ, p₁, u0₁, Fm.shift, subst_integral, Syn.shift] using huInt.shift.wk.wk
    have hu0₁Nz : Δ ⊢[PRAAx] nonzero u0₁ := by
      simpa only [Δ, u0₁, Fm.shift, subst_nonzero, Syn.shift] using hu.shift.wk.wk
    have hminEq : Syn.shift (minNat N K) = minNat N₁ K₁ := by
      simp only [N₁, K₁, Syn.shift, subst_minNat]
    have hltMin : Δ ⊢[PRAAx] lt (var 0) (minNat N₁ K₁) := by
      rw [← hminEq]
      exact Prf.hyp1
    have hS₁Int : Δ ⊢[PRAAx] integralRect p₁ S₁ N₁ K₁ := by
      simpa only [Δ, p₁, S₁, N₁, K₁, Fm.shift, subst_integralRect, Syn.shift] using hSInt.shift.wk.wk
    have hScellInt : Δ ⊢[PRAAx] integral p₁ (cell S₁ (var 0) (var 0)) :=
      integralRect_at hS₁Int (lt_of_lt_of_le hltMin (minNat_le_left N₁ K₁))
        (lt_of_lt_of_le hltMin (minNat_le_right N₁ K₁))
    refine .orE (nonzero_or_rationalEq_zero (cell S₁ (var 0) (var 0))) ?_
      (atLeast_of_rationalEq_zero p₁ (cell S₁ (var 0) (var 0)) (value p₁ u0₁) Prf.hyp0)
    let Δnz := nonzero (cell S₁ (var 0) (var 0)) :: Δ
    have hk : Δnz ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₁ (pairT S₁ u0₁)) ≐
        isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
          isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) :=
      keepBody_at p₁ S₁ u0₁ (var 0 : PTm (n + 1))
    have hallE : Δnz ⊢[PRAAx] lt (var 0) (Syn.shift (minNat N K)) ⟶ le (Syn.shift r) (var 0) ⟶
        inst2 keepBody (var 0) (Syn.shift (pairT p (pairT S u0))) ≐ zero := by
      simpa only [Δnz, Δ, Fm.shift, List.map_cons, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le,
        subst_inst2, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
        subst_succ_eq_shift] using hKeepProp.andE₂.andE₂.shift.wk.wk.wk.allE (var 0)
    have hkeq0 : Δnz ⊢[PRAAx] isLt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) *
        isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) ≐ zero := by
      have h1 := Prf.impE (Prf.impE hallE Prf.hyp1.wk) Prf.hyp0.wk
      have h1' : Δnz ⊢[PRAAx] inst2 keepBody (var 0) (pairT p₁ (pairT S₁ u0₁)) ≐ zero := by
        simpa only [p₁, S₁, u0₁, Syn.shift, subst_pairT] using h1
      exact hk.eqSymm.eqTrans h1'
    have hnz_lt : Δnz ⊢[PRAAx] lt zero (zabs (numeratorOf (cell S₁ (var 0) (var 0)))) := Prf.hyp0
    have h2eq0 : Δnz ⊢[PRAAx] isLt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) ≐ zero :=
      (((one_mul _).eqSymm.eqTrans (congrMul (isLt_of_lt hnz_lt).eqSymm (.eqRefl _))).eqTrans hkeq0)
    have hle : Δnz ⊢[PRAAx] le (natVal p₁ u0₁) (natVal p₁ (cell S₁ (var 0) (var 0))) := by
      refine .orE (lt_or_le (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁)) ?_ Prf.hyp0
      have h10 := (isLt_of_lt Prf.hyp0).eqSymm.eqTrans h2eq0.wk
      exact .botE _ (lt_irrefl zero Fm.bot (le_congr (.eqRefl one) h10 (le_refl one)))
    exact atLeast_of_le_natVal hp₁.wk hu0₁Int.wk hu0₁Nz.wk hScellInt.wk hle
  exact .andI hr (.andI hKeepLt hKeepGe)

private theorem retract_smith_E_integral (p B' N K u0 r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] nonzero u0)
    (hB'Int : Γ ⊢[PRAAx] integralRect p B' N K) (hrN : Γ ⊢[PRAAx] le r N)
    (hKeepGe : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (minNat N K)) ⟶
      le (Syn.shift r) (var 0) ⟶
      atLeast (Syn.shift p) (value (Syn.shift p) (Syn.shift u0))
        (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (reciprocal u0)
        (matMul (subMat (smithLinv p B' N K) zero r N (monus N r))
          (subMat (matMul (smithS p B' N K) (smithRinv p B' N K) N K K) r zero (monus N r) K)
          N (monus N r) K) N K) N K := by
  let S := smithS p B' N K
  let Linv := smithLinv p B' N K
  let Rinv := smithRinv p B' N K
  let Sbot := subMat S r zero (monus N r) K
  let LinvR := subMat Linv zero r N (monus N r)
  let E := scaleMat (reciprocal u0)
    (matMul LinvR (subMat (matMul S Rinv N K K) r zero (monus N r) K) N (monus N r) K) N K
  have hLinvInt : Γ ⊢[PRAAx] integralRect p Linv N N :=
    (local_smith_unimodular_left p B' N K hp hB'Int).andE₂.andE₁
  have hRinvInt : Γ ⊢[PRAAx] integralRect p Rinv K K :=
    (local_smith_unimodular_right p B' N K hp hB'Int).andE₂.andE₁
  have hSbotScaledInt : Γ ⊢[PRAAx] integralRect p (scaleMat (reciprocal u0) Sbot (monus N r) K)
      (monus N r) K := by
    refine integralRect_intro p _ (monus N r) K ?_
    let p₂ := Syn.shift (Syn.shift p); let u0₂ := Syn.shift (Syn.shift u0)
    let S₂ := Syn.shift (Syn.shift S); let B'₂ := Syn.shift (Syn.shift B')
    let N₂ := Syn.shift (Syn.shift N); let K₂ := Syn.shift (Syn.shift K)
    let r₂ := Syn.shift (Syn.shift r)
    let Sbot₂ := subMat S₂ r₂ zero (monus N₂ r₂) K₂
    let Δ := lt (var 0) K₂ :: lt (var 1) (monus N₂ r₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hu0₂Nz : Δ ⊢[PRAAx] nonzero u0₂ := by
      simpa only [Δ, u0₂, Fm.shift, List.map_map, Function.comp_apply, subst_nonzero, Syn.shift] using
        hu.shift.shift.wk.wk
    have hB'₂ : Δ ⊢[PRAAx] integralRect p₂ B'₂ N₂ K₂ := by
      simpa only [Δ, p₂, B'₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hB'Int.shift.shift.wk.wk
    have hr₂N : Δ ⊢[PRAAx] le r₂ N₂ := by
      simpa only [Δ, r₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
        hrN.shift.shift.wk.wk
    have hri_lt_N : Δ ⊢[PRAAx] lt (r₂ + var 1) N₂ :=
      lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1)
        (le_congr (.eqRefl _) (eq_add_of_le hr₂N).eqSymm (le_refl _))
    have hatS : Δ ⊢[PRAAx] atLeast p₂ (value p₂ u0₂) (cell S₂ (r₂ + var 1) (var 0)) := by
      refine .orE (eq_or_ne (r₂ + var 1) (var 0)) ?_ ?_
      · let Δd := ((r₂ + var 1) ≐ var 0) :: Δ
        have hltMin : Δd ⊢[PRAAx] lt (r₂ + var 1) (minNat N₂ K₂) := by
          refine .orE (minNat_eq_or N₂ K₂) ?_ ?_
          · exact lt_congr (.eqRefl _) Prf.hyp0.eqSymm hri_lt_N.wk.wk
          · exact lt_congr (.eqRefl _) Prf.hyp0.eqSymm
              (lt_congr Prf.hyp0.wk.eqSymm (.eqRefl K₂) (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) K₂).wk.wk)
        have hallE : Δd ⊢[PRAAx] lt (r₂ + var 1) (minNat N₂ K₂) ⟶
            le r₂ (r₂ + var 1) ⟶
            atLeast p₂ (value p₂ u0₂) (cell S₂ (r₂ + var 1) (r₂ + var 1)) := by
          simpa only [Δd, Δ, p₂, S₂, u0₂, r₂, N₂, K₂, Fm.shift, List.map_cons, List.map_map,
            Function.comp_apply, Fm.subst_imp, subst_lt, subst_le, subst_atLeast, subst_cell,
            subst_value, subst_minNat, Syn.subst_var, Syn.inst_zero,
            Syn.subst_inst_shift, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift,
            subst_succ_eq_shift] using hKeepGe.shift.shift.wk.wk.wk.allE (r₂ + var 1)
        have hAt := Prf.impE (Prf.impE hallE hltMin) (ipra_le_add_right r₂ (var 1))
        exact floor_of_equal p₂ _ _ (value p₂ u0₂) hp₂.wk
          (rationalEq_of_eq (cell_congr (.eqRefl S₂) (.eqRefl _) Prf.hyp0.eqSymm)) hAt
      · have hS₂Eq : S₂ = smithS p₂ B'₂ N₂ K₂ := by
          simp only [S₂, S, p₂, B'₂, N₂, K₂, Syn.shift, subst_smithS]
        have hoff := local_smith_off_diag_zero p₂ B'₂ N₂ K₂ (r₂ + var 1) (var 0)
          hp₂.wk hB'₂.wk hri_lt_N.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) K₂).wk Prf.hyp0
        rw [← hS₂Eq] at hoff
        exact atLeast_of_rationalEq_zero p₂ _ (value p₂ u0₂) hoff
    have hdiv := integral_divide_of_le hp₂ hu0₂Nz
      (floor_of_equal p₂ _ _ (value p₂ u0₂) hp₂
        (rationalEq_of_eq (cell_congr (.eqRefl S₂) (.eqRefl (r₂ + var 1)) (ipra_zero_add (var 0))))
        hatS)
    have hsub : Δ ⊢[PRAAx] _ := subMat_at S₂ r₂ zero (monus N₂ r₂) K₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hsc : Δ ⊢[PRAAx] _ := scaleMat_at (reciprocal u0₂) Sbot₂ (monus N₂ r₂) K₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hcell : Δ ⊢[PRAAx] cell (scaleMat (reciprocal u0₂) Sbot₂ (monus N₂ r₂) K₂) (var 1) (var 0) ≐
        divide (cell S₂ (r₂ + var 1) (zero + var 0)) u0₂ :=
      hsc.eqTrans ((multiply_congr (.eqRefl _) hsub).eqTrans (multiply_commutative _ _))
    have hint := integral_congr (.eqRefl p₂) hcell.eqSymm hdiv
    have hMonEq : Syn.shift (Syn.shift (monus N r)) = monus N₂ r₂ := by
      simp only [N₂, r₂, Syn.shift, PTm.subst_monus]
    have hScEq : Syn.shift (Syn.shift (scaleMat (reciprocal u0) Sbot (monus N r) K)) =
        scaleMat (reciprocal u0₂) Sbot₂ (monus N₂ r₂) K₂ := by
      simp only [Sbot, Sbot₂, u0₂, S₂, r₂, N₂, K₂, Syn.shift, subst_scaleMat,
        subst_reciprocal, subst_subMat, PTm.subst_monus, ConciseIPRA.PTm.subst_zero]
    simpa only [Δ, p₂, K₂, hMonEq, hScEq] using hint
  have hLinvRInt : Γ ⊢[PRAAx] integralRect p LinvR N (monus N r) :=
    integralRect_subMat p Linv zero r N (monus N r) N N
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl N) (le_refl N))
      (le_congr (eq_add_of_le hrN) (.eqRefl N) (le_refl N)) hLinvInt
  have hEeq : Γ ⊢[PRAAx] matEq E
      (matMul LinvR (matMul (scaleMat (reciprocal u0) Sbot (monus N r) K) Rinv (monus N r) K K)
        N (monus N r) K) N K := by
    have hmS := matMul_subMat_rows S Rinv r (monus N r) N K K
      (le_congr (eq_add_of_le hrN) (.eqRefl N) (le_refl N))
    have h1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (reciprocal u0))
      (matMul_congr_right LinvR N (monus N r) K (matEq_symm hmS))
    have h2 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_left (reciprocal u0) LinvR
      (matMul Sbot Rinv (monus N r) K K) N (monus N r) K)
    have h3 : Γ ⊢[PRAAx] _ := matMul_congr_right LinvR N (monus N r) K
      (matEq_symm (scaleMat_mul_right (reciprocal u0) Sbot Rinv (monus N r) K K))
    exact matEq_trans h1 (matEq_trans h2 h3)
  exact integralRect_congr_matEq p E _ N K hp (wellFormedRect_scaleMat _ _ N K) hEeq
    (integralRect_matMul p LinvR _ N (monus N r) K hp hLinvRInt
      (integralRect_matMul p (scaleMat (reciprocal u0) Sbot (monus N r) K) Rinv (monus N r) K K
        hp hSbotScaledInt hRinvInt))

private theorem retract_smith_edge_integral (p B' N K u0 r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (huInt : Γ ⊢[PRAAx] integral p u0)
    (hB'Int : Γ ⊢[PRAAx] integralRect p B' N K) (hrN : Γ ⊢[PRAAx] le r N)
    (hrK : Γ ⊢[PRAAx] le r K)
    (hKeepLt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      nonzero (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)) ⋏
        lt (natVal (Syn.shift p) (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)))
          (natVal (Syn.shift p) (Syn.shift u0)))) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (subMat (smithR p B' N K) zero zero K r)
        (diagMat r (sequence edgeDiagBody r (pairT u0 (smithS p B' N K)))) K r r) K r := by
  let S := smithS p B' N K
  let Rmat := smithR p B' N K
  have hSInt : Γ ⊢[PRAAx] integralRect p S N K := local_smith_integral p B' N K hp hB'Int
  have hRInt : Γ ⊢[PRAAx] integralRect p Rmat K K :=
    (local_smith_unimodular_right p B' N K hp hB'Int).andE₁
  refine integralRect_matMul p (subMat Rmat zero zero K r)
    (diagMat r (sequence edgeDiagBody r (pairT u0 S))) K r r hp
    (integralRect_subMat_zero p Rmat K r K K (le_refl K) hrK hRInt)
    (integralRect_diagMat p r (sequence edgeDiagBody r (pairT u0 S)) hp ?_)
  refine .allI (.impI ?_)
  let p₁ := Syn.shift p; let S₁ := Syn.shift S; let u0₁ := Syn.shift u0
  let r₁ := Syn.shift r; let N₁ := Syn.shift N; let K₁ := Syn.shift K
  let Δ := lt (var 0) r₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hu0₁Int : Δ ⊢[PRAAx] integral p₁ u0₁ := by
    simpa only [Δ, p₁, u0₁, Fm.shift, subst_integral, Syn.shift] using huInt.shift.wk
  have hr₁N : Δ ⊢[PRAAx] le r₁ N₁ := by
    simpa only [Δ, r₁, N₁, Fm.shift, subst_le, Syn.shift] using hrN.shift.wk
  have hr₁K : Δ ⊢[PRAAx] le r₁ K₁ := by
    simpa only [Δ, r₁, K₁, Fm.shift, subst_le, Syn.shift] using hrK.shift.wk
  have hS₁Int : Δ ⊢[PRAAx] integralRect p₁ S₁ N₁ K₁ := by
    simpa only [Δ, p₁, S₁, N₁, K₁, Fm.shift, subst_integralRect, Syn.shift] using hSInt.shift.wk
  have hScellInt := integralRect_at hS₁Int (lt_of_lt_of_le Prf.hyp0 hr₁N)
    (lt_of_lt_of_le Prf.hyp0 hr₁K)
  have hallE : Δ ⊢[PRAAx] lt (var 0) r₁ ⟶
      nonzero (cell S₁ (var 0) (var 0)) ⋏
        lt (natVal p₁ (cell S₁ (var 0) (var 0))) (natVal p₁ u0₁) := by
    simpa only [Δ, p₁, S₁, u0₁, r₁, Fm.subst_imp, Fm.subst_and, subst_lt, subst_nonzero,
      subst_cell, subst_natVal, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
      hKeepLt.shift.wk.allE (var 0)
  have hkp := Prf.impE hallE Prf.hyp0
  have hat := atLeast_of_le_natVal hp₁ hScellInt hkp.andE₁ hu0₁Int (le_of_lt hkp.andE₂)
  have hdiv := integral_divide_of_le hp₁ hkp.andE₁ hat
  have hseq : Δ ⊢[PRAAx] _ := edgeDiagBody_at u0₁ S₁ r₁ (var 0 : PTm (n + 1)) Prf.hyp0
  have hSeqEq : Syn.shift (sequence edgeDiagBody r (pairT u0 S)) =
      sequence edgeDiagBody r₁ (pairT u0₁ S₁) := by
    simp only [r₁, u0₁, S₁, Syn.shift, subst_sequence, subst_pairT]
  simpa only [Δ, p₁, hSeqEq] using integral_congr (.eqRefl p₁) hseq.eqSymm hdiv

private theorem matEq_vcat_hcat_id_blockDiag (R r : PTm n) :
    Γ ⊢[PRAAx] matEq
      (vcatMat (hcatMat (identityMat R) (zeroMat R r) R R r)
        (hcatMat (zeroMat r R) (identityMat r) r R r) R r (R + r))
      (blockDiagMat (identityMat R) (identityMat r) R r) (R + r) (R + r) := by
  refine matEq_intro _ _ (R + r) (R + r) ?_
  let R₂ := Syn.shift (Syn.shift R); let r₂ := Syn.shift (Syn.shift r)
  let Δ := lt (var 0) (R₂ + r₂) :: lt (var 1) (R₂ + r₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have add_monus_lt : ∀ {q : PTm (n + 2)} {a b : PTm (n + 2)} {Γ' : List (Fm PTm (n + 2))},
      (Γ' ⊢[PRAAx] le a b) → (Γ' ⊢[PRAAx] lt b (a + q)) →
      (Γ' ⊢[PRAAx] lt (PTm.monus b a) q) := by
    intro q a b Γ' hle hlt
    refine .orE (lt_or_le (PTm.monus b a) q) Prf.hyp0 ?_
    have h1 : (le q (PTm.monus b a) :: Γ') ⊢[PRAAx] le (a + q) (a + PTm.monus b a) :=
      add_le_add_left a Prf.hyp0
    have h2 : (le q (PTm.monus b a) :: Γ') ⊢[PRAAx] le (a + q) b :=
      le_congr (.eqRefl _) (eq_add_of_le hle.wk).eqSymm h1
    exact .botE _ (lt_irrefl b Fm.bot (lt_of_lt_of_le hlt.wk h2))
  have hreq : Δ ⊢[PRAAx]
      cell (vcatMat (hcatMat (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂)
        (hcatMat (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂) R₂ r₂ (R₂ + r₂)) (var 1) (var 0) ≐
      cell (blockDiagMat (identityMat R₂) (identityMat r₂) R₂ r₂) (var 1) (var 0) := by
    refine .orE (lt_or_le (var 1) R₂) ?_ ?_
    · refine .orE (lt_or_le (var 0) R₂) ?_ ?_
      · let Δtl := lt (var 0) R₂ :: lt (var 1) R₂ :: Δ
        have hL1 : Δtl ⊢[PRAAx] _ := vcatMat_top (hcatMat (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂)
          (hcatMat (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂) R₂ r₂ (R₂ + r₂)
          (var 1) (var 0) (Prf.hyp1 : Δtl ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δtl ⊢[PRAAx] _)
        have hL2 : Δtl ⊢[PRAAx] _ := hcatMat_left (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂ (var 1) (var 0)
          (Prf.hyp1 : Δtl ⊢[PRAAx] _) (Prf.hyp0 : Δtl ⊢[PRAAx] _)
        have hR1 : Δtl ⊢[PRAAx] _ := blockDiagMat_tl (identityMat R₂) (identityMat r₂) R₂ r₂ (var 1) (var 0)
          (Prf.hyp1 : Δtl ⊢[PRAAx] _) (Prf.hyp0 : Δtl ⊢[PRAAx] _)
        exact (hL1.eqTrans hL2).eqTrans hR1.eqSymm
      · let Δtr := le R₂ (var 0) :: lt (var 1) R₂ :: Δ
        have hjm : Δtr ⊢[PRAAx] lt (PTm.monus (var 0) R₂) r₂ :=
          add_monus_lt (Prf.hyp0 : Δtr ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δtr ⊢[PRAAx] _)
        have hL1 : Δtr ⊢[PRAAx] _ := vcatMat_top (hcatMat (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂)
          (hcatMat (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂) R₂ r₂ (R₂ + r₂)
          (var 1) (var 0) (Prf.hyp1 : Δtr ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δtr ⊢[PRAAx] _)
        have hL2 : Δtr ⊢[PRAAx] _ := hcatMat_right (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂ (var 1) (var 0)
          (Prf.hyp1 : Δtr ⊢[PRAAx] _) (Prf.hyp0 : Δtr ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δtr ⊢[PRAAx] _)
        have hL3 : Δtr ⊢[PRAAx] _ := zeroMat_at R₂ r₂ (var 1) (PTm.monus (var 0) R₂)
          (Prf.hyp1 : Δtr ⊢[PRAAx] _) hjm
        have hR1 : Δtr ⊢[PRAAx] _ := blockDiagMat_tr (identityMat R₂) (identityMat r₂) R₂ r₂ (var 1) (var 0)
          (Prf.hyp1 : Δtr ⊢[PRAAx] _) (Prf.hyp0 : Δtr ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δtr ⊢[PRAAx] _)
        exact ((hL1.eqTrans hL2).eqTrans hL3).eqTrans hR1.eqSymm
    · refine .orE (lt_or_le (var 0) R₂) ?_ ?_
      · let Δbl := lt (var 0) R₂ :: le R₂ (var 1) :: Δ
        have him : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) R₂) r₂ :=
          add_monus_lt (Prf.hyp1 : Δbl ⊢[PRAAx] _) ((Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk : Δbl ⊢[PRAAx] _)
        have hL1 : Δbl ⊢[PRAAx] _ := vcatMat_bot (hcatMat (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂)
          (hcatMat (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂) R₂ r₂ (R₂ + r₂)
          (var 1) (var 0) (Prf.hyp1 : Δbl ⊢[PRAAx] _) ((Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk : Δbl ⊢[PRAAx] _)
          ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δbl ⊢[PRAAx] _)
        have hL2 : Δbl ⊢[PRAAx] _ := hcatMat_left (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂
          (PTm.monus (var 1) R₂) (var 0) him (Prf.hyp0 : Δbl ⊢[PRAAx] _)
        have hL3 : Δbl ⊢[PRAAx] _ := zeroMat_at r₂ R₂ (PTm.monus (var 1) R₂) (var 0)
          him (Prf.hyp0 : Δbl ⊢[PRAAx] _)
        have hR1 : Δbl ⊢[PRAAx] _ := blockDiagMat_bl (identityMat R₂) (identityMat r₂) R₂ r₂ (var 1) (var 0)
          (Prf.hyp1 : Δbl ⊢[PRAAx] _) ((Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk : Δbl ⊢[PRAAx] _) (Prf.hyp0 : Δbl ⊢[PRAAx] _)
        exact ((hL1.eqTrans hL2).eqTrans hL3).eqTrans hR1.eqSymm
      · let Δbr := le R₂ (var 0) :: le R₂ (var 1) :: Δ
        have him : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) R₂) r₂ :=
          add_monus_lt (Prf.hyp1 : Δbr ⊢[PRAAx] _) ((Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _)
        have hjm : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) R₂) r₂ :=
          add_monus_lt (Prf.hyp0 : Δbr ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _)
        have hL1 : Δbr ⊢[PRAAx] _ := vcatMat_bot (hcatMat (identityMat R₂) (zeroMat R₂ r₂) R₂ R₂ r₂)
          (hcatMat (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂) R₂ r₂ (R₂ + r₂)
          (var 1) (var 0) (Prf.hyp1 : Δbr ⊢[PRAAx] _) ((Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _)
          ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _)
        have hL2 : Δbr ⊢[PRAAx] _ := hcatMat_right (zeroMat r₂ R₂) (identityMat r₂) r₂ R₂ r₂
          (PTm.monus (var 1) R₂) (var 0) him (Prf.hyp0 : Δbr ⊢[PRAAx] _) ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _)
        have hR1 : Δbr ⊢[PRAAx] _ := blockDiagMat_br (identityMat R₂) (identityMat r₂) R₂ r₂ (var 1) (var 0)
          (Prf.hyp1 : Δbr ⊢[PRAAx] _) ((Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _) (Prf.hyp0 : Δbr ⊢[PRAAx] _)
          ((Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk : Δbr ⊢[PRAAx] _)
        exact (hL1.eqTrans hL2).eqTrans hR1.eqSymm
  simpa only [Δ, R₂, r₂, Syn.shift, subst_vcatMat, subst_hcatMat, subst_identityMat,
    subst_zeroMat, subst_blockDiagMat, PTm.subst_add] using rationalEq_of_eq hreq

private theorem retract_smith_PV_and_RetQ1 (p Q0 P0 B' N R K u0 r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB'Int : Γ ⊢[PRAAx] integralRect p B' N K)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P0 Q0 R N R) (identityMat R) R R)
    (hPB'0 : Γ ⊢[PRAAx] matEq (matMul P0 B' R N K) (zeroMat R K) R K)
    (hr : Γ ⊢[PRAAx] le r (minNat N K))
    (hKeepLt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      nonzero (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)) ⋏
        lt (natVal (Syn.shift p) (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)))
          (natVal (Syn.shift p) (Syn.shift u0)))) :
    let L := smithL p B' N K
    let Linv := smithLinv p B' N K
    let V := subMat Linv zero zero N r
    let Ret := vcatMat P0
      (matMul (subMat L zero zero r N)
        (matAdd (identityMat N) (matNeg (matMul Q0 P0 N R N) N N) N N) r N N)
      R r N
    let Q1 := hcatMat Q0 V N R r
    Γ ⊢[PRAAx] matEq (matMul P0 V R N r) (zeroMat R r) R r ⋏
      matEq (matMul Ret Q1 (R + r) N (R + r)) (identityMat (R + r)) (R + r) (R + r) := by
  intro L Linv V Ret Q1
  let S := smithS p B' N K
  let Rmat := smithR p B' N K
  have hUL := local_smith_unimodular_left p B' N K hp hB'Int
  have hLLinv : Γ ⊢[PRAAx] matEq (matMul L Linv N N N) (identityMat N) N N := hUL.andE₂.andE₂.andE₁
  have hLinvL : Γ ⊢[PRAAx] matEq (matMul Linv L N N N) (identityMat N) N N := hUL.andE₂.andE₂.andE₂
  have hfac := local_smith_factorization p B' N K hp hB'Int
  have hrN : Γ ⊢[PRAAx] le r N := le_trans hr (minNat_le_left N K)
  have hrK : Γ ⊢[PRAAx] le r K := le_trans hr (minNat_le_right N K)
  have hB'R : Γ ⊢[PRAAx] matEq (matMul B' Rmat N K K) (matMul Linv S N N K) N K := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left (matMul B' Rmat N K K) N K)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul B' Rmat N K K) N N K (matEq_symm hLinvL)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc Linv L (matMul B' Rmat N K K) N N N K
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv N N K (matEq_symm (matMul_assoc L B' Rmat N N K K))
    have q5 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv N N K (matEq_symm hfac)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 q5)))
  have hPV : Γ ⊢[PRAAx] matEq (matMul P0 V R N r) (zeroMat R r) R r := by
    have hPLinvS : Γ ⊢[PRAAx] matEq (matMul (matMul P0 Linv R N N) S R N K) (zeroMat R K) R K := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_assoc P0 Linv S R N N K
      have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right P0 R N K (matEq_symm hB'R)
      have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc P0 B' Rmat R N K K)
      have q4 : Γ ⊢[PRAAx] _ := matMul_congr_left Rmat R K K hPB'0
      have q5 : Γ ⊢[PRAAx] _ := matMul_zero_left R K K Rmat
      exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 q5)))
    have hPVSub : Γ ⊢[PRAAx] matEq (matMul P0 V R N r)
        (subMat (matMul P0 Linv R N N) zero zero R r) R r :=
      matMul_subMat_cols P0 Linv R N zero r N
        (le_congr (ipra_zero_add r).eqSymm (.eqRefl N) hrN)
    refine matEq_trans hPVSub (matEq_intro _ _ R r ?_)
    let p₂ := Syn.shift (Syn.shift p); let u0₂ := Syn.shift (Syn.shift u0)
    let P0₂ := Syn.shift (Syn.shift P0)
    let Linv₂ := Syn.shift (Syn.shift Linv); let S₂ := Syn.shift (Syn.shift S)
    let B'₂ := Syn.shift (Syn.shift B'); let R₂ := Syn.shift (Syn.shift R)
    let N₂ := Syn.shift (Syn.shift N); let K₂ := Syn.shift (Syn.shift K)
    let r₂ := Syn.shift (Syn.shift r)
    let Δ := lt (var 0) r₂ :: lt (var 1) R₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hB'₂ : Δ ⊢[PRAAx] integralRect p₂ B'₂ N₂ K₂ := by
      simpa only [Δ, p₂, B'₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hB'Int.shift.shift.wk.wk
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hr₂K : Δ ⊢[PRAAx] le r₂ K₂ := by
      simpa only [Δ, r₂, K₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
        hrK.shift.shift.wk.wk
    have hjMin : Δ ⊢[PRAAx] lt (var 0) (minNat N₂ K₂) := by
      have hr₂Min : Δ ⊢[PRAAx] le r₂ (minNat N₂ K₂) := by
        simpa only [Δ, r₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
          subst_minNat, Syn.shift] using hr.shift.shift.wk.wk
      exact lt_of_lt_of_le Prf.hyp0 hr₂Min
    have hjK : Δ ⊢[PRAAx] lt (var 0) K₂ := lt_of_lt_of_le Prf.hyp0 hr₂K
    have hPLinvS₂ : Δ ⊢[PRAAx] matEq (matMul (matMul P0₂ Linv₂ R₂ N₂ N₂) S₂ R₂ N₂ K₂)
        (zeroMat R₂ K₂) R₂ K₂ := by
      simpa only [Δ, P0₂, Linv₂, S₂, R₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_matEq, subst_matMul, subst_zeroMat, Syn.shift] using hPLinvS.shift.shift.wk.wk
    have hS₂Eq : S₂ = smithS p₂ B'₂ N₂ K₂ := by
      simp only [S₂, S, p₂, B'₂, N₂, K₂, Syn.shift, subst_smithS]
    have hhoff := local_smith_off_diag_all p₂ B'₂ N₂ K₂ hp₂ hB'₂
    rw [← hS₂Eq] at hhoff
    have hRect := matMul_rectDiag_right_at (matMul P0₂ Linv₂ R₂ N₂ N₂) S₂ R₂ N₂ K₂
      (var 1) (var 0) Prf.hyp1 hjMin hhoff
    have hMat0 := matEq_at hPLinvS₂ Prf.hyp1 hjK
    have hz0 := zeroMat_at R₂ K₂ (var 1) (var 0) Prf.hyp1 hjK
    have hProd0 := rationalEq_trans (rationalEq_symm hRect)
      (rationalEq_trans hMat0 (rationalEq_of_eq hz0))
    have hallE : Δ ⊢[PRAAx] lt (var 0) r₂ ⟶
        nonzero (cell S₂ (var 0) (var 0)) ⋏
          lt (natVal p₂ (cell S₂ (var 0) (var 0))) (natVal p₂ u0₂) := by
      simpa only [Δ, p₂, S₂, u0₂, r₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_imp,
        Fm.subst_and, subst_lt, subst_nonzero, subst_cell, subst_natVal,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
        hKeepLt.shift.shift.wk.wk.allE (var 0)
    have hnzS := (Prf.impE hallE Prf.hyp0).andE₁
    have hPL0 := eq_zero_of_mul_nonzero hnzS hProd0
    have hSub0 : Δ ⊢[PRAAx] _ := subMat_zero_at (matMul P0₂ Linv₂ R₂ N₂ N₂) R₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hZ0 : Δ ⊢[PRAAx] _ := zeroMat_at R₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have res := rationalEq_trans (rationalEq_of_eq hSub0) (rationalEq_trans hPL0 (rationalEq_of_eq hZ0.eqSymm))
    have hLhsEq : Syn.shift (Syn.shift (subMat (matMul P0 Linv R N N) zero zero R r)) =
        subMat (matMul P0₂ Linv₂ R₂ N₂ N₂) zero zero R₂ r₂ := by
      simp only [P0₂, Linv₂, R₂, N₂, r₂, Syn.shift, subst_subMat, subst_matMul, ConciseIPRA.PTm.subst_zero]
    have hRhsEq : Syn.shift (Syn.shift (zeroMat R r)) = zeroMat R₂ r₂ := by
      simp only [R₂, r₂, Syn.shift, subst_zeroMat]
    simpa only [Δ, hLhsEq, hRhsEq] using res
  have hRetQ1 : Γ ⊢[PRAAx] matEq (matMul Ret Q1 (R + r) N (R + r)) (identityMat (R + r))
      (R + r) (R + r) := by
    let Ltop := subMat L zero zero r N
    let Pi := matAdd (identityMat N) (matNeg (matMul Q0 P0 N R N) N N) N N
    let Pperp := matMul Ltop Pi r N N
    have hPQ0 : Γ ⊢[PRAAx] matEq (matMul P0 Q1 R N (R + r))
        (hcatMat (identityMat R) (zeroMat R r) R R r) R (R + r) :=
      matEq_trans (matMul_hcat_right P0 Q0 V R N R r) (matEq_hcatMat hPQ hPV)
    have hPiQ0 : Γ ⊢[PRAAx] matEq (matMul Pi Q0 N N R) (zeroMat N R) N R := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_add_left (identityMat N) (matNeg (matMul Q0 P0 N R N) N N) Q0 N N R
      have q2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matMul_id_left Q0 N R)
        (matMul_neg_left (matMul Q0 P0 N R N) Q0 N N R)
      have q3 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl Q0 N R)
        (matNeg_congr_matEq (matEq_trans (matMul_assoc Q0 P0 Q0 N R N R)
          (matEq_trans (matMul_congr_right Q0 N R R hPQ) (matMul_id_right Q0 N R))))
      exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matAdd_neg_cancel Q0 N R)))
    have hPperpQ0 : Γ ⊢[PRAAx] matEq (matMul Pperp Q0 r N R) (zeroMat r R) r R := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_assoc Ltop Pi Q0 r N N R
      have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right Ltop r N R hPiQ0
      have q3 : Γ ⊢[PRAAx] _ := matMul_zero_right r N R Ltop
      exact matEq_trans q1 (matEq_trans q2 q3)
    have hNegZeroNr : Γ ⊢[PRAAx] matEq (matNeg (zeroMat N r) N r) (zeroMat N r) N r := by
      refine matEq_intro _ _ N r ?_
      let N₂ := Syn.shift (Syn.shift N); let r₂ := Syn.shift (Syn.shift r)
      let Δ := lt (var 0) r₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have h1 : Δ ⊢[PRAAx] _ := matNeg_at (zeroMat N₂ r₂) N₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have h2 : Δ ⊢[PRAAx] _ := zeroMat_at N₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have h3 := rationalEq_trans (rationalEq_of_eq h1)
        (rationalEq_trans (rationalEq_negative_congr (rationalEq_of_eq h2)) ratEq_neg_zero)
      simpa only [Δ, N₂, r₂, Syn.shift, subst_matNeg, subst_zeroMat] using
        rationalEq_trans h3 (rationalEq_of_eq h2.eqSymm)
    have hPiV : Γ ⊢[PRAAx] matEq (matMul Pi V N N r) V N r := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_add_left (identityMat N) (matNeg (matMul Q0 P0 N R N) N N) V N N r
      have q2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matMul_id_left V N r)
        (matMul_neg_left (matMul Q0 P0 N R N) V N N r)
      have q3 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl V N r)
        (matNeg_congr_matEq (matEq_trans (matMul_assoc Q0 P0 V N R N r)
          (matEq_trans (matMul_congr_right Q0 N R r hPV) (matMul_zero_right N R r Q0))))
      have q4 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl V N r) hNegZeroNr
      exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 (matAdd_zero_right V N r))))
    have hLV : Γ ⊢[PRAAx] matEq (matMul Ltop V r N r) (identityMat r) r r := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_subMat_rows L V zero r N N r
        (le_congr (ipra_zero_add r).eqSymm (.eqRefl N) hrN)
      have q2 : Γ ⊢[PRAAx] _ := matMul_subMat_cols L Linv N N zero r N
        (le_congr (ipra_zero_add r).eqSymm (.eqRefl N) hrN)
      have q3 : Γ ⊢[PRAAx] _ := matEq_subMat_zero r r N r hrN (le_refl r)
        (matEq_trans q2 (matEq_subMat_zero N r N N (le_refl N) hrN hLLinv))
      have hsubSub : Γ ⊢[PRAAx] matEq (subMat (subMat (identityMat N) zero zero N r) zero zero r r)
          (identityMat r) r r := by
        refine matEq_trans (matEq_intro _ (subMat (identityMat N) zero zero r r) r r ?_)
          (matEq_subMat_identityMat r N hrN)
        let r₂ := Syn.shift (Syn.shift r); let N₂ := Syn.shift (Syn.shift N)
        let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
        have hr₂N : Δ ⊢[PRAAx] le r₂ N₂ := by
          simpa only [Δ, r₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
            hrN.shift.shift.wk.wk
        have hs1 : Δ ⊢[PRAAx] _ := subMat_zero_at (subMat (identityMat N₂) zero zero N₂ r₂) r₂ r₂ (var 1) (var 0)
          Prf.hyp1 Prf.hyp0
        have hs2 : Δ ⊢[PRAAx] _ := subMat_zero_at (identityMat N₂) N₂ r₂ (var 1) (var 0)
          (lt_of_lt_of_le Prf.hyp1 hr₂N) Prf.hyp0
        have hs3 : Δ ⊢[PRAAx] _ := subMat_zero_at (identityMat N₂) r₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
        simpa only [Δ, r₂, N₂, Syn.shift, subst_subMat, subst_identityMat,
          ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq ((hs1.eqTrans hs2).eqTrans hs3.eqSymm)
      exact matEq_trans q1 (matEq_trans q3 hsubSub)
    have hPperpV : Γ ⊢[PRAAx] matEq (matMul Pperp V r N r) (identityMat r) r r :=
      matEq_trans (matMul_assoc Ltop Pi V r N N r)
        (matEq_trans (matMul_congr_right Ltop r N r hPiV) hLV)
    have hPperpQ1 : Γ ⊢[PRAAx] matEq (matMul Pperp Q1 r N (R + r))
        (hcatMat (zeroMat r R) (identityMat r) r R r) r (R + r) :=
      matEq_trans (matMul_hcat_right Pperp Q0 V r N R r) (matEq_hcatMat hPperpQ0 hPperpV)
    have hBlocks : Γ ⊢[PRAAx] matEq
        (vcatMat (hcatMat (identityMat R) (zeroMat R r) R R r)
          (hcatMat (zeroMat r R) (identityMat r) r R r) R r (R + r))
        (blockDiagMat (identityMat R) (identityMat r) R r) (R + r) (R + r) :=
      matEq_vcat_hcat_id_blockDiag R r
    exact matEq_trans (matMul_vcat_left P0 Pperp Q1 R r N (R + r))
      (matEq_trans (matEq_vcatMat hPQ0 hPperpQ1)
        (matEq_trans hBlocks (matEq_symm (matEq_identityMat_blockDiag R r))))
  exact .andI hPV hRetQ1

private theorem retract_smith_edgeEq (p B' N K u0 r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB'Int : Γ ⊢[PRAAx] integralRect p B' N K)
    (hr : Γ ⊢[PRAAx] le r (minNat N K))
    (hKeepLt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      nonzero (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)) ⋏
        lt (natVal (Syn.shift p) (cell (Syn.shift (smithS p B' N K)) (var 0) (var 0)))
          (natVal (Syn.shift p) (Syn.shift u0)))) :
    let S := smithS p B' N K
    let Linv := smithLinv p B' N K
    let Rmat := smithR p B' N K
    let V := subMat Linv zero zero N r
    let Edge := matMul (subMat Rmat zero zero K r)
      (diagMat r (sequence edgeDiagBody r (pairT u0 S))) K r r
    Γ ⊢[PRAAx] matEq (scaleMat u0 V N r) (matMul B' Edge N K r) N r := by
  intro S Linv Rmat V Edge
  let L := smithL p B' N K
  have hUL := local_smith_unimodular_left p B' N K hp hB'Int
  have hLinvL : Γ ⊢[PRAAx] matEq (matMul Linv L N N N) (identityMat N) N N := hUL.andE₂.andE₂.andE₂
  have hfac := local_smith_factorization p B' N K hp hB'Int
  have hrK : Γ ⊢[PRAAx] le r K := le_trans hr (minNat_le_right N K)
  have hB'R : Γ ⊢[PRAAx] matEq (matMul B' Rmat N K K) (matMul Linv S N N K) N K := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left (matMul B' Rmat N K K) N K)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul B' Rmat N K K) N N K (matEq_symm hLinvL)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc Linv L (matMul B' Rmat N K K) N N N K
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv N N K (matEq_symm (matMul_assoc L B' Rmat N N K K))
    have q5 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv N N K (matEq_symm hfac)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 q5)))
  let D := diagMat r (sequence edgeDiagBody r (pairT u0 S))
  have hB'Edge : Γ ⊢[PRAAx] matEq (matMul B' Edge N K r)
      (matMul (subMat (matMul Linv S N N K) zero zero N r) D N r r) N r := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc B' (subMat Rmat zero zero K r) D N K r r)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left D N r r
      (matMul_subMat_cols B' Rmat N K zero r K (le_congr (ipra_zero_add r).eqSymm (.eqRefl K) hrK))
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left D N r r
      (matEq_subMat_zero N r N K (le_refl N) hrK hB'R)
    exact matEq_trans q1 (matEq_trans q2 q3)
  refine matEq_trans ?_ (matEq_symm hB'Edge)
  refine matEq_intro _ _ N r ?_
  let p₂ := Syn.shift (Syn.shift p); let u0₂ := Syn.shift (Syn.shift u0)
  let Linv₂ := Syn.shift (Syn.shift Linv); let S₂ := Syn.shift (Syn.shift S)
  let B'₂ := Syn.shift (Syn.shift B'); let N₂ := Syn.shift (Syn.shift N)
  let K₂ := Syn.shift (Syn.shift K); let r₂ := Syn.shift (Syn.shift r)
  let D₂ := diagMat r₂ (sequence edgeDiagBody r₂ (pairT u0₂ S₂))
  let Δ := lt (var 0) r₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hB'₂ : Δ ⊢[PRAAx] integralRect p₂ B'₂ N₂ K₂ := by
    simpa only [Δ, p₂, B'₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hB'Int.shift.shift.wk.wk
  have hjMin : Δ ⊢[PRAAx] lt (var 0) (minNat N₂ K₂) := by
    have hr₂Min : Δ ⊢[PRAAx] le r₂ (minNat N₂ K₂) := by
      simpa only [Δ, r₂, N₂, K₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
        subst_minNat, Syn.shift] using hr.shift.shift.wk.wk
    exact lt_of_lt_of_le Prf.hyp0 hr₂Min
  have hdiagR : Δ ⊢[PRAAx] _ := matMul_diag_right (subMat (matMul Linv₂ S₂ N₂ N₂ K₂) zero zero N₂ r₂)
    (sequence edgeDiagBody r₂ (pairT u0₂ S₂)) N₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hsubLS : Δ ⊢[PRAAx] _ := subMat_zero_at (matMul Linv₂ S₂ N₂ N₂ K₂) N₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hS₂Eq : S₂ = smithS p₂ B'₂ N₂ K₂ := by
    simp only [S₂, S, p₂, B'₂, N₂, K₂, Syn.shift, subst_smithS]
  have hhoff := local_smith_off_diag_all p₂ B'₂ N₂ K₂ hp₂ hB'₂
  rw [← hS₂Eq] at hhoff
  have hRect := matMul_rectDiag_right_at Linv₂ S₂ N₂ N₂ K₂ (var 1) (var 0) Prf.hyp1 hjMin hhoff
  have hseq : Δ ⊢[PRAAx] _ := edgeDiagBody_at u0₂ S₂ r₂ (var 0 : PTm (n + 2)) Prf.hyp0
  have hallE : Δ ⊢[PRAAx] lt (var 0) r₂ ⟶
      nonzero (cell S₂ (var 0) (var 0)) ⋏
        lt (natVal p₂ (cell S₂ (var 0) (var 0))) (natVal p₂ u0₂) := by
    simpa only [Δ, p₂, S₂, u0₂, r₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_imp,
      Fm.subst_and, subst_lt, subst_nonzero, subst_cell, subst_natVal,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
      RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
      hKeepLt.shift.shift.wk.wk.allE (var 0)
  have hnzS := (Prf.impE hallE Prf.hyp0).andE₁
  have hRHS : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (subMat (matMul Linv₂ S₂ N₂ N₂ K₂) zero zero N₂ r₂) D₂ N₂ r₂ r₂) (var 1) (var 0))
      (multiply u0₂ (cell Linv₂ (var 1) (var 0))) := by
    have hm1 := rationalEq_multiply_congr (rationalEq_trans (rationalEq_of_eq hsubLS) hRect)
      (rationalEq_of_eq hseq)
    have hassoc : Δ ⊢[PRAAx] _ := multiply_associative (cell Linv₂ (var 1) (var 0))
      (cell S₂ (var 0) (var 0)) (divide u0₂ (cell S₂ (var 0) (var 0)))
    have hswap : Δ ⊢[PRAAx] multiply (cell S₂ (var 0) (var 0))
        (divide u0₂ (cell S₂ (var 0) (var 0))) ≐ recode u0₂ :=
      (multiply_commutative _ _).eqTrans (multiply_divide_cancel u0₂ (cell S₂ (var 0) (var 0)) hnzS)
    have hm2 : Δ ⊢[PRAAx] rationalEq
        (multiply (multiply (cell Linv₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0)))
          (divide u0₂ (cell S₂ (var 0) (var 0))))
        (multiply (cell Linv₂ (var 1) (var 0)) u0₂) :=
      rationalEq_trans (rationalEq_of_eq (hassoc.eqTrans (multiply_congr (.eqRefl _) hswap)))
        (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_recode u0₂))
    exact rationalEq_trans hdiagR (rationalEq_trans hm1 (rationalEq_trans hm2
      (rationalEq_of_eq (multiply_commutative _ u0₂))))
  have hLHS : Δ ⊢[PRAAx] cell (scaleMat u0₂ (subMat Linv₂ zero zero N₂ r₂) N₂ r₂) (var 1) (var 0) ≐
      multiply u0₂ (cell Linv₂ (var 1) (var 0)) :=
    (scaleMat_at u0₂ _ N₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (multiply_congr (.eqRefl u0₂) (subMat_zero_at Linv₂ N₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  have res := rationalEq_trans (rationalEq_of_eq hLHS) (rationalEq_symm hRHS)
  have hV₂Eq : Syn.shift (Syn.shift (scaleMat u0 V N r)) =
      scaleMat u0₂ (subMat Linv₂ zero zero N₂ r₂) N₂ r₂ := by
    simp only [V, u0₂, Linv₂, N₂, r₂, Syn.shift, subst_scaleMat, subst_subMat,
      ConciseIPRA.PTm.subst_zero]
  have hD₂Eq : Syn.shift (Syn.shift D) = D₂ := by
    simp only [D, D₂, u0₂, S₂, r₂, Syn.shift, subst_diagMat, subst_sequence, subst_pairT]
  have hE₂Eq : Syn.shift (Syn.shift (matMul (subMat (matMul Linv S N N K) zero zero N r) D N r r)) =
      matMul (subMat (matMul Linv₂ S₂ N₂ N₂ K₂) zero zero N₂ r₂) D₂ N₂ r₂ r₂ := by
    rw [← hD₂Eq]
    simp only [Linv₂, S₂, N₂, K₂, r₂, Syn.shift, subst_matMul, subst_subMat,
      ConciseIPRA.PTm.subst_zero]
  simpa only [Δ, hV₂Eq, hE₂Eq] using res

/-- Retracted Smith elementary-divisor decomposition (`rh_price.tex` §§372–374): splits `B₀` along
split inclusion `Q₀` into `Q₁ = [Q₀ | V]` with an explicit retraction `Ret · Q₁ = I_{R+r}`, an exact
quotient decomposition `B₀ = Q₁ · [P₀ B₀; Ctop] + u₀ · E`, and edge divisibility `u₀ V = B' · Edge`. -/
theorem retract_smith_decompose (p Q0 P0 B0 N R K u0 : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] nonzero u0) (huInt : Γ ⊢[PRAAx] integral p u0)
    (hQ : Γ ⊢[PRAAx] integralRect p Q0 N R) (hP : Γ ⊢[PRAAx] integralRect p P0 R N)
    (hB : Γ ⊢[PRAAx] integralRect p B0 N K)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P0 Q0 R N R) (identityMat R) R R) :
    let B' := projCompl Q0 P0 B0 N R K
    let r := keepCount p B' N K u0
    let V := retainedCols p Q0 P0 B0 N R K u0
    let Ret := retractMat p Q0 P0 B0 N R K u0
    let Ctop := retainedCoord p Q0 P0 B0 N R K u0
    let E := omittedQuot p Q0 P0 B0 N R K u0
    let Edge := edgeCoeffMat p Q0 P0 B0 N R K u0
    let Q1 := hcatMat Q0 V N R r
    Γ ⊢[PRAAx] le r (minNat N K) ⋏
      integralRect p V N r ⋏
      integralRect p Ret (R + r) N ⋏
      integralRect p Ctop r K ⋏
      integralRect p E N K ⋏
      integralRect p Edge K r ⋏
      matEq (matMul P0 V R N r) (zeroMat R r) R r ⋏
      matEq (matMul Ret Q1 (R + r) N (R + r)) (identityMat (R + r)) (R + r) (R + r) ⋏
      matEq B0 (matAdd (matMul Q1 (vcatMat (matMul P0 B0 R N K) Ctop R r K) N (R + r) K)
        (scaleMat u0 E N K) N K) N K ⋏
      matEq (scaleMat u0 V N r) (matMul B' Edge N K r) N r := by
  intro B' r V Ret Ctop E Edge Q1
  let S := smithS p B' N K
  let L := smithL p B' N K
  let Linv := smithLinv p B' N K
  let Rmat := smithR p B' N K
  let Rinv := smithRinv p B' N K
  have hB'Int : Γ ⊢[PRAAx] integralRect p B' N K := projCompl_integral p Q0 P0 B0 N R K hp hQ hP hB
  have hSInt : Γ ⊢[PRAAx] integralRect p S N K := local_smith_integral p B' N K hp hB'Int
  have hUL := local_smith_unimodular_left p B' N K hp hB'Int
  have hUR := local_smith_unimodular_right p B' N K hp hB'Int
  have hfac := local_smith_factorization p B' N K hp hB'Int
  have hPB'0 : Γ ⊢[PRAAx] matEq (matMul P0 B' R N K) (zeroMat R K) R K :=
    projCompl_left_zero Q0 P0 B0 N R K hPQ
  have hKeepProp := keepCount_props p B' N K u0 hp hu huInt hB'Int
  have hr : Γ ⊢[PRAAx] le r (minNat N K) := hKeepProp.andE₁
  have hKeepLt := hKeepProp.andE₂.andE₁
  have hKeepGe := hKeepProp.andE₂.andE₂
  have hrN : Γ ⊢[PRAAx] le r N := le_trans hr (minNat_le_left N K)
  have hrK : Γ ⊢[PRAAx] le r K := le_trans hr (minNat_le_right N K)
  have hLInt : Γ ⊢[PRAAx] integralRect p L N N := hUL.andE₁
  have hLinvInt : Γ ⊢[PRAAx] integralRect p Linv N N := hUL.andE₂.andE₁
  have hLinvL : Γ ⊢[PRAAx] matEq (matMul Linv L N N N) (identityMat N) N N := hUL.andE₂.andE₂.andE₂
  have hRinvInt : Γ ⊢[PRAAx] integralRect p Rinv K K := hUR.andE₂.andE₁
  have hRRinv : Γ ⊢[PRAAx] matEq (matMul Rmat Rinv K K K) (identityMat K) K K := hUR.andE₂.andE₂.andE₁
  have hLB' : Γ ⊢[PRAAx] matEq (matMul L B' N N K) (matMul S Rinv N K K) N K := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul L B' N N K) N K)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul L B' N N K) N K K (matEq_symm hRRinv)
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul L B' N N K) Rmat Rinv N K K K)
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv N K K (matEq_symm hfac)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  have hB'Fac : Γ ⊢[PRAAx] matEq B' (matMul Linv (matMul S Rinv N K K) N N K) N K := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left B' N K)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left B' N N K (matEq_symm hLinvL)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc Linv L B' N N N K
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv N N K hLB'
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  have hVInt : Γ ⊢[PRAAx] integralRect p V N r :=
    integralRect_subMat_zero p Linv N r N N (le_refl N) hrN hLinvInt
  have hRetInt : Γ ⊢[PRAAx] integralRect p Ret (R + r) N := by
    refine integralRect_vcatMat p P0 _ R r N hP ?_
    exact integralRect_matMul p (subMat L zero zero r N)
      (matAdd (identityMat N) (matNeg (matMul Q0 P0 N R N) N N) N N) r N N hp
      (integralRect_subMat_zero p L r N N N hrN (le_refl N) hLInt)
      (integralRect_matAdd p (identityMat N) _ N N hp (integralRect_identityMat p N hp)
        (integralRect_matNeg p _ N N hp (integralRect_matMul p Q0 P0 N R N hp hQ hP)))
  have hCtopInt : Γ ⊢[PRAAx] integralRect p Ctop r K :=
    integralRect_subMat_zero p (matMul S Rinv N K K) r K N K hrN (le_refl K)
      (integralRect_matMul p S Rinv N K K hp hSInt hRinvInt)
  have hEInt : Γ ⊢[PRAAx] integralRect p E N K :=
    retract_smith_E_integral p B' N K u0 r hp hu hB'Int hrN hKeepGe
  have hEdgeInt : Γ ⊢[PRAAx] integralRect p Edge K r :=
    retract_smith_edge_integral p B' N K u0 r hp huInt hB'Int hrN hrK hKeepLt
  have hPV_Ret := retract_smith_PV_and_RetQ1 p Q0 P0 B' N R K u0 r hp hB'Int hPQ hPB'0 hr hKeepLt
  have hPV : Γ ⊢[PRAAx] matEq (matMul P0 V R N r) (zeroMat R r) R r := hPV_Ret.andE₁
  have hRetQ1 : Γ ⊢[PRAAx] matEq (matMul Ret Q1 (R + r) N (R + r)) (identityMat (R + r))
      (R + r) (R + r) := hPV_Ret.andE₂
  have hDecomp : Γ ⊢[PRAAx] matEq B0
      (matAdd (matMul Q1 (vcatMat (matMul P0 B0 R N K) Ctop R r K) N (R + r) K)
        (scaleMat u0 E N K) N K) N K := by
    let QPB0 := matMul Q0 (matMul P0 B0 R N K) N R K
    let SR := matMul S Rinv N K K
    let LinvR := subMat Linv zero r N (monus N r)
    let SRbot := subMat SR r zero (monus N r) K
    have hQ1Part : Γ ⊢[PRAAx] matEq
        (matMul Q1 (vcatMat (matMul P0 B0 R N K) Ctop R r K) N (R + r) K)
        (matAdd QPB0 (matMul V Ctop N r K) N K) N K :=
      matMul_hcat_vcat Q0 V (matMul P0 B0 R N K) Ctop N R r K
    have hu0E : Γ ⊢[PRAAx] matEq (scaleMat u0 E N K) (matMul LinvR SRbot N (monus N r) K) N K := by
      have q1 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat u0 (reciprocal u0)
        (matMul LinvR SRbot N (monus N r) K) N K
      have q2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
        (rationalEq_of_eq (multiply_reciprocal_right u0 hu))
        (matEq_refl (matMul LinvR SRbot N (monus N r) K) N K)
      have q3 : Γ ⊢[PRAAx] _ := scaleMat_one (matMul LinvR SRbot N (monus N r) K) N K
      exact matEq_trans q1 (matEq_trans q2 q3)
    have hTailSum : Γ ⊢[PRAAx] matEq
        (matAdd (matMul V Ctop N r K) (matMul LinvR SRbot N (monus N r) K) N K) B' N K := by
      have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_hcat_vcat V LinvR Ctop SRbot N r (monus N r) K)
      have q2 : Γ ⊢[PRAAx] _ := matEq_trans
        (matMul_congr_left (vcatMat Ctop SRbot r (monus N r) K) N (r + monus N r) K
          (matEq_symm (matEq_hcat_subMat Linv N r (monus N r))))
        (matMul_congr_right Linv N (r + monus N r) K
          (matEq_symm (matEq_vcat_subMat SR r (monus N r) K)))
      have q3eq : Γ ⊢[PRAAx] matMul Linv SR N (r + monus N r) K ≐ matMul Linv SR N N K := by
        ipra_congr (matMul (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl Linv, .eqRefl SR, .eqRefl N, (eq_add_of_le hrN).eqSymm, .eqRefl K]
          using [subst_matMul]
      have q3 := matEq_of_eq N K q3eq
      exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_symm hB'Fac)))
    have hTail : Γ ⊢[PRAAx] matEq (matAdd (matMul V Ctop N r K) (scaleMat u0 E N K) N K) B' N K :=
      matEq_trans (matAdd_congr_matEq (matEq_refl (matMul V Ctop N r K) N K) hu0E) hTailSum
    have hRhs : Γ ⊢[PRAAx] matEq
        (matAdd (matMul Q1 (vcatMat (matMul P0 B0 R N K) Ctop R r K) N (R + r) K)
          (scaleMat u0 E N K) N K)
        (matAdd QPB0 B' N K) N K :=
      matEq_trans (matAdd_congr_matEq hQ1Part (matEq_refl (scaleMat u0 E N K) N K))
        (matEq_trans (matAdd_assoc QPB0 (matMul V Ctop N r K) (scaleMat u0 E N K) N K)
          (matAdd_congr_matEq (matEq_refl QPB0 N K) hTail))
    exact matEq_trans (projCompl_decomp Q0 P0 B0 N R K) (matEq_symm hRhs)
  have hEdgeEq : Γ ⊢[PRAAx] matEq (scaleMat u0 V N r) (matMul B' Edge N K r) N r :=
    retract_smith_edgeEq p B' N K u0 r hp hB'Int hr hKeepLt
  exact .andI hr (.andI hVInt (.andI hRetInt (.andI hCtopInt (.andI hEInt (.andI hEdgeInt
    (.andI hPV (.andI hRetQ1 (.andI hDecomp hEdgeEq))))))))

/-- Exceptional-prime exact inclusion (`rh_price.tex` §§370–374): combining a retracted
elementary-divisor decomposition of `B₀` modulo split inclusion `Q₀` with near-inverse
`a I_K = A B₀ + u₀ D₀` (`u₀ ~ a * w`, `v_p(w) ≥ 1`) produces `p`-integral generators
`G = A · [Q₀ | V]` and `p`-integral exact inverse factor `C'` with `a I_K = G C'`. -/
theorem exceptional_prime_exact_inclusion (p A Q0 P0 B0 D0 a u0 w N R K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] nonzero u0) (huInt : Γ ⊢[PRAAx] integral p u0)
    (hwInt : Γ ⊢[PRAAx] integral p w) (hwPos : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) w)
    (huw : Γ ⊢[PRAAx] rationalEq u0 (multiply a w))
    (hA : Γ ⊢[PRAAx] integralRect p A K N) (hQ : Γ ⊢[PRAAx] integralRect p Q0 N R)
    (hP : Γ ⊢[PRAAx] integralRect p P0 R N) (hB : Γ ⊢[PRAAx] integralRect p B0 N K)
    (hD0 : Γ ⊢[PRAAx] integralRect p D0 K K)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P0 Q0 R N R) (identityMat R) R R)
    (hNear : Γ ⊢[PRAAx] matEq (scaleMat a (identityMat K) K K)
      (matAdd (matMul A B0 K N K) (scaleMat u0 D0 K K) K K) K K) :
    let B' := projCompl Q0 P0 B0 N R K
    let r := keepCount p B' N K u0
    let V := retainedCols p Q0 P0 B0 N R K u0
    let Ret := retractMat p Q0 P0 B0 N R K u0
    let Ctop := retainedCoord p Q0 P0 B0 N R K u0
    let E := omittedQuot p Q0 P0 B0 N R K u0
    let Edge := edgeCoeffMat p Q0 P0 B0 N R K u0
    let Q1 := hcatMat Q0 V N R r
    let G := matMul A Q1 K N (R + r)
    let C := vcatMat (matMul P0 B0 R N K) Ctop R r K
    let D := matAdd (matMul A E K N K) D0 K K
    let C' := matMul C (nearIdInv p w D K) (R + r) K K
    Γ ⊢[PRAAx] le r (minNat N K) ⋏
      integralRect p Q1 N (R + r) ⋏
      integralRect p Ret (R + r) N ⋏
      integralRect p G K (R + r) ⋏
      integralRect p Edge K r ⋏
      matEq (matMul Ret Q1 (R + r) N (R + r)) (identityMat (R + r)) (R + r) (R + r) ⋏
      matEq (scaleMat u0 V N r) (matMul B' Edge N K r) N r ⋏
      integralRect p C' (R + r) K ⋏
      matEq (scaleMat a (identityMat K) K K) (matMul G C' K (R + r) K) K K := by
  intro B' r V Ret Ctop E Edge Q1 G C D C'
  have hDec := retract_smith_decompose p Q0 P0 B0 N R K u0 hp hu huInt hQ hP hB hPQ
  have hr := hDec.andE₁
  have hVInt := hDec.andE₂.andE₁
  have hRetInt := hDec.andE₂.andE₂.andE₁
  have hCtopInt := hDec.andE₂.andE₂.andE₂.andE₁
  have hEInt := hDec.andE₂.andE₂.andE₂.andE₂.andE₁
  have hEdgeInt := hDec.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hRetQ1 := hDec.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hB0Decomp := hDec.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hEdgeEq := hDec.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hQ1Int : Γ ⊢[PRAAx] integralRect p Q1 N (R + r) :=
    integralRect_hcatMat p Q0 V N R r hQ hVInt
  have hGInt : Γ ⊢[PRAAx] integralRect p G K (R + r) :=
    integralRect_matMul p A Q1 K N (R + r) hp hA hQ1Int
  have hCInt : Γ ⊢[PRAAx] integralRect p C (R + r) K :=
    integralRect_vcatMat p (matMul P0 B0 R N K) Ctop R r K
      (integralRect_matMul p P0 B0 R N K hp hP hB) hCtopInt
  have hDInt : Γ ⊢[PRAAx] integralRect p D K K :=
    integralRect_matAdd p (matMul A E K N K) D0 K K hp
      (integralRect_matMul p A E K N K hp hA hEInt) hD0
  have hSplit : Γ ⊢[PRAAx] matEq (scaleMat a (identityMat K) K K)
      (matAdd (matMul G C K (R + r) K) (scaleMat u0 D K K) K K) K K := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_right A K N K hB0Decomp
    have q2 : Γ ⊢[PRAAx] _ := matMul_add_right A (matMul Q1 C N (R + r) K) (scaleMat u0 E N K) K N K
    have q3 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq
      (matEq_symm (matMul_assoc A Q1 C K N (R + r) K))
      (scaleMat_mul_left u0 A E K N K)
    have q4 := matAdd_congr_matEq (matEq_trans q1 (matEq_trans q2 q3)) (matEq_refl (scaleMat u0 D0 K K) K K)
    have q5 : Γ ⊢[PRAAx] _ := matAdd_assoc (matMul G C K (R + r) K) (scaleMat u0 (matMul A E K N K) K K)
      (scaleMat u0 D0 K K) K K
    have q6 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matMul G C K (R + r) K) K K)
      (matEq_symm (scaleMat_add u0 (matMul A E K N K) D0 K K))
    exact matEq_trans hNear (matEq_trans q4 (matEq_trans q5 q6))
  have hExact := exact_factor_of_near_inverse p G C D a u0 w (R + r) K hp hwInt hwPos huw hCInt hDInt hSplit
  exact .andI hr (.andI hQ1Int (.andI hRetInt (.andI hGInt (.andI hEdgeInt
    (.andI hRetQ1 (.andI hEdgeEq (.andI hExact.andE₁ hExact.andE₂)))))))

/-! ## Section 3: Smith Layer-Counting and Truncated Torsion-Length Equivalence (`rh_price.tex` §§359, 361) -/

private theorem value_eq_congr {p p' x x' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hx : Γ ⊢[PRAAx] x ≐ x') : Γ ⊢[PRAAx] ZT.eq (value p x) (value p' x') := by
  have hσ : ∀ i : Fin 2, Γ ⊢[PRAAx] (![p, x] : Fin 2 → PTm n) i ≐ ![p', x'] i := by
    intro i; fin_cases i <;> assumption
  have hpos : Syn.subst (![p, x] : Fin 2 → PTm n) (value (var 0) (var 1)).pos = (value p x).pos := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg ZT.pos (subst_value (![p, x] : Fin 2 → PTm n) (var 0) (var 1))
  have hpos' : Syn.subst (![p', x'] : Fin 2 → PTm n) (value (var 0) (var 1)).pos = (value p' x').pos := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg ZT.pos (subst_value (![p', x'] : Fin 2 → PTm n) (var 0) (var 1))
  have hneg : Syn.subst (![p, x] : Fin 2 → PTm n) (value (var 0) (var 1)).neg = (value p x).neg := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg ZT.neg (subst_value (![p, x] : Fin 2 → PTm n) (var 0) (var 1))
  have hneg' : Syn.subst (![p', x'] : Fin 2 → PTm n) (value (var 0) (var 1)).neg = (value p' x').neg := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg ZT.neg (subst_value (![p', x'] : Fin 2 → PTm n) (var 0) (var 1))
  have hpv : Γ ⊢[PRAAx] (value p x).pos ≐ (value p' x').pos := by
    simpa only [hpos, hpos'] using Prf.eqCongr (value (var 0) (var 1)).pos hσ
  have hnv : Γ ⊢[PRAAx] (value p x).neg ≐ (value p' x').neg := by
    simpa only [hneg, hneg'] using Prf.eqCongr (value (var 0) (var 1)).neg hσ
  exact ZT.derive (by simp only [ZT.toZ, natEq hpv, natEq hnv])

private theorem minNat_eq_left {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] minNat a b ≐ a :=
  .orE (lt_or_le a b) (condVal_one (isLt_of_lt Prf.hyp0))
    ((condVal_zero (isLt_of_le Prf.hyp0)).eqTrans (le_antisymm Prf.hyp0 h.wk))

private theorem minNat_eq_right {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] minNat a b ≐ b :=
  condVal_zero (isLt_of_le h)

private theorem minNat_zero_right (a : PTm n) : Γ ⊢[PRAAx] minNat a zero ≐ zero :=
  minNat_eq_right (zero_le a)

private theorem minNat_succ_right (a b : PTm n) :
    Γ ⊢[PRAAx] minNat a (succ b) ≐ minNat a b + isLt b a := by
  refine .orE (lt_or_le b a) ?_ ?_
  · have hL := minNat_eq_right (Prf.hyp0 : (lt b a :: Γ) ⊢[PRAAx] le (succ b) a)
    have hR1 := minNat_eq_right (le_of_lt (Prf.hyp0 : (lt b a :: Γ) ⊢[PRAAx] lt b a))
    have hR2 := isLt_of_lt (Prf.hyp0 : (lt b a :: Γ) ⊢[PRAAx] lt b a)
    have hS : (lt b a :: Γ) ⊢[PRAAx] succ b ≐ b + one :=
      ((add_succ b zero).eqTrans (congrSucc (ipra_add_zero b))).eqSymm
    exact hL.eqTrans (hS.eqTrans (congrAdd hR1.eqSymm hR2.eqSymm))
  · have hL := minNat_eq_left (le_trans (Prf.hyp0 : (le a b :: Γ) ⊢[PRAAx] le a b) (le_succ_self b))
    have hR1 := minNat_eq_left (Prf.hyp0 : (le a b :: Γ) ⊢[PRAAx] le a b)
    have hR2 := isLt_of_le (Prf.hyp0 : (le a b :: Γ) ⊢[PRAAx] le a b)
    exact hL.eqTrans ((ipra_add_zero a).eqSymm.eqTrans (congrAdd hR1.eqSymm hR2.eqSymm))

/-- Bounded-sum body `minNat (f(i, x)) B` for a parameter `pairT x B` (`var 1`). -/
def truncBody (f : PTm 2) : PTm 2 :=
  minNat (inst2 f (var 0) (fstT (var 1))) (sndT (var 1))

private theorem truncBody_at (f : PTm 2) (i x B : PTm n) :
    Γ ⊢[PRAAx] inst2 (truncBody f) i (pairT x B) ≐ minNat (inst2 f i x) B := by
  have hu : inst2 (truncBody f) i (pairT x B) =
      minNat (inst2 f i (fstT (pairT x B))) (sndT (pairT x B)) := by
    simp only [inst2, truncBody, subst_minNat, subst_sndT, Syn.subst_subst]
    congr 2
    funext k
    fin_cases k <;> simp
  rw [hu]
  exact minNat_congr (congrInst2 f (.eqRefl i) (fst_pair x B)) (snd_pair x B)

/-- Layer-indicator body `isLt k (f(i, x))` (`1` iff `f(i, x) ≥ k + 1`) for `pairT x k`. -/
def layerRowBody (f : PTm 2) : PTm 2 :=
  isLt (sndT (var 1)) (inst2 f (var 0) (fstT (var 1)))

private theorem layerRowBody_at (f : PTm 2) (i x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (layerRowBody f) i (pairT x k) ≐ isLt k (inst2 f i x) := by
  have hu : inst2 (layerRowBody f) i (pairT x k) =
      isLt (sndT (pairT x k)) (inst2 f i (fstT (pairT x k))) := by
    simp only [inst2, layerRowBody, subst_isLt, subst_sndT, Syn.subst_subst]
    congr 2
    funext j
    fin_cases j <;> simp
  rw [hu]
  exact isLt_congr (snd_pair x k) (congrInst2 f (.eqRefl i) (fst_pair x k))

/-- Layer count `#{i < M : f(i, x) ≥ k + 1}`. -/
def layerCount (f : PTm 2) (M x k : PTm n) : PTm n :=
  ap2 (sumF (layerRowBody f)) M (pairT x k)

ipra_subst layerCount [subst_ap2, subst_pairT]

private theorem layerCount_congr {f : PTm 2} {M M' x x' k k' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hx : Γ ⊢[PRAAx] x ≐ x') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] layerCount f M x k ≐ layerCount f M' x' k' := by
  ipra_congr (layerCount f (var 0) (var 1) (var 2) : PTm 3) with [hM, hx, hk] using [subst_layerCount]

/-- Outer sum body evaluating `layerCount f M x k` at layer index `k` (`var 0`) and `pairT M x`. -/
def layerCountBody (f : PTm 2) : PTm 2 :=
  layerCount f (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Sum of layer counts `∑_{k < B} #{i < M : f(i, x) ≥ k + 1}`. -/
def layerCountSum (f : PTm 2) (M x B : PTm n) : PTm n :=
  ap2 (sumF (layerCountBody f)) B (pairT M x)

ipra_subst layerCountSum [subst_ap2, subst_pairT]

private theorem layerCountBody_at (f : PTm 2) (M x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (layerCountBody f) k (pairT M x) ≐ layerCount f M x k := by
  have hu : inst2 (layerCountBody f) k (pairT M x) =
      layerCount f (fstT (pairT M x)) (sndT (pairT M x)) k := by
    simp only [inst2, layerCountBody, subst_layerCount, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hu]
  exact layerCount_congr (fst_pair M x) (snd_pair M x) (.eqRefl k)

/-- `p`-adic valuation exponent `natVal p (cell S j j)` body for `pairT p S`. -/
def smithDiagExpBody : PTm 2 :=
  natVal (fstT (var 1)) (cell (sndT (var 1)) (var 0) (var 0))

private theorem smithDiagExpBody_at (p S j : PTm n) :
    Γ ⊢[PRAAx] inst2 smithDiagExpBody j (pairT p S) ≐ natVal p (cell S j j) := by
  have hu : inst2 smithDiagExpBody j (pairT p S) =
      natVal (fstT (pairT p S)) (cell (sndT (pairT p S)) j j) := by
    simp only [inst2, smithDiagExpBody, subst_natVal, subst_fstT, subst_cell, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hu]
  exact natVal_congr (fst_pair p S) (cell_congr (snd_pair p S) (.eqRefl j) (.eqRefl j))

/-- Double-counting identity for truncated sums (`rh_price.tex` §359, §361):
`∑_{i < M} minNat (f(i, x)) B = ∑_{k < B} #{i < M : f(i, x) ≥ k + 1}`. -/
theorem sum_min_eq_sum_layerCount (f : PTm 2) (M x B : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (truncBody f)) M (pairT x B) ≐ layerCountSum f M x B := by
  let invB : BFm (n + 1) :=
    .eq (ap2 (sumF (truncBody f)) (Syn.shift M) (pairT (Syn.shift x) (var 0)))
      (layerCountSum f (Syn.shift M) (Syn.shift x) (var 0))
  have hall : Γ ⊢[PRAAx] .all (formula invB) := by
    refine induction_of_formula invB (rfl : formula invB =
        (ap2 (sumF (truncBody f)) (Syn.shift M) (pairT (Syn.shift x) (var 0)) ≐
          layerCountSum f (Syn.shift M) (Syn.shift x) (var 0))) ?_ ?_
    · simp only [invB, formula, BFm.eq, Fm.subst_eq, subst_ap2, subst_pairT, subst_layerCountSum,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hL0 : Γ ⊢[PRAAx] ap2 (sumF (truncBody f)) M (pairT x zero) ≐ zero := by
        refine sum_zero_of_bounded (truncBody f) (pairT x zero) M (.allI (.impI ?_))
        have h1 := truncBody_at (Γ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift)
          f (var 0) (Syn.shift x) zero
        simpa only [Fm.shift, Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_zero] using
          h1.eqTrans (minNat_zero_right _)
      have hR0 : Γ ⊢[PRAAx] layerCountSum f M x zero ≐ zero :=
        sum_zero (layerCountBody f) (pairT M x)
      exact hL0.eqTrans hR0.eqSymm
    · have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
        intro t
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
              Syn.subst (fun i => Syn.repl (succ (var 0)) i.succ) t := Syn.subst_shift _ t
          _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
      let M₁ := Syn.shift M; let x₁ := Syn.shift x
      let Δ := (ap2 (sumF (truncBody f)) M₁ (pairT x₁ (var 0)) ≐
        layerCountSum f M₁ x₁ (var 0)) :: Γ.map Fm.shift
      have hcongr : Δ ⊢[PRAAx] ap2 (sumF (truncBody f)) M₁ (pairT x₁ (succ (var 0))) ≐
          ap2 (sumF (addBody (truncBody f) (layerRowBody f))) M₁ (pairT x₁ (var 0)) := by
        refine sum_congr_bounded (truncBody f) (addBody (truncBody f) (layerRowBody f))
          (pairT x₁ (succ (var 0))) (pairT x₁ (var 0)) M₁ (.allI (.impI ?_))
        let Δi := lt (var 0) (Syn.shift M₁) :: Δ.map Fm.shift
        have hx₁S : Syn.shift (pairT x₁ (succ (var 0))) =
            pairT (Syn.shift x₁) (succ (Syn.shift (var 0))) := by
          simp only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ]
        have hx₁ : Syn.shift (pairT x₁ (var 0)) = pairT (Syn.shift x₁) (Syn.shift (var 0)) := by
          simp only [Syn.shift, subst_pairT]
        have hL : Δi ⊢[PRAAx] inst2 (truncBody f) (var 0) (pairT (Syn.shift x₁) (succ (Syn.shift (var 0)))) ≐
            minNat (inst2 f (var 0) (Syn.shift x₁)) (succ (Syn.shift (var 0))) :=
          truncBody_at f (var 0) (Syn.shift x₁) (succ (Syn.shift (var 0)))
        have hSucc := minNat_succ_right (Γ := Δi) (inst2 f (var 0) (Syn.shift x₁)) (Syn.shift (var 0))
        have hR1 : Δi ⊢[PRAAx] inst2 (truncBody f) (var 0) (pairT (Syn.shift x₁) (Syn.shift (var 0))) ≐
            minNat (inst2 f (var 0) (Syn.shift x₁)) (Syn.shift (var 0)) :=
          truncBody_at f (var 0) (Syn.shift x₁) (Syn.shift (var 0))
        have hR2 : Δi ⊢[PRAAx] inst2 (layerRowBody f) (var 0) (pairT (Syn.shift x₁) (Syn.shift (var 0))) ≐
            isLt (Syn.shift (var 0)) (inst2 f (var 0) (Syn.shift x₁)) :=
          layerRowBody_at f (var 0) (Syn.shift x₁) (Syn.shift (var 0))
        have haddEq : Δi ⊢[PRAAx]
            inst2 (addBody (truncBody f) (layerRowBody f)) (var 0) (pairT (Syn.shift x₁) (Syn.shift (var 0))) ≐
            inst2 (truncBody f) (var 0) (pairT (Syn.shift x₁) (Syn.shift (var 0))) +
              inst2 (layerRowBody f) (var 0) (pairT (Syn.shift x₁) (Syn.shift (var 0))) := by
          rw [inst2_addBody]; exact .eqRefl _
        rw [hx₁S, hx₁]
        exact hL.eqTrans (hSucc.eqTrans ((congrAdd hR1.eqSymm hR2.eqSymm).eqTrans haddEq.eqSymm))
      have hAddSplit : Δ ⊢[PRAAx]
          ap2 (sumF (addBody (truncBody f) (layerRowBody f))) M₁ (pairT x₁ (var 0)) ≐
          ap2 (sumF (truncBody f)) M₁ (pairT x₁ (var 0)) + layerCount f M₁ x₁ (var 0) :=
        sum_add (truncBody f) (layerRowBody f) M₁ (pairT x₁ (var 0))
      have hRhs : Δ ⊢[PRAAx] layerCountSum f M₁ x₁ (succ (var 0)) ≐
          layerCountSum f M₁ x₁ (var 0) + layerCount f M₁ x₁ (var 0) :=
        (sum_succ' (layerCountBody f) (var 0) (pairT M₁ x₁)).eqTrans
          (congrAdd (.eqRefl _) (layerCountBody_at f M₁ x₁ (var 0)))
      have hstep : Δ ⊢[PRAAx] ap2 (sumF (truncBody f)) M₁ (pairT x₁ (succ (var 0))) ≐
          layerCountSum f M₁ x₁ (succ (var 0)) :=
        (hcongr.eqTrans hAddSplit).eqTrans ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans hRhs.eqSymm)
      simpa only [invB, formula, BFm.eq, Fm.subst_eq, subst_ap2, subst_pairT, subst_layerCountSum,
        hrepl M, hrepl x, Syn.subst_var, Syn.repl_zero] using hstep
  have hInst := hall.allE B
  simpa only [invB, formula, BFm.eq, Fm.subst_eq, subst_ap2, subst_pairT, subst_layerCountSum,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hInst

/-- If `f(i, x) ≤ B` for all `i < M`, then `∑_{i < M} f(i, x) = layerCountSum f M x B`
(`rh_price.tex` §359). -/
theorem sum_eq_sum_layerCount (f : PTm 2) (M x B : PTm n)
    (hB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] ap2 (sumF f) M x ≐ layerCountSum f M x B := by
  have hcb : Γ ⊢[PRAAx] ap2 (sumF f) M x ≐ ap2 (sumF (truncBody f)) M (pairT x B) := by
    refine sum_congr_bounded f (truncBody f) x (pairT x B) M (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have hxB : Syn.shift (pairT x B) = pairT (Syn.shift x) (Syn.shift B) := by
      simp only [Syn.shift, subst_pairT]
    have hallE : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M) ⟶
        le (inst2 f (var 0) (Syn.shift x)) (Syn.shift B) := by
      simpa only [Δ, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le, subst_inst2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using hB.shift.wk.allE (var 0)
    have hle := Prf.impE hallE Prf.hyp0
    have hmin := (minNat_eq_left hle).eqSymm.eqTrans (truncBody_at f (var 0) (Syn.shift x) (Syn.shift B)).eqSymm
    simpa only [hxB] using hmin
  exact hcb.eqTrans (sum_min_eq_sum_layerCount f M x B)

/-- Bounded torsion-length truncation equivalence (`rh_price.tex` §361):
`∑_{i < M} f(i, x) ≤ b ↔ ∑_{i < M} min(f(i, x), b + 1) ≤ b`. -/
theorem sum_le_iff_trunc_le (f : PTm 2) (M x b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (le (ap2 (sumF f) M x) b)
      (le (ap2 (sumF (truncBody f)) M (pairT x (succ b))) b) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hsumLe : (le (ap2 (sumF f) M x) b :: Γ) ⊢[PRAAx]
        le (ap2 (sumF (truncBody f)) M (pairT x (succ b))) (ap2 (sumF f) M x) := by
      refine sum_le_params (truncBody f) f (pairT x (succ b)) x M (.allI (.impI ?_))
      let Δ := lt (var 0) (Syn.shift M) :: (le (ap2 (sumF f) M x) b :: Γ).map Fm.shift
      have hxS : Syn.shift (pairT x (succ b)) = pairT (Syn.shift x) (succ (Syn.shift b)) := by
        simp only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ]
      have ht := truncBody_at (Γ := Δ) f (var 0) (Syn.shift x) (succ (Syn.shift b))
      have hminLe : Δ ⊢[PRAAx] le (minNat (inst2 f (var 0) (Syn.shift x)) (succ (Syn.shift b)))
          (inst2 f (var 0) (Syn.shift x)) := by
        refine .orE (lt_or_le (inst2 f (var 0) (Syn.shift x)) (succ (Syn.shift b))) ?_ ?_
        · exact le_congr (minNat_eq_left (le_of_lt Prf.hyp0)).eqSymm (.eqRefl _) (le_refl _)
        · exact le_congr (minNat_eq_right Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
      rw [hxS]
      exact le_congr ht.eqSymm (.eqRefl _) hminLe
    exact le_trans hsumLe Prf.hyp0
  · let Δ := le (ap2 (sumF (truncBody f)) M (pairT x (succ b))) b :: Γ
    have hcb : Δ ⊢[PRAAx] ap2 (sumF f) M x ≐ ap2 (sumF (truncBody f)) M (pairT x (succ b)) := by
      refine sum_congr_bounded f (truncBody f) x (pairT x (succ b)) M (.allI (.impI ?_))
      let Δi := lt (var 0) (Syn.shift M) :: Δ.map Fm.shift
      have hxS : Syn.shift (pairT x (succ b)) = pairT (Syn.shift x) (succ (Syn.shift b)) := by
        simp only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ]
      have ht := truncBody_at (Γ := Δi) f (var 0) (Syn.shift x) (succ (Syn.shift b))
      have hterm : Δi ⊢[PRAAx] le (inst2 (truncBody f) (var 0) (Syn.shift (pairT x (succ b))))
          (ap2 (sumF (truncBody f)) (Syn.shift M) (Syn.shift (pairT x (succ b)))) :=
        term_le_sum (truncBody f) Prf.hyp0
      have hsumLe : Δi ⊢[PRAAx] le (ap2 (sumF (truncBody f)) (Syn.shift M) (Syn.shift (pairT x (succ b))))
          (Syn.shift b) := by
        simpa only [Δi, Δ, Fm.shift, subst_le, subst_ap2, Syn.shift] using
          (Prf.hyp0 : Δ ⊢[PRAAx] _).shift.wk
      have hminLe : Δi ⊢[PRAAx] le (minNat (inst2 f (var 0) (Syn.shift x)) (succ (Syn.shift b)))
          (Syn.shift b) := by
        rw [hxS] at hterm hsumLe
        exact le_congr ht (.eqRefl _) (le_trans hterm hsumLe)
      have hle_b : Δi ⊢[PRAAx] le (inst2 f (var 0) (Syn.shift x)) (Syn.shift b) := by
        refine .orE (lt_or_le (Syn.shift b) (inst2 f (var 0) (Syn.shift x))) ?_ Prf.hyp0
        have hsuccEq := minNat_eq_right (Prf.hyp0 : (lt (Syn.shift b) (inst2 f (var 0) (Syn.shift x)) :: Δi) ⊢[PRAAx] _)
        have hcontr := le_congr hsuccEq (.eqRefl _) hminLe.wk
        exact .botE _ (lt_irrefl (Syn.shift b) Fm.bot hcontr)
      have hminEq := minNat_eq_left (le_trans hle_b (le_succ_self (Syn.shift b)))
      rw [hxS]
      exact hminEq.eqSymm.eqTrans ht.eqSymm
    exact le_congr hcb.eqSymm (.eqRefl b) Prf.hyp0

/-- Bounded torsion-length layer-count equivalence (`rh_price.tex` §359, §361):
`∑_{i < M} f(i, x) ≤ b ↔ layerCountSum f M x (succ b) ≤ b`. -/
theorem sum_le_iff_layerCount_le (f : PTm 2) (M x b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (le (ap2 (sumF f) M x) b) (le (layerCountSum f M x (succ b)) b) := by
  have h1 := sum_le_iff_trunc_le (Γ := Γ) f M x b
  have heq := sum_min_eq_sum_layerCount (Γ := Γ) f M x (succ b)
  exact .andI (.impI (le_congr heq.wk (.eqRefl _) (h1.wk.iffMp Prf.hyp0)))
    (.impI (h1.wk.iffMpr (le_congr heq.wk.eqSymm (.eqRefl _) Prf.hyp0)))

private theorem diagValSum_eq_ofNat_sum (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hInt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      integral (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))))
    (hnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] ZT.eq (diagValSum p S m) (ZT.ofNat (ap2 (sumF smithDiagExpBody) m (pairT p S))) := by
  let p₁ := Syn.shift p; let S₁ := Syn.shift S; let m₁ := Syn.shift m
  let invFm : Fm PTm (n + 1) := le (var 0) m₁ ⟶
    ZT.eq (diagValSum p₁ S₁ (var 0)) (ZT.ofNat (ap2 (sumF smithDiagExpBody) (var 0) (pairT p₁ S₁)))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial) [invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, ZT.subst_eq,
      subst_diagValSum, ZT.subst_ofNat, subst_ap2, subst_pairT]
    · refine .impI ?_
      have hs0 : (le zero m :: Γ) ⊢[PRAAx] ap2 (sumF smithDiagExpBody) zero (pairT p S) ≐ zero :=
        sum_zero smithDiagExpBody (pairT p S)
      refine ZT.derive ?_
      rw [toZ_diagValSum_zero, ZT.toZ_ofNat]
      simp only [natEq hs0, Q.mk_zero, map_zero, _root_.sub_zero]
    · refine .impI ?_
      let Δ := le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ S₁ (succ (var 0)))
        (ZT.ofNat (ap2 (sumF smithDiagExpBody) (succ (var 0)) (pairT p₁ S₁)))
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
      have hlt : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ S₁ (var 0))
          (ZT.ofNat (ap2 (sumF smithDiagExpBody) (var 0) (pairT p₁ S₁))) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hcellInt : Δ ⊢[PRAAx] integral p₁ (cell S₁ (var 0) (var 0)) := by
        have h1 : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ integral p₁ (cell S₁ (var 0) (var 0)) := by
          simpa only [Δ, p₁, S₁, m₁, Fm.shift, Fm.subst_imp, subst_lt, subst_integral,
            subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
            RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
            hInt.shift.wk.wk.allE (var 0)
        exact Prf.impE h1 hlt
      have hcellNz : Δ ⊢[PRAAx] nonzero (cell S₁ (var 0) (var 0)) := by
        have h1 : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ nonzero (cell S₁ (var 0) (var 0)) := by
          simpa only [Δ, S₁, m₁, Fm.shift, Fm.subst_imp, subst_lt, subst_nonzero,
            subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
            RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using
            hnz.shift.wk.wk.allE (var 0)
        exact Prf.impE h1 hlt
      have hvNat := natVal_eq_value hp₁ hcellInt hcellNz
      have hsSucc : Δ ⊢[PRAAx] ap2 (sumF smithDiagExpBody) (succ (var 0)) (pairT p₁ S₁) ≐
          ap2 (sumF smithDiagExpBody) (var 0) (pairT p₁ S₁) + natVal p₁ (cell S₁ (var 0) (var 0)) :=
        (sum_succ' smithDiagExpBody (var 0) (pairT p₁ S₁)).eqTrans
          (congrAdd (.eqRefl _) (smithDiagExpBody_at p₁ S₁ (var 0)))
      refine ZT.derive ?_
      have eih := ZT.toZ_eq hih
      have ev := ZT.toZ_eq hvNat
      have es := natEq hsSucc
      rw [toZ_diagValSum_succ, eih]
      simp only [ZT.toZ, ZT.ofNat, Q.mk_add, Q.mk_zero, map_add, map_zero, _root_.sub_zero] at ev es ⊢
      linear_combination -ev - es
  have hInst : Γ ⊢[PRAAx] le m m ⟶
      ZT.eq (diagValSum p S m) (ZT.ofNat (ap2 (sumF smithDiagExpBody) m (pairT p S))) := by
    simpa only [invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum,
      ZT.subst_ofNat, subst_ap2, subst_pairT, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE m
  exact Prf.impE hInst (le_refl m)

private theorem diagValSum_subMat_zero (p S N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (diagValSum p (subMat S zero zero N N) N) (diagValSum p S N) := by
  let p₁ := Syn.shift p; let S₁ := Syn.shift S; let N₁ := Syn.shift N
  let T₁ := subMat S₁ zero zero N₁ N₁
  let invFm : Fm PTm (n + 1) := le (var 0) N₁ ⟶
    ZT.eq (diagValSum p₁ T₁ (var 0)) (diagValSum p₁ S₁ (var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial) [invFm, T₁, p₁, S₁, N₁, Fm.subst_imp, subst_le, ZT.subst_eq,
      subst_diagValSum, subst_subMat, ConciseIPRA.PTm.subst_zero]
    · refine .impI ?_
      refine ZT.derive ?_
      rw [toZ_diagValSum_zero, toZ_diagValSum_zero]
    · refine .impI ?_
      let Δ := le (succ (var 0)) N₁ :: invFm :: Γ.map Fm.shift
      change Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ T₁ (succ (var 0))) (diagValSum p₁ S₁ (succ (var 0)))
      have hlt : Δ ⊢[PRAAx] lt (var 0) N₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ T₁ (var 0)) (diagValSum p₁ S₁ (var 0)) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hcell := subMat_zero_at S₁ N₁ N₁ (var 0) (var 0) hlt hlt
      have hv := value_eq_congr (.eqRefl p₁) hcell
      refine ZT.derive ?_
      rw [toZ_diagValSum_succ, toZ_diagValSum_succ, ZT.toZ_eq hih, ZT.toZ_eq hv]
  have hInst : Γ ⊢[PRAAx] le N N ⟶
      ZT.eq (diagValSum p (subMat S zero zero N N) N) (diagValSum p S N) := by
    simpa only [invFm, T₁, p₁, S₁, N₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum,
      subst_subMat, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE N
  exact Prf.impE hInst (le_refl N)

/-- For a `p`-integral full-column-rank matrix `T` (`M × N`, `N ≤ M`), `rowLatticeVal p T M N`
equals the integral Smith diagonal valuation sum `diagValSum p (smithS p T M N) N`, as well as
the nonnegative natural sum of elementary exponents `natVal p (cell (smithS p T M N) j j)`, and
every diagonal entry `j < N` is nonzero. -/
theorem rowLatticeVal_eq_diagValSum_smithS (p T M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hT : Γ ⊢[PRAAx] integralRect p T M N) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N) :
    Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T M N) (diagValSum p (smithS p T M N) N) ⋏
      ZT.eq (rowLatticeVal p T M N)
        (ZT.ofNat (ap2 (sumF smithDiagExpBody) N (pairT p (smithS p T M N)))) ⋏
      .all (lt (var 0) (Syn.shift N) ⟶
        nonzero (cell (Syn.shift (smithS p T M N)) (var 0) (var 0))) := by
  let S := smithS p T M N
  let L := smithL p T M N
  let Linv := smithLinv p T M N
  let Rmat := smithR p T M N
  let Rinv := smithRinv p T M N
  let Ltop := subMat L zero zero N M
  let Stop := subMat S zero zero N N
  let B := matMul Stop Rinv N N N
  have hUL := local_smith_unimodular_left p T M N hp hT
  have hUR := local_smith_unimodular_right p T M N hp hT
  have hSInt := local_smith_integral p T M N hp hT
  have hfac := local_smith_factorization p T M N hp hT
  have hLInt := hUL.andE₁
  have hLinvInt := hUL.andE₂.andE₁
  have hLinvL := hUL.andE₂.andE₂.andE₂
  have hRInt := hUR.andE₁
  have hRinvInt := hUR.andE₂.andE₁
  have hRRinv := hUR.andE₂.andE₂.andE₁
  have hRinvR := hUR.andE₂.andE₂.andE₂
  have hLT : Γ ⊢[PRAAx] matEq (matMul L T M M N) (matMul S Rinv M N N) M N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul L T M M N) M N)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul L T M M N) M N N (matEq_symm hRRinv)
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul L T M M N) Rmat Rinv M N N N)
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv M N N (matEq_symm hfac)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  have hLB_sub : Γ ⊢[PRAAx] matEq (matMul Ltop T N M N) B N N := by
    have q1 := matMul_subMat_rows L T zero N M M N (le_congr (ipra_zero_add N).eqSymm (.eqRefl M) hNM)
    have q2 := matMul_subMat_rows S Rinv zero N M N N (le_congr (ipra_zero_add N).eqSymm (.eqRefl M) hNM)
    have q3 := matEq_subMat_zero N N M N hNM (le_refl N) hLT
    exact matEq_trans q1 (matEq_trans q3 (matEq_symm q2))
  have hzS : Γ ⊢[PRAAx] zeroRowsFrom S N M N := by
    refine zeroRowsFrom_intro S N M N ?_
    let p₂ := Syn.shift (Syn.shift p); let T₂ := Syn.shift (Syn.shift T)
    let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
    let Δ := lt (var 0) N₂ :: le N₂ (var 1) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk.wk
    have hT₂ : Δ ⊢[PRAAx] integralRect p₂ T₂ M₂ N₂ := by
      simpa only [Δ, p₂, T₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hT.shift.shift.wk.wk.wk
    have hne : Δ ⊢[PRAAx] neg ((var 1 : PTm (n + 2)) ≐ var 0) :=
      .impI (lt_irrefl (var 0) Fm.bot (lt_congr (.eqRefl _) Prf.hyp0 (lt_of_lt_of_le Prf.hyp0.wk Prf.hyp1.wk)))
    have res := local_smith_off_diag_zero p₂ T₂ M₂ N₂ (var 1) (var 0) hp₂ hT₂ Prf.hyp1.wk Prf.hyp0 hne
    simpa only [Δ, p₂, T₂, M₂, N₂, S, Syn.shift, subst_smithS] using res
  have hT_fac : Γ ⊢[PRAAx] matEq T (matMul (subMat Linv zero zero M N) B M N N) M N := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_left T M N)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left T M M N (matEq_symm hLinvL)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc Linv L T M M M N
    have q4 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv M M N hLT
    have q5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Linv S Rinv M M N N)
    have q6 := matMul_congr_left Rinv M N N (matMul_zeroTail_eq_leftCols Linv S M N M N hNM hzS)
    have q7 : Γ ⊢[PRAAx] _ := matMul_assoc (subMat Linv zero zero M N) Stop Rinv M N N N
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 (matEq_trans q5 (matEq_trans q6 q7)))))
  let Qmat := matMul (rowBasisCoord p T M N) (subMat Linv zero zero M N) N M N
  have hQInt : Γ ⊢[PRAAx] integralRect p Qmat N N :=
    integralRect_matMul p (rowBasisCoord p T M N) (subMat Linv zero zero M N) N M N hp
      (rowBasisCoord_integral p T M N hp hNM)
      (integralRect_subMat_zero p Linv M N M M (le_refl M) hNM hLinvInt)
  have hLtopInt : Γ ⊢[PRAAx] integralRect p Ltop N M :=
    integralRect_subMat_zero p L N M M M hNM (le_refl M) hLInt
  have hRB_eq : Γ ⊢[PRAAx] matEq (rowBasis p T M N) (matMul Qmat B N N N) N N := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_right (rowBasisCoord p T M N) N M N hT_fac
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (rowBasisCoord p T M N) (subMat Linv zero zero M N) B N M N N)
    exact matEq_trans q1 q2
  have hRB := rowBasis_det_val p T M N hp hNM hrank
  have hdetRB_eq := rationalEq_trans (determinant_congr_matEq _ _ N hRB_eq)
    (determinant_matMul (Γ := Γ) Qmat B N)
  have hnzQB := nonzero_of_rationalEq hRB.andE₁ (rationalEq_symm hdetRB_eq)
  have hnzQ := ((nonzero_multiply_iff (determinant Qmat N) (determinant B N)).iffMp hnzQB).andE₁
  have hnzB := ((nonzero_multiply_iff (determinant Qmat N) (determinant B N)).iffMp hnzQB).andE₂
  have hmulQB := value_multiply p (determinant Qmat N) (determinant B N) hp hnzQ hnzB
  have hcRB := congr_value p (determinant (rowBasis p T M N) N)
    (multiply (determinant Qmat N) (determinant B N)) hp hmulQB.andE₁ hdetRB_eq
  have hQ_nonneg := integral_nonnegative p Qmat N hp (integralMatrix_of_integralRect hQInt)
  have hB_le : Γ ⊢[PRAAx] zle (value p (determinant B N)) (rowLatticeVal p T M N) := by
    refine zle_congr
      (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add]))
      (ZT.derive ?_)
      (zle_add hQ_nonneg (zle_refl (value p (determinant B N))))
    have e0 := ZT.toZ_eq hmulQB.andE₂
    have e1 := ZT.toZ_eq hcRB.andE₂
    have e2 := ZT.toZ_eq hRB.andE₂
    rw [← e0, ← e1, e2]
  have hnzLT : Γ ⊢[PRAAx] nonzero (determinant (matMul Ltop T N M N) N) :=
    nonzero_of_rationalEq hnzB (determinant_congr_matEq _ _ N hLB_sub)
  have hLower := (rowLatticeVal_le_of_integral_comb p T Ltop M N hp hNM hLtopInt hnzLT).andE₂
  have hcLB := congr_value p (determinant (matMul Ltop T N M N) N) (determinant B N) hp hnzB
    (determinant_congr_matEq _ _ N hLB_sub)
  have hle_B : Γ ⊢[PRAAx] zle (rowLatticeVal p T M N) (value p (determinant B N)) :=
    zle_congr (zt_eq_refl _) hcLB.andE₂ hLower
  have hB_val : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T M N) (value p (determinant B N)) :=
    zle_antisymm hle_B hB_le
  have hRinv_unit := unimodular_det_unit p Rinv Rmat N hp
    (.andI hRinvInt (.andI hRInt (.andI hRinvR hRRinv)))
  have hdetB_eq := determinant_matMul (Γ := Γ) Stop Rinv N
  have hnzSR := nonzero_of_rationalEq hnzB (rationalEq_symm hdetB_eq)
  have hnzStop := ((nonzero_multiply_iff (determinant Stop N) (determinant Rinv N)).iffMp hnzSR).andE₁
  have hmulSR := value_multiply p (determinant Stop N) (determinant Rinv N) hp hnzStop hRinv_unit.andE₁
  have hcB := congr_value p (determinant B N) (multiply (determinant Stop N) (determinant Rinv N))
    hp hmulSR.andE₁ hdetB_eq
  have hStop_val : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T M N) (value p (determinant Stop N)) := by
    refine ZT.derive ?_
    have e0 := ZT.toZ_eq hB_val
    have e1 := ZT.toZ_eq hcB.andE₂
    have e2 := ZT.toZ_eq hmulSR.andE₂
    have e3 := ZT.toZ_eq hRinv_unit.andE₂
    rw [e0, e1, e2, ZT.toZ_add, e3, ZT.toZ_ofNat]
    simp only [Q.mk_zero, map_zero, _root_.add_zero]
  have hdiagStop : Γ ⊢[PRAAx] isDiagMat Stop N := by
    refine isDiagMat_intro Stop N ?_
    let p₂ := Syn.shift (Syn.shift p); let T₂ := Syn.shift (Syn.shift T)
    let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
    let Δ := neg (var 1 ≐ var 0) :: lt (var 0) N₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk.wk
    have hT₂ : Δ ⊢[PRAAx] integralRect p₂ T₂ M₂ N₂ := by
      simpa only [Δ, p₂, T₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hT.shift.shift.wk.wk.wk
    have hNM₂ : Δ ⊢[PRAAx] le N₂ M₂ := by
      simpa only [Δ, N₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
        hNM.shift.shift.wk.wk.wk
    have hsub : Δ ⊢[PRAAx] _ :=
      subMat_zero_at (smithS p₂ T₂ M₂ N₂) N₂ N₂ (var 1) (var 0)
        (Prf.hyp1.wk : Δ ⊢[PRAAx] _) (Prf.hyp1 : Δ ⊢[PRAAx] _)
    have h0 := local_smith_off_diag_zero p₂ T₂ M₂ N₂ (var 1) (var 0) hp₂ hT₂
      (lt_of_lt_of_le Prf.hyp1.wk hNM₂) Prf.hyp1 Prf.hyp0
    simpa only [Δ, Stop, S, p₂, T₂, M₂, N₂, Syn.shift, subst_subMat, subst_smithS,
      ConciseIPRA.PTm.subst_zero] using rationalEq_trans (rationalEq_of_eq hsub) h0
  have hnzStopAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (cell (Syn.shift Stop) (var 0) (var 0))) := by
    have hprod := nonzero_of_rationalEq hnzStop (rationalEq_symm (determinant_diag_eq_prod Stop N hdiagStop))
    exact (diagProd_nonzero_iff Stop N).iffMp hprod
  have hnzSAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let N₁ := Syn.shift N; let S₁ := Syn.shift S; let Stop₁ := subMat S₁ zero zero N₁ N₁
    let Δ := lt (var 0) N₁ :: Γ.map Fm.shift
    have hStop₁Eq : Syn.shift Stop = Stop₁ := by
      simp only [Stop, Stop₁, S₁, N₁, Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero]
    have hallE : Δ ⊢[PRAAx] lt (var 0) N₁ ⟶ nonzero (cell (Syn.shift Stop) (var 0) (var 0)) := by
      simpa only [Δ, N₁, Fm.shift, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_succ_eq_shift] using hnzStopAll.shift.wk.allE (var 0)
    rw [hStop₁Eq] at hallE
    have hcell : Δ ⊢[PRAAx] _ := subMat_zero_at S₁ N₁ N₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0
    have hnzC := Prf.impE hallE Prf.hyp0
    exact nonzero_of_rationalEq hnzC (rationalEq_of_eq hcell.eqSymm)
  have hStopDV := (determinant_diag_val p Stop N hp hdiagStop hnzStopAll).andE₂
  have hValDiag : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T M N) (diagValSum p S N) :=
    zt_eq_trans (zt_eq_trans hStop_val hStopDV) (diagValSum_subMat_zero p S N)
  have hSDiagInt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hS₁ : Δ ⊢[PRAAx] integralRect (Syn.shift p) (Syn.shift S) (Syn.shift M) (Syn.shift N) := by
      simpa only [Δ, S, Fm.shift, subst_integralRect, Syn.shift, subst_smithS] using hSInt.shift.wk
    have hNM₁ : Δ ⊢[PRAAx] le (Syn.shift N) (Syn.shift M) := by
      simpa only [Δ, Fm.shift, subst_le, Syn.shift] using hNM.shift.wk
    exact integralRect_at hS₁ (lt_of_lt_of_le Prf.hyp0 hNM₁) Prf.hyp0
  have hValNat := zt_eq_trans hValDiag (diagValSum_eq_ofNat_sum p S N hp hSDiagInt hnzSAll)
  exact .andI hValDiag (.andI hValNat hnzSAll)

/-- Layer-count representation of `rowLatticeVal p T M N` above an upper bound `B` (`rh_price.tex` §359). -/
theorem rowLatticeVal_eq_smith_layerCount (p T M N B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hT : Γ ⊢[PRAAx] integralRect p T M N) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hB : Γ ⊢[PRAAx] zle (rowLatticeVal p T M N) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T M N)
      (ZT.ofNat (layerCountSum smithDiagExpBody N (pairT p (smithS p T M N)) B)) := by
  have hD := rowLatticeVal_eq_diagValSum_smithS p T M N hp hNM hT hrank
  have hValNat := hD.andE₂.andE₁
  have hSumLe : Γ ⊢[PRAAx] le (ap2 (sumF smithDiagExpBody) N (pairT p (smithS p T M N))) B :=
    le_of_zle_ofNat (zle_congr hValNat (.eqRefl _) hB)
  have hTermB : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 smithDiagExpBody (var 0) (Syn.shift (pairT p (smithS p T M N)))) (Syn.shift B)) := by
    refine .allI (.impI ?_)
    have ht : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        le (inst2 smithDiagExpBody (var 0) (Syn.shift (pairT p (smithS p T M N))))
          (ap2 (sumF smithDiagExpBody) (Syn.shift N) (Syn.shift (pairT p (smithS p T M N)))) :=
      term_le_sum smithDiagExpBody Prf.hyp0
    have hSL : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
        le (ap2 (sumF smithDiagExpBody) (Syn.shift N) (Syn.shift (pairT p (smithS p T M N)))) (Syn.shift B) := by
      simpa only [Fm.shift, subst_le, subst_ap2, subst_pairT, Syn.shift] using hSumLe.shift.wk
    exact le_trans ht hSL
  have hLayerEq := sum_eq_sum_layerCount smithDiagExpBody N (pairT p (smithS p T M N)) B hTermB
  refine ZT.derive ?_
  have e1 := ZT.toZ_eq hValNat
  have e2 := natEq hLayerEq
  rw [e1]
  simp only [ZT.toZ, ZT.ofNat, e2]

/-- Truncated finite-length DVR test for `rowLatticeVal p T M N ≤ b` (`rh_price.tex` §361). -/
theorem rowLatticeVal_le_iff_trunc (p T M N b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hT : Γ ⊢[PRAAx] integralRect p T M N) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N) :
    Γ ⊢[PRAAx] Fm.iff (zle (rowLatticeVal p T M N) (ZT.ofNat b))
      (le (ap2 (sumF (truncBody smithDiagExpBody)) N (pairT (pairT p (smithS p T M N)) (succ b))) b) := by
  have hValNat := (rowLatticeVal_eq_diagValSum_smithS p T M N hp hNM hT hrank).andE₂.andE₁
  have h1 : Γ ⊢[PRAAx] Fm.iff (zle (rowLatticeVal p T M N) (ZT.ofNat b))
      (le (ap2 (sumF smithDiagExpBody) N (pairT p (smithS p T M N))) b) := by
    refine .andI (.impI ?_) (.impI ?_)
    · exact le_of_zle_ofNat (zle_congr hValNat.wk (.eqRefl _) Prf.hyp0)
    · exact zle_congr (zt_eq_symm hValNat.wk) (.eqRefl _) (zle_ofNat Prf.hyp0)
  have h2 := sum_le_iff_trunc_le (Γ := Γ) smithDiagExpBody N (pairT p (smithS p T M N)) b
  exact .andI (.impI (h2.wk.iffMp (h1.wk.iffMp Prf.hyp0)))
    (.impI (h1.wk.iffMpr (h2.wk.iffMpr Prf.hyp0)))

/-- Layer-count equivalence for `rowLatticeVal p T M N ≤ b` (`rh_price.tex` §§359, 361). -/
theorem rowLatticeVal_le_iff_layerCount (p T M N b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hT : Γ ⊢[PRAAx] integralRect p T M N) (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N) :
    Γ ⊢[PRAAx] Fm.iff (zle (rowLatticeVal p T M N) (ZT.ofNat b))
      (le (layerCountSum smithDiagExpBody N (pairT p (smithS p T M N)) (succ b)) b) := by
  have h1 := rowLatticeVal_le_iff_trunc p T M N b hp hNM hT hrank
  have heq := sum_min_eq_sum_layerCount (Γ := Γ) smithDiagExpBody N
    (pairT p (smithS p T M N)) (succ b)
  exact .andI (.impI (le_congr heq.wk (.eqRefl _) (h1.wk.iffMp Prf.hyp0)))
    (.impI (h1.wk.iffMpr (le_congr heq.wk.eqSymm (.eqRefl _) Prf.hyp0)))

/-! ## Section 4: `p`-Local Adjugate and Symmetric Projection Denominator Criterion (`rh_reference.tex` §66) -/

/-- `p`-local adjugate `(det A) · A⁻¹` of an `m × m` invertible rational matrix `A`. -/
def adjMat (p A m : PTm n) : PTm n :=
  scaleMat (determinant A m) (ratSmithInv p A m) m m

ipra_subst adjMat [subst_scaleMat, subst_determinant, subst_ratSmithInv]

/-- Right adjugate identity: `A · adjMat p A m = (det A) · I_m` when `det A ≠ 0`. -/
theorem adjMat_mul_right (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul A (adjMat p A m) m m m)
      (scaleMat (determinant A m) (identityMat m) m m) m m :=
  matEq_trans (scaleMat_mul_left (determinant A m) A (ratSmithInv p A m) m m m)
    (scaleMat_congr_matEq (rationalEq_refl _) (ratSmithInv_mul_right p A m hp hdet))

/-- Left adjugate identity: `adjMat p A m · A = (det A) · I_m` when `det A ≠ 0`. -/
theorem adjMat_mul_left (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul (adjMat p A m) A m m m)
      (scaleMat (determinant A m) (identityMat m) m m) m m :=
  matEq_trans (scaleMat_mul_right (determinant A m) (ratSmithInv p A m) A m m m)
    (scaleMat_congr_matEq (rationalEq_refl _) (ratSmithInv_mul_left p A m hp hdet))

/-- The adjugate of a `p`-integral square matrix `A` with `det A ≠ 0` is `p`-integral. -/
theorem integralRect_adjMat (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A m m) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] integralRect p (adjMat p A m) m m := by
  let S := smithS p A m m
  let L := smithL p A m m
  let Rmat := smithR p A m m
  let d := determinant A m
  have hUL := local_smith_unimodular_left p A m m hp hA
  have hUR := local_smith_unimodular_right p A m m hp hA
  have hSInt := local_smith_integral p A m m hp hA
  have hInvEq : Γ ⊢[PRAAx] matEq (ratSmithInv p A m) (localSmithInv p A m) m m :=
    matInv_unique A (ratSmithInv p A m) (localSmithInv p A m) m
      (ratSmithInv_mul_left p A m hp hdet) (localSmithInv_mul_right p A m hp hA hdet)
  have hAdjEq : Γ ⊢[PRAAx] matEq (adjMat p A m)
      (matMul (matMul Rmat (scaleMat d (diagInvMat S m) m m) m m m) L m m m) m m := by
    have q1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl d) hInvEq
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_right d (matMul Rmat (diagInvMat S m) m m m) L m m m)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left L m m m (matEq_symm (scaleMat_mul_left d Rmat (diagInvMat S m) m m m))
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hSnz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0))) :=
    (local_smith_square_nonzero_iff p A m hp hA).iffMp hdet
  have hSDiagInt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      integral (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have hS₁ : Δ ⊢[PRAAx] integralRect (Syn.shift p) (Syn.shift S) (Syn.shift m) (Syn.shift m) := by
      simpa only [Δ, S, Fm.shift, subst_integralRect, Syn.shift, subst_smithS] using hSInt.shift.wk
    exact integralRect_at hS₁ Prf.hyp0 Prf.hyp0
  have hDetVal := (local_smith_square_det_val p A m hp hA hdet).andE₂
  have hSumEq := diagValSum_eq_ofNat_sum p S m hp hSDiagInt hSnz
  have hDVNat : Γ ⊢[PRAAx] ZT.eq (value p d) (ZT.ofNat (ap2 (sumF smithDiagExpBody) m (pairT p S))) :=
    zt_eq_trans hDetVal hSumEq
  have hScaledDiagInt : Γ ⊢[PRAAx] integralRect p (scaleMat d (diagInvMat S m) m m) m m := by
    refine integralRect_intro p _ m m ?_
    let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
    let m₂ := Syn.shift (Syn.shift m); let S₂ := smithS p₂ A₂ m₂ m₂
    let d₂ := determinant A₂ m₂
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hS₂Int : Δ ⊢[PRAAx] integralRect p₂ S₂ m₂ m₂ := by
      simpa only [Δ, p₂, A₂, m₂, S₂, S, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift, subst_smithS] using hSInt.shift.shift.wk.wk
    have hDVNat₂ : Δ ⊢[PRAAx] ZT.eq (value p₂ d₂)
        (ZT.ofNat (ap2 (sumF smithDiagExpBody) m₂ (pairT p₂ S₂))) := by
      simpa only [Δ, p₂, A₂, m₂, S₂, d₂, S, d, Fm.shift, List.map_map, Function.comp_apply,
        ZT.subst_eq, subst_value, subst_determinant, ZT.subst_ofNat, subst_ap2, subst_pairT,
        Syn.shift, subst_smithS] using hDVNat.shift.shift.wk.wk
    have hSnz₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
        nonzero (cell (Syn.shift S₂) (var 0) (var 0))) := by
      simpa only [Δ, p₂, A₂, m₂, S₂, S, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_all,
        Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, subst_smithS, subst_succ_eq_shift] using
        hSnz.shift.shift.wk.wk
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · let Δeq := ((var 1 : PTm (n + 2)) ≐ var 0) :: Δ
      have hallE : Δeq ⊢[PRAAx] lt (var 1) m₂ ⟶ nonzero (cell S₂ (var 1) (var 1)) := by
        simpa only [Δeq, Δ, m₂, S₂, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hSnz₂.wk.allE (var 1)
      have hSiiNz := Prf.impE hallE Prf.hyp1.wk
      have hSiiInt : Δeq ⊢[PRAAx] integral p₂ (cell S₂ (var 1) (var 1)) :=
        integralRect_at hS₂Int.wk (Prf.hyp1.wk : Δeq ⊢[PRAAx] _) Prf.hyp1.wk
      have hterm : Δeq ⊢[PRAAx] le (inst2 smithDiagExpBody (var 1) (pairT p₂ S₂))
          (ap2 (sumF smithDiagExpBody) m₂ (pairT p₂ S₂)) :=
        term_le_sum smithDiagExpBody Prf.hyp1.wk
      have hnatLe : Δeq ⊢[PRAAx] le (natVal p₂ (cell S₂ (var 1) (var 1)))
          (ap2 (sumF smithDiagExpBody) m₂ (pairT p₂ S₂)) :=
        le_congr (smithDiagExpBody_at p₂ S₂ (var 1)) (.eqRefl _) hterm
      have hzv : Δeq ⊢[PRAAx] zle (value p₂ (cell S₂ (var 1) (var 1))) (value p₂ d₂) :=
        zle_congr (natVal_eq_value hp₂.wk hSiiInt hSiiNz) (zt_eq_symm hDVNat₂.wk) (zle_ofNat hnatLe)
      have hat := atLeast_mono hzv (.impI (zle_refl _) : Δeq ⊢[PRAAx] atLeast p₂ (value p₂ d₂) d₂)
      have hdiv := integral_divide_of_le hp₂.wk hSiiNz hat
      have hsc : Δeq ⊢[PRAAx] cell (scaleMat d₂ (diagInvMat S₂ m₂) m₂ m₂) (var 1) (var 0) ≐
          divide d₂ (cell S₂ (var 1) (var 1)) :=
        (scaleMat_at d₂ (diagInvMat S₂ m₂) m₂ m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk).eqTrans
          (multiply_congr (.eqRefl d₂)
            ((diagMat_diag m₂ (diagInvVec S₂ m₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqTrans
              (diagInvVec_at S₂ m₂ (var 1) Prf.hyp1.wk)))
      have hint := integral_congr (.eqRefl p₂) hsc.eqSymm hdiv
      simpa only [Δeq, Δ, p₂, A₂, m₂, S₂, d₂, S, d, Syn.shift, subst_scaleMat, subst_determinant,
        subst_diagInvMat, subst_smithS] using hint
    · let Δne := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: Δ
      have hoff : Δne ⊢[PRAAx] cell (diagMat m₂ (diagInvVec S₂ m₂)) (var 1) (var 0) ≐ scalarZero :=
        diagMat_off m₂ (diagInvVec S₂ m₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have hcell0 : Δne ⊢[PRAAx] rationalEq
          (cell (scaleMat d₂ (diagInvMat S₂ m₂) m₂ m₂) (var 1) (var 0)) scalarZero :=
        rationalEq_trans (rationalEq_of_eq
          ((scaleMat_at d₂ (diagInvMat S₂ m₂) m₂ m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk).eqTrans
            (multiply_congr (.eqRefl d₂) hoff)))
          (rationalEq_of_eq (multiply_zero_right d₂))
      have hwf : Δne ⊢[PRAAx] _ :=
        wellFormedRect_at (wellFormedRect_scaleMat (Γ := Δne) d₂ (diagInvMat S₂ m₂) m₂ m₂)
          (Prf.hyp1.wk : Δne ⊢[PRAAx] _) (Prf.hyp0.wk : Δne ⊢[PRAAx] _)
      have hint := integral_of_rationalEq hp₂.wk hwf hcell0 (integral_zero p₂ hp₂.wk)
      simpa only [Δne, Δ, p₂, A₂, m₂, S₂, d₂, S, d, Syn.shift, subst_scaleMat, subst_determinant,
        subst_diagInvMat, subst_smithS] using hint
  exact integralRect_congr_matEq p (adjMat p A m) _ m m hp (wellFormedRect_scaleMat _ _ m m) hAdjEq
    (integralRect_matMul p (matMul Rmat (scaleMat d (diagInvMat S m) m m) m m m) L m m m hp
      (integralRect_matMul p Rmat (scaleMat d (diagInvMat S m) m m) m m m hp hUR.andE₁ hScaledDiagInt)
      hUL.andE₁)

/-- Fraction-field sandwich integrality criterion (`rh_reference.tex` §66):
`X · M⁻¹ · Y` (`P × Q`) is `p`-integral iff every entry of `X · adj(M) · Y` has valuation
at least `v_p(det M)`. -/
theorem inv_sandwich_integral_iff (p X M Y P m Q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant M m)) :
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (matMul (matMul X (ratSmithInv p M m) P m m) Y P m Q) P Q)
      (.all (lt (var 0) (Syn.shift P) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p))
              (determinant (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift m))))
            (cell (Syn.shift (Syn.shift
              (matMul (matMul X (adjMat p M m) P m m) Y P m Q))) (var 1) (var 0))))) := by
  let d := determinant M m
  let W := matMul (matMul X (ratSmithInv p M m) P m m) Y P m Q
  let A := matMul (matMul X (adjMat p M m) P m m) Y P m Q
  have hA_eq : Γ ⊢[PRAAx] matEq A (scaleMat d W P Q) P Q :=
    matEq_trans (matMul_congr_left Y P m Q (scaleMat_mul_left d X (ratSmithInv p M m) P m m))
      (scaleMat_mul_right d (matMul X (ratSmithInv p M m) P m m) Y P m Q)
  have hW_eq : Γ ⊢[PRAAx] matEq W (scaleMat (reciprocal d) A P Q) P Q :=
    matEq_symm (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hA_eq)
      (matEq_trans (scaleMat_scaleMat (reciprocal d) d W P Q)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left d hdet))
          (matEq_refl W P Q)) (scaleMat_one W P Q))))
  refine .andI (.impI ?_) (.impI ?_)
  · refine .allI (.impI (.allI (.impI ?_)))
    let p₂ := Syn.shift (Syn.shift p); let d₂ := determinant (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift m))
    let W₂ := Syn.shift (Syn.shift W); let A₂ := Syn.shift (Syn.shift A)
    let P₂ := Syn.shift (Syn.shift P); let Q₂ := Syn.shift (Syn.shift Q)
    let Δ := lt (var 0) Q₂ :: lt (var 1) P₂ :: (integralRect p W P Q :: Γ).map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
        subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
    have hWInt₂ : Δ ⊢[PRAAx] integralRect p₂ W₂ P₂ Q₂ := by
      simpa only [Δ, p₂, W₂, P₂, Q₂, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using (Prf.hyp0 : (integralRect p W P Q :: Γ) ⊢[PRAAx] _).shift.shift.wk.wk
    have hW0 := atLeast_zero_of_integral hp₂ (integralRect_at hWInt₂ Prf.hyp1 Prf.hyp0)
    have hdAt : Δ ⊢[PRAAx] atLeast p₂ (value p₂ d₂) d₂ := .impI (zle_refl _)
    have hmul := atLeast_congr_bound
      (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.add_zero]) :
        Δ ⊢[PRAAx] ZT.eq (value p₂ d₂) (value p₂ d₂ + ZT.ofNat zero))
      (atLeast_multiply hp₂ hdAt hW0)
    have hA_eq₂ : Δ ⊢[PRAAx] matEq A₂ (scaleMat d₂ W₂ P₂ Q₂) P₂ Q₂ := by
      simpa only [Δ, A₂, d₂, W₂, P₂, Q₂, d, Fm.shift, List.map_cons, List.map_map,
        Function.comp_apply, subst_matEq, subst_scaleMat, subst_determinant, Syn.shift] using
        hA_eq.shift.shift.wk.wk.wk
    have hCellEq := rationalEq_trans (matEq_at hA_eq₂ Prf.hyp1 Prf.hyp0)
      (rationalEq_of_eq (scaleMat_at d₂ W₂ P₂ Q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
    have hres : Δ ⊢[PRAAx] atLeast p₂ (value p₂ d₂) (cell A₂ (var 1) (var 0)) :=
      floor_of_equal p₂ (cell A₂ (var 1) (var 0)) (multiply d₂ (cell W₂ (var 1) (var 0)))
        (value p₂ d₂) hp₂ hCellEq hmul
    simpa only [Δ, p₂, d₂, A₂, P₂, Q₂, W, A, Fm.shift, List.map_cons, List.map_map,
      Function.comp_apply, subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using hres
  · refine integralRect_intro p W P Q ?_
    let p₂ := Syn.shift (Syn.shift p); let X₂ := Syn.shift (Syn.shift X)
    let M₂ := Syn.shift (Syn.shift M); let Y₂ := Syn.shift (Syn.shift Y)
    let P₂ := Syn.shift (Syn.shift P); let m₂ := Syn.shift (Syn.shift m); let Q₂ := Syn.shift (Syn.shift Q)
    let d₂ := determinant M₂ m₂; let W₂ := Syn.shift (Syn.shift W); let A₂ := Syn.shift (Syn.shift A)
    let H : Fm PTm n := .all (lt (var 0) (Syn.shift P) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
        atLeast (Syn.shift (Syn.shift p))
          (value (Syn.shift (Syn.shift p)) (determinant (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift m))))
          (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))))
    let Δ := lt (var 0) Q₂ :: lt (var 1) P₂ :: (H :: Γ).map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
        subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
    have hdet₂ : Δ ⊢[PRAAx] nonzero d₂ := by
      simpa only [Δ, d₂, d, M₂, m₂, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
        subst_nonzero, subst_determinant, Syn.shift] using hdet.shift.shift.wk.wk.wk
    have hH₂ : Δ ⊢[PRAAx]
        .all (lt (var 0) (Syn.shift P₂) ⟶
          .all (lt (var 0) (Syn.shift (Syn.shift Q₂)) ⟶
            atLeast (Syn.shift (Syn.shift p₂))
              (value (Syn.shift (Syn.shift p₂)) (determinant (Syn.shift (Syn.shift M₂)) (Syn.shift (Syn.shift m₂))))
              (cell (Syn.shift (Syn.shift A₂)) (var 1) (var 0)))) := by
      simpa only [Δ, H, p₂, M₂, m₂, A₂, P₂, Q₂, Fm.shift, List.map_cons, List.map_map,
        Function.comp_apply, Fm.subst_all, Fm.subst_imp, subst_lt, subst_atLeast, subst_value,
        subst_determinant, subst_cell, Syn.subst_var, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, up2_one, subst_succ_eq_shift] using
        (Prf.hyp0 : (H :: Γ) ⊢[PRAAx] H).shift.shift.wk.wk
    have h1 : Δ ⊢[PRAAx] lt (var 1) P₂ ⟶
        .all (lt (var 0) (Syn.shift Q₂) ⟶
          atLeast (Syn.shift p₂) (value (Syn.shift p₂) (determinant (Syn.shift M₂) (Syn.shift m₂)))
            (cell (Syn.shift A₂) (Syn.shift (var 1)) (var 0))) := by
      simpa only [Fm.subst_imp, Fm.subst_all, subst_lt, subst_atLeast, subst_value, subst_determinant,
        subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, Syn.up_zero,
        RationalMatrixAlgebra.subst_up_shift, up_inst_zero, up_inst_one, subst_succ_eq_shift] using
        hH₂.allE (var 1)
    have h2 : Δ ⊢[PRAAx] lt (var 0) Q₂ ⟶
        atLeast p₂ (value p₂ d₂) (cell A₂ (var 1) (var 0)) := by
      simpa only [d₂, Fm.subst_imp, subst_lt, subst_atLeast, subst_value, subst_determinant,
        subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        (Prf.impE h1 Prf.hyp1).allE (var 0)
    have hAat := Prf.impE h2 Prf.hyp0
    have hdiv := integral_divide_of_le hp₂ hdet₂ hAat
    have hW_eq₂ : Δ ⊢[PRAAx] matEq W₂ (scaleMat (reciprocal d₂) A₂ P₂ Q₂) P₂ Q₂ := by
      simpa only [Δ, W₂, d₂, M₂, m₂, A₂, P₂, Q₂, d, Fm.shift, List.map_cons, List.map_map,
        Function.comp_apply, subst_matEq, subst_scaleMat, subst_reciprocal, subst_determinant,
        Syn.shift] using hW_eq.shift.shift.wk.wk.wk
    have hCellEq := rationalEq_trans (matEq_at hW_eq₂ Prf.hyp1 Prf.hyp0)
      (rationalEq_of_eq ((scaleMat_at (reciprocal d₂) A₂ P₂ Q₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
        (multiply_commutative (reciprocal d₂) (cell A₂ (var 1) (var 0)))))
    have hwf := wellFormedRect_at
      (wellFormedRect_matMul (Γ := Δ) (matMul X₂ (ratSmithInv p₂ M₂ m₂) P₂ m₂ m₂) Y₂ P₂ m₂ Q₂)
      Prf.hyp1 Prf.hyp0
    have hint := integral_of_rationalEq hp₂ (by
      simpa only [W₂, W, X₂, M₂, Y₂, P₂, m₂, Q₂, p₂, Syn.shift, subst_matMul,
        subst_ratSmithInv] using hwf) hCellEq hdiv
    exact hint

/-- Scaled sandwich integrality criterion (`rh_reference.tex` §66):
`s · (X · M⁻¹ · Y)` (`P × Q`) is `p`-integral iff every entry of `s · (X · adj(M) · Y)` has
valuation at least `v_p(det M)`. -/
theorem scaled_inv_sandwich_integral_iff (p s X M Y P m Q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant M m)) :
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat s (matMul (matMul X (ratSmithInv p M m) P m m) Y P m Q) P Q) P Q)
      (.all (lt (var 0) (Syn.shift P) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p))
              (determinant (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift m))))
            (cell (Syn.shift (Syn.shift
              (scaleMat s (matMul (matMul X (adjMat p M m) P m m) Y P m Q) P Q)))
              (var 1) (var 0))))) := by
  let Inv := ratSmithInv p M m
  let Adj := adjMat p M m
  let W := matMul (matMul X Inv P m m) Y P m Q
  let Ws := matMul (matMul (scaleMat s X P m) Inv P m m) Y P m Q
  let A := matMul (matMul X Adj P m m) Y P m Q
  let As := matMul (matMul (scaleMat s X P m) Adj P m m) Y P m Q
  have hW_eq : Γ ⊢[PRAAx] matEq (scaleMat s W P Q) Ws P Q :=
    matEq_symm (matEq_trans (matMul_congr_left Y P m Q (scaleMat_mul_right s X Inv P m m))
      (scaleMat_mul_right s (matMul X Inv P m m) Y P m Q))
  have hA_eq : Γ ⊢[PRAAx] matEq (scaleMat s A P Q) As P Q :=
    matEq_symm (matEq_trans (matMul_congr_left Y P m Q (scaleMat_mul_right s X Adj P m m))
      (scaleMat_mul_right s (matMul X Adj P m m) Y P m Q))
  have hBase := inv_sandwich_integral_iff p (scaleMat s X P m) M Y P m Q hp hdet
  refine .andI (.impI ?_) (.impI ?_)
  · have hWsInt : (integralRect p (scaleMat s W P Q) P Q :: Γ) ⊢[PRAAx] integralRect p Ws P Q :=
      integralRect_congr_matEq p Ws (scaleMat s W P Q) P Q hp.wk
        (wellFormedRect_matMul (matMul (scaleMat s X P m) Inv P m m) Y P m Q)
        (matEq_symm hW_eq.wk) Prf.hyp0
    have hAll := hBase.wk.iffMp hWsInt
    refine .allI (.impI (.allI (.impI ?_)))
    let p₂ := Syn.shift (Syn.shift p); let M₂ := Syn.shift (Syn.shift M); let m₂ := Syn.shift (Syn.shift m)
    let P₂ := Syn.shift (Syn.shift P); let Q₂ := Syn.shift (Syn.shift Q)
    let s₂ := Syn.shift (Syn.shift s); let A₂ := Syn.shift (Syn.shift A); let As₂ := Syn.shift (Syn.shift As)
    let Δ := lt (var 0) Q₂ :: lt (var 1) P₂ ::
      (integralRect p (scaleMat s W P Q) P Q :: Γ).map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
        subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
    have h1 : Δ ⊢[PRAAx] lt (var 1) P₂ ⟶
        .all (lt (var 0) (Syn.shift Q₂) ⟶
          atLeast (Syn.shift p₂) (value (Syn.shift p₂) (determinant (Syn.shift M₂) (Syn.shift m₂)))
            (cell (Syn.shift As₂) (Syn.shift (var 1)) (var 0))) := by
      simpa only [Δ, p₂, M₂, m₂, P₂, Q₂, As₂, As, Fm.shift, List.map_cons, List.map_map,
        Function.comp_apply, Fm.subst_imp, Fm.subst_all, subst_lt, subst_atLeast, subst_value,
        subst_determinant, subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, up_inst_zero, up_inst_one, up2_one,
        subst_succ_eq_shift] using hAll.shift.shift.wk.wk.allE (var 1)
    have h2 : Δ ⊢[PRAAx] lt (var 0) Q₂ ⟶
        atLeast p₂ (value p₂ (determinant M₂ m₂)) (cell As₂ (var 1) (var 0)) := by
      simpa only [Fm.subst_imp, subst_lt, subst_atLeast, subst_value, subst_determinant,
        subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        (Prf.impE h1 Prf.hyp1).allE (var 0)
    have hAsAt := Prf.impE h2 Prf.hyp0
    have hA_eq₂ : Δ ⊢[PRAAx] matEq (scaleMat s₂ A₂ P₂ Q₂) As₂ P₂ Q₂ := by
      simpa only [Δ, s₂, A₂, As₂, P₂, Q₂, Fm.shift, List.map_cons, List.map_map,
        Function.comp_apply, subst_matEq, subst_scaleMat, Syn.shift] using hA_eq.shift.shift.wk.wk.wk
    have hscEq : Syn.shift (Syn.shift (scaleMat s A P Q)) = scaleMat s₂ A₂ P₂ Q₂ := by
      simp only [s₂, A₂, P₂, Q₂, Syn.shift, subst_scaleMat]
    have res : Δ ⊢[PRAAx] atLeast p₂ (value p₂ (determinant M₂ m₂)) (cell (scaleMat s₂ A₂ P₂ Q₂) (var 1) (var 0)) :=
      floor_of_equal p₂ _ _ (value p₂ (determinant M₂ m₂)) hp₂
        (matEq_at hA_eq₂ Prf.hyp1 Prf.hyp0) hAsAt
    rw [← hscEq] at res
    simpa only [Δ, p₂, M₂, m₂, P₂, Q₂, W, Fm.shift, List.map_cons, List.map_map,
      Function.comp_apply, subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using res
  · let H : Fm PTm n := .all (lt (var 0) (Syn.shift P) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
        atLeast (Syn.shift (Syn.shift p))
          (value (Syn.shift (Syn.shift p)) (determinant (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift m))))
          (cell (Syn.shift (Syn.shift (scaleMat s A P Q))) (var 1) (var 0))))
    have hAllAs : (H :: Γ) ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p)) (determinant (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift m))))
            (cell (Syn.shift (Syn.shift As)) (var 1) (var 0)))) := by
      refine .allI (.impI (.allI (.impI ?_)))
      let p₂ := Syn.shift (Syn.shift p); let M₂ := Syn.shift (Syn.shift M); let m₂ := Syn.shift (Syn.shift m)
      let P₂ := Syn.shift (Syn.shift P); let Q₂ := Syn.shift (Syn.shift Q)
      let s₂ := Syn.shift (Syn.shift s); let A₂ := Syn.shift (Syn.shift A); let As₂ := Syn.shift (Syn.shift As)
      let Δ := lt (var 0) Q₂ :: lt (var 1) P₂ :: (H :: Γ).map (Fm.shift ∘ Fm.shift)
      have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
        simpa only [Δ, p₂, Fm.shift, List.map_cons, List.map_map, Function.comp_apply,
          subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk
      have h1 : Δ ⊢[PRAAx] lt (var 1) P₂ ⟶
          .all (lt (var 0) (Syn.shift Q₂) ⟶
            atLeast (Syn.shift p₂) (value (Syn.shift p₂) (determinant (Syn.shift M₂) (Syn.shift m₂)))
              (cell (Syn.shift (scaleMat s₂ A₂ P₂ Q₂)) (Syn.shift (var 1)) (var 0))) := by
        simpa only [Δ, H, p₂, M₂, m₂, P₂, Q₂, s₂, A₂, Fm.shift, List.map_cons, List.map_map,
          Function.comp_apply, Fm.subst_imp, Fm.subst_all, subst_lt, subst_atLeast, subst_value,
          subst_determinant, subst_cell, subst_scaleMat, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, Syn.up_zero, RationalMatrixAlgebra.subst_up_shift, up_inst_zero,
          up_inst_one, up2_one, subst_succ_eq_shift] using
          (Prf.hyp0 : (H :: Γ) ⊢[PRAAx] H).shift.shift.wk.wk.allE (var 1)
      have h2 : Δ ⊢[PRAAx] lt (var 0) Q₂ ⟶
          atLeast p₂ (value p₂ (determinant M₂ m₂)) (cell (scaleMat s₂ A₂ P₂ Q₂) (var 1) (var 0)) := by
        simpa only [Fm.subst_imp, subst_lt, subst_atLeast, subst_value, subst_determinant,
          subst_cell, subst_scaleMat, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
          (Prf.impE h1 Prf.hyp1).allE (var 0)
      have hScAt := Prf.impE h2 Prf.hyp0
      have hA_eq₂ : Δ ⊢[PRAAx] matEq (scaleMat s₂ A₂ P₂ Q₂) As₂ P₂ Q₂ := by
        simpa only [Δ, s₂, A₂, As₂, P₂, Q₂, Fm.shift, List.map_cons, List.map_map,
          Function.comp_apply, subst_matEq, subst_scaleMat, Syn.shift] using hA_eq.shift.shift.wk.wk.wk
      have res : Δ ⊢[PRAAx] atLeast p₂ (value p₂ (determinant M₂ m₂)) (cell As₂ (var 1) (var 0)) :=
        floor_of_equal p₂ _ _ (value p₂ (determinant M₂ m₂)) hp₂
          (rationalEq_symm (matEq_at hA_eq₂ Prf.hyp1 Prf.hyp0)) hScAt
      simpa only [Δ, p₂, M₂, m₂, P₂, Q₂, As₂, As, Fm.shift, List.map_cons, List.map_map,
        Function.comp_apply, subst_lt, Syn.subst_var, subst_succ_eq_shift, fin_succ_zero] using res
    have hWsInt := hBase.wk.iffMpr hAllAs
    exact integralRect_congr_matEq p (scaleMat s W P Q) Ws P Q hp.wk
      (wellFormedRect_scaleMat s W P Q) hW_eq.wk hWsInt

/-- Fraction-field orthogonal/Hermitian projection `P_C = C · (Cᵀ H C)⁻¹ · Cᵀ H` onto `C` (`N × m`)
with respect to pairing `H` (`N × N`) (`rh_reference.tex` §66). -/
def symmProj (p C H N m : PTm n) : PTm n :=
  let CtH := matMul (transpose C N m) H m N N
  let G := matMul CtH C m N m
  matMul (matMul C (ratSmithInv p G m) N m m) CtH N m N

ipra_subst symmProj [subst_matMul, subst_transpose, subst_ratSmithInv]

/-- Projection property `symmProj p C H N m · C = C` whenever `det(Cᵀ H C) ≠ 0`. -/
theorem symmProj_mul_cols (p C H N m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul (transpose C N m) H m N N) C m N m) m)) :
    Γ ⊢[PRAAx] matEq (matMul (symmProj p C H N m) C N N m) C N m := by
  let CtH := matMul (transpose C N m) H m N N
  let G := matMul CtH C m N m
  have q1 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul C (ratSmithInv p G m) N m m) CtH C N m N m
  have q2 : Γ ⊢[PRAAx] _ := matMul_assoc C (ratSmithInv p G m) G N m m m
  have q3 : Γ ⊢[PRAAx] _ := matMul_congr_right C N m m (ratSmithInv_mul_left p G m hp hdetG)
  exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matMul_id_right C N m)))

/-- Symmetric projection denominator criterion (`rh_reference.tex` §66):
`p^a · P_C` is `p`-integral iff every entry of `p^a · C · adj(G) · Cᵀ H` has valuation
at least `v_p(det G)`, where `G = Cᵀ H C`. -/
theorem symmProj_den_iff_adj_div (p C H N m a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hdetG : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul (transpose C N m) H m N N) C m N m) m)) :
    let CtH := matMul (transpose C N m) H m N N
    let G := matMul CtH C m N m
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (scaleMat (ratio p a zero) (symmProj p C H N m) N N) N N)
      (.all (lt (var 0) (Syn.shift N) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
          atLeast (Syn.shift (Syn.shift p))
            (value (Syn.shift (Syn.shift p))
              (determinant (Syn.shift (Syn.shift G)) (Syn.shift (Syn.shift m))))
            (cell (Syn.shift (Syn.shift
              (scaleMat (ratio p a zero)
                (matMul (matMul C (adjMat p G m) N m m) CtH N m N) N N)))
              (var 1) (var 0))))) :=
  scaled_inv_sandwich_integral_iff p (ratio p a zero) C
    (matMul (matMul (transpose C N m) H m N N) C m N m)
    (matMul (transpose C N m) H m N N) N m N hp hdetG

/-! ## Section 5: Axiom Checks -/

#print axioms matMul_add_right
#print axioms matMul_add_left
#print axioms matNeg_eq_scaleMat
#print axioms matMul_neg_left
#print axioms matMul_neg_right
#print axioms scaleMat_add
#print axioms scaleMat_neg
#print axioms matInv_unique
#print axioms unit_add_atLeast_one
#print axioms unit_sub_atLeast_one
#print axioms subst_unitDiagOffPDiv
#print axioms unitDiagOffPDiv_integral
#print axioms unitDiagOffPDiv_diag
#print axioms unitDiagOffPDiv_off
#print axioms unitDiagOffPDiv_intro
#print axioms subst_gaussDiagOneStep
#print axioms subst_gaussDiagState
#print axioms gaussDiagState_inv
#print axioms unitDiagOffPDiv_det_unit
#print axioms unitDiagOffPDiv_unimodular
#print axioms subst_pDivRect
#print axioms pDivRect_integral
#print axioms pDivRect_at
#print axioms pDivRect_intro
#print axioms nearId_unimodular
#print axioms nearId_add_unimodular
#print axioms subst_nearIdInv
#print axioms nearId_scale_unimodular
#print axioms exact_factor_of_near_inverse
#print axioms antitone_bool_sum_prefix
#print axioms subst_projCompl
#print axioms projCompl_integral
#print axioms projCompl_left_zero
#print axioms projCompl_decomp
#print axioms subst_natVal
#print axioms subst_keepCount
#print axioms subst_retainedCols
#print axioms subst_retainedCoord
#print axioms subst_omittedQuot
#print axioms subst_retractMat
#print axioms subst_edgeCoeffMat
#print axioms matMul_rectDiag_right_at
#print axioms matMul_atLeast_left
#print axioms retract_smith_decompose
#print axioms exceptional_prime_exact_inclusion
#print axioms subst_layerCount
#print axioms subst_layerCountSum
#print axioms sum_min_eq_sum_layerCount
#print axioms sum_eq_sum_layerCount
#print axioms sum_le_iff_trunc_le
#print axioms sum_le_iff_layerCount_le
#print axioms rowLatticeVal_eq_diagValSum_smithS
#print axioms rowLatticeVal_eq_smith_layerCount
#print axioms rowLatticeVal_le_iff_trunc
#print axioms rowLatticeVal_le_iff_layerCount
#print axioms subst_adjMat
#print axioms adjMat_mul_right
#print axioms adjMat_mul_left
#print axioms integralRect_adjMat
#print axioms inv_sandwich_integral_iff
#print axioms scaled_inv_sandwich_integral_iff
#print axioms subst_symmProj
#print axioms symmProj_mul_cols
#print axioms symmProj_den_iff_adj_div

end LeanProofs.IPRA.Analysis.RationalLocalExceptional
