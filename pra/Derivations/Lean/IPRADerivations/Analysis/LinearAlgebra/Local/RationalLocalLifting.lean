import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization

/-!
# `p`-Local Focused Lifting, Bounded Lattice Intersections, Layer Drop, and Hadamard Metric Invariance

General `p`-local rational matrix and lattice theorems outside `GRH/`:

- **Section 0 (Local helpers)**: zero-size determinant (`determinant_size_zero`), right cancellation
  by invertible square matrices (`matMul_eq_zero_cancel_right`), prefix monotonicity of
  `diagValSum` (`diagValSum_mono_prefix`), tail split multiplicity lower bound
  (`diagValSum_split_tail_ge_mul`), and full-matrix tail lower bound (`diagValSum_tail_ge_mul`).
- **Section 1 (Focused lifting & full-rank defect vanishing)**: any `p`-integral annihilator of the
  kept block `Y` whose action on `Z` is `p`-integral factors uniquely through the Smith-minimal
  filtered kernel (`focused_lifting_defect_le`, `focused_lifting_rect_defect_le`), yielding a
  lower bound / budget on `rowLatticeVal` (`focused_lifting_defect_budget`) and full-rank
  defect vanishing when `T · [Y | Z]` has `F_p`-full rank (`filtered_defect_zero_of_full_rank`).
- **Section 2 (Noether Second Isomorphism & bounded `k`-fold lattice intersections)**: explicit
  Smith-based lattice intersection (`latticeInterBasis`), Noether's Second Isomorphism identity
  `v_p(det(A ∩ B)) + rowLatticeVal(A + B) = v_p(det A) + v_p(det B)`
  (`latticeInter_val_add_sum_eq`), left-factor universal property (`latticeInterFactor`,
  `latticeInter_universal`), integrality & binary subadditivity (`latticeInter_integral_and_subadd`),
  and bounded `k`-fold lattice intersection recursion (`latticeInterSeq`, `natDetValBody`,
  `latticeInterSeq_props`).
- **Section 3 (Multilevel layer-spanning colength drop)**: vertical stacking colength drop from
  lower-triangular tail witnesses (`rowLatticeVal_vcat_drop_of_tail_block`), near-identity
  unimodular tail blocks (`rowLatticeVal_vcat_drop_of_nearId_tail`), and layer-spanning colength
  drop `≥ c · d` when the bottom `c` Smith elementary divisors have valuation `≥ d`
  (`rowLatticeVal_vcat_drop_ge_layer`).
- **Section 4 (Hadamard metric transform & local price invariance)**: congruence and `p`-local
  invariance of `rowLatticeVal`, Gram valuation, and local price gap under `p`-unimodular
  metric frames (`metricTransform_local_invariance`), exact Cholesky determinant denominator shift
  formula (`pivotDenValBody`, `pivotDenValSum`, `symmetric_cholesky_det_shift`), and
  specialization to positive-pivot symmetric Cholesky frames
  (`symmetric_cholesky_metricTransform_invariance`).
- **Section 5 (`#print axioms`)**: complete purity verification for every public theorem and
  substitution lemma.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalLifting

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2 congrInst2 sumF sum_zero sum_succ'
  rec2_zero rec2_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_one)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant empty_determinant
  product_zero product_succ)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalSupMetric (numeratorOf denominatorOf
  subst_numeratorOf subst_denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply negative recode subst_multiply subst_negative)
open RationalDivision (divide multiply_one_right multiply_zero_left divide_self
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_multiply_congr multiply_rationalEq_congr rationalEq_recode)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero subst_integral
  determinant_integral)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply
  value_of_representation)
open RationalPrimeValuationOrder (value_one value_negative val_congr zle_refl zle_trans zle_congr
  zle_add zle_neg zle_antisymm nonzero_of_rationalEq)
open RationalMatrixAlgebra (cell_congr subst_succ_eq_shift subst_up_shift
  identityMat subst_identityMat
  unimodular subst_unimodular unimodular_det_unit
  wellFormedRect_matMul integralRect integralRect_intro integralRect_at
  integralRect_congr_matEq integralRect_matMul integralRect_identityMat
  integralMatrix_of_integralRect subst_integralRect
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans subst_matEq
  matMul matMul_congr_left matMul_congr_right matMul_assoc matMul_id_left
  matMul_id_right subst_matMul determinant_congr_matEq determinant_matMul)
open RationalBlockMatrices (subMat subst_subMat hcatMat subst_hcatMat integralRect_hcatMat
  vcatMat subst_vcatMat integralRect_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at integralRect_zeroMat
  matNeg subst_matNeg integralRect_matNeg matAdd subst_matAdd
  matEq_hcatMat matEq_vcatMat matMul_zero_left matMul_zero_right matMul_hcat_vcat matMul_vcat_left
  blockLowerTri blockUpperTri determinant_blockLowerTri determinant_blockUpperTri)
open RationalLocalSmith (smithS smithL smithR
  subst_smithS subst_smithL subst_smithR
  local_smith_unimodular_left local_smith_unimodular_right
  local_smith_factorization isDiagMat_at isDiagMat_smithS
  diagValSum subst_diagValSum toZ_diagValSum_zero toZ_diagValSum_succ
  determinant_diag_eq_prod diagProd_val)
open RationalLocalInversion (scaleMat determinant_scaleMat scaleMat_eq_mul_left
  ratSmithInv subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left
  localSmithInv unimodular_of_det_val_zero rat_local_smith_unimodular_left
  ratSmithL ratSmithLinv subst_ratSmithL subst_ratSmithLinv)
open RationalLocalLattice (subMat_zero_at matMul_hcat_right rowBasis
  rowLatticeVal subst_rowLatticeVal hasFullColRank subst_hasFullColRank
  rowBasisCoord rowBasis_det_val fullColRank_of_witness rowLatticeVal_le_of_integral_comb
  rowLatticeVal_antitone filteredRowCost
  filteredRowBasis rowBasisCoord_integral filteredRowBasis_universal_factor)
open RationalLocalOptimalCarry (rowLatticeVal_mul_right transpose_congr_matEq transpose_matMul
  integralRect_transpose)
open RationalLocalDefect (integralRect_subMat matEq_subMat matEq_vcat_subMat
  matEq_hcat_subMat matEq_subMat_vcat_bot matEq_subMat_hcat_left matEq_subMat_hcat_right
  matMul_subMat_rows matMul_subMat_cols matEq_blockUpperTri_of_subMat_zero
  matEq_eq_matNeg_of_matAdd_zero ratSmithL_mul_bot_zero
  filteredKernelMat filtered_stack_defect_eq)
open RationalLocalExceptional (matNeg_eq_scaleMat pDivRect nearId_add_unimodular
  natVal subst_natVal rowLatticeVal_eq_diagValSum_smithS)
open RationalDeterminantGramMatrix (gramMatrix subst_gramMatrix gram_matrix_value)
open RationalTriangularDeterminant (rowScale row_scale_cell
  row_scale_upper_triangular diagonalProduct subst_diagonalProduct
  upper_triangular_determinant diagCellBody)
open RationalGramDiagonal (metric certified subst_metric metric_nonzero)
open RationalGramCertificate (sameCells cell_at)
open RationalSymmetricFactorization (symmetric positivePivots unitFactor scaledFactor
  unit_factor_upper_triangular subst_scaledFactor
  pivot pivotWeight pivotScale positive_pivots_weights positive_pivots_factor_nonzero
  symmetric_positive_certificate positive_pivot_at positive_pivots_nonzero
  nonzero_pivot_at unit_factor_cell pivot_scale_at)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixProductDeterminant (product product_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private Arithmetic, Syntax, and Matrix Algebra Helpers -/

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  add_zero a

private theorem ipra_add_le_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le (a + b) (a + c) := by
  have hs := eq_add_of_le h
  have eqR : Γ ⊢[PRAAx] a + c ≐ (a + b) + PTm.monus c b :=
    (congrAdd (.eqRefl a) hs).eqTrans (add_assoc a b (PTm.monus c b)).eqSymm
  exact le_congr (.eqRefl (a + b)) eqR.eqSymm (le_add_right (a + b) (PTm.monus c b))

private theorem ipra_add_monus_lt {p q i : PTm n}
    (hle : Γ ⊢[PRAAx] le p i) (hlt : Γ ⊢[PRAAx] lt i (p + q)) :
    Γ ⊢[PRAAx] lt (PTm.monus i p) q := by
  refine .orE (lt_or_le (PTm.monus i p) q) Prf.hyp0 ?_
  have h1 : (le q (PTm.monus i p) :: Γ) ⊢[PRAAx] le (p + q) (p + PTm.monus i p) :=
    ipra_add_le_add_left Prf.hyp0
  have h2 : (le q (PTm.monus i p) :: Γ) ⊢[PRAAx] le (p + q) i :=
    le_congr (.eqRefl _) (eq_add_of_le hle.wk).eqSymm h1
  exact lt_irrefl i _ (lt_of_lt_of_le hlt.wk h2)

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  le_add_right a b

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) :=
  le_congr (add_succ a b) (.eqRefl (a + c)) (ipra_add_le_add_left h)

private theorem ipra_le_zero_eq {a : PTm n} (h : Γ ⊢[PRAAx] le a zero) :
    Γ ⊢[PRAAx] a ≐ zero :=
  le_antisymm h (zero_le a)

private theorem ipra_lt_succ_cases {a b : PTm n} (h : Γ ⊢[PRAAx] lt a (succ b)) :
    Γ ⊢[PRAAx] lt a b ⋎ a ≐ b :=
  .orE (lt_or_le a b) (.orI₁ Prf.hyp0) (.orI₂ (le_antisymm (Order.le_of_lt_succ h.wk) Prf.hyp0))

private theorem ipra_le_succ_cases {a b : PTm n} (h : Γ ⊢[PRAAx] le a (succ b)) :
    Γ ⊢[PRAAx] le a b ⋎ a ≐ succ b :=
  .orE (lt_or_le a (succ b)) (.orI₁ (Order.le_of_lt_succ Prf.hyp0)) (.orI₂ (le_antisymm h.wk Prf.hyp0))

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem subst_zle {l : ℕ} (σ : Fin n → PTm l) (u v : ZT n) :
    Fm.subst (zle u v) σ = zle (ZT.subst σ u) (ZT.subst σ v) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

private theorem zt_subst_mk {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    ZT.subst σ ⟨a, b⟩ = ⟨Syn.subst σ a, Syn.subst σ b⟩ := rfl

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

private theorem diagValSum_congr_k {p A k1 k2 : PTm n} (hk : Γ ⊢[PRAAx] k1 ≐ k2) :
    Γ ⊢[PRAAx] ZT.eq (diagValSum p A k1) (diagValSum p A k2) := by
  have hσ : ∀ i : Fin 3, Γ ⊢[PRAAx] (![p, A, k1] : Fin 3 → PTm n) i ≐ ![p, A, k2] i := by
    intro i; fin_cases i <;> first | exact .eqRefl _ | exact hk
  have hpos : Syn.subst (![p, A, k1] : Fin 3 → PTm n) (diagValSum (var 0) (var 1) (var 2)).pos = (diagValSum p A k1).pos := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      congrArg ZT.pos (subst_diagValSum (![p, A, k1] : Fin 3 → PTm n) (var 0) (var 1) (var 2))
  have hpos' : Syn.subst (![p, A, k2] : Fin 3 → PTm n) (diagValSum (var 0) (var 1) (var 2)).pos = (diagValSum p A k2).pos := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      congrArg ZT.pos (subst_diagValSum (![p, A, k2] : Fin 3 → PTm n) (var 0) (var 1) (var 2))
  have hneg : Syn.subst (![p, A, k1] : Fin 3 → PTm n) (diagValSum (var 0) (var 1) (var 2)).neg = (diagValSum p A k1).neg := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      congrArg ZT.neg (subst_diagValSum (![p, A, k1] : Fin 3 → PTm n) (var 0) (var 1) (var 2))
  have hneg' : Syn.subst (![p, A, k2] : Fin 3 → PTm n) (diagValSum (var 0) (var 1) (var 2)).neg = (diagValSum p A k2).neg := by
    simpa only [ZT.subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      congrArg ZT.neg (subst_diagValSum (![p, A, k2] : Fin 3 → PTm n) (var 0) (var 1) (var 2))
  have hpv : Γ ⊢[PRAAx] (diagValSum p A k1).pos ≐ (diagValSum p A k2).pos := by
    simpa only [hpos, hpos'] using Prf.eqCongr (diagValSum (var 0) (var 1) (var 2)).pos hσ
  have hnv : Γ ⊢[PRAAx] (diagValSum p A k1).neg ≐ (diagValSum p A k2).neg := by
    simpa only [hneg, hneg'] using Prf.eqCongr (diagValSum (var 0) (var 1) (var 2)).neg hσ
  exact ZT.derive (by simp only [ZT.toZ, natEq hpv, natEq hnv])

private theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N := by
  ipra_eqSubsts (matEq (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
    with [.eqRefl A, h, .eqRefl M, .eqRefl N] from matEq_refl A M N using [subst_matEq]

private theorem zle_ofNat_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b) :=
  le_congr (ipra_add_zero a).eqSymm (ipra_add_zero b).eqSymm h

private theorem le_of_zle_ofNat {a b : PTm n} (h : Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (ipra_add_zero a) (ipra_add_zero b) h

private theorem integral_val_nonneg {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p x) := by
  have hv := denominator_valuation_zero p x hp hx
  let v := value p x
  change Γ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
  exact le_congr ((ipra_zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)

private theorem local_natVal_eq_value {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hint : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p x)) (value p x) := by
  have hz := integral_val_nonneg hp hint
  have hle : Γ ⊢[PRAAx] le (value p x).neg (value p x).pos :=
    le_congr (ipra_zero_add _) (ipra_add_zero _) hz
  have hsum := eq_add_of_le (Γ := Γ) hle
  apply ZT.derive
  have e := natEq hsum
  simp only [natVal, ZT.toZ, ZT.ofNat, Q.mk_add, Q.mk_zero, map_add, map_zero, _root_.sub_zero] at e ⊢
  linear_combination -e

private theorem det_val_of_matEq {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A B m m) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (value p (determinant B m)) :=
  congr_value p (determinant A m) (determinant B m) hp hB (determinant_congr_matEq A B m heq)

private theorem det_val_mul_right {p A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul A B m m m) m) ⋏
      ZT.eq (value p (determinant (matMul A B m m m) m))
        (value p (determinant A m) + value p (determinant B m)) := by
  have hvm := value_multiply p (determinant A m) (determinant B m) hp hA hB
  have hvc := congr_value p (determinant (matMul A B m m m) m)
    (multiply (determinant A m) (determinant B m)) hp hvm.andE₁ (determinant_matMul A B m)
  exact .andI hvc.andE₁ (ZT.derive ((ZT.toZ_eq hvc.andE₂).trans (ZT.toZ_eq hvm.andE₂)))

private theorem det_val_split_mul {p P A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq P (matMul A B m m m) m m)
    (hP : Γ ⊢[PRAAx] nonzero (determinant P m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ nonzero (determinant B m) ⋏
      ZT.eq (value p (determinant P m)) (value p (determinant A m) + value p (determinant B m)) := by
  have hdet := rationalEq_trans (determinant_congr_matEq P (matMul A B m m m) m heq)
    (determinant_matMul A B m)
  have hnzProd := nonzero_of_rationalEq hP (rationalEq_symm hdet)
  have hnzParts := (RationalLocalSmith.nonzero_multiply_iff (determinant A m) (determinant B m)).iffMp hnzProd
  have hvm := value_multiply p (determinant A m) (determinant B m) hp hnzParts.andE₁ hnzParts.andE₂
  have hvc := congr_value p (determinant P m) _ hp hvm.andE₁ hdet
  exact .andI hnzParts.andE₁ (.andI hnzParts.andE₂ (ZT.derive ((ZT.toZ_eq hvc.andE₂).trans (ZT.toZ_eq hvm.andE₂))))

private theorem unimodular_symm {p A B m : PTm n} (hu : Γ ⊢[PRAAx] unimodular p A B m) :
    Γ ⊢[PRAAx] unimodular p B A m :=
  .andI hu.andE₂.andE₁ (.andI hu.andE₁ (.andI hu.andE₂.andE₂.andE₂ hu.andE₂.andE₂.andE₁))

private def integralB {m : ℕ} (p x : PTm m) : BFm m :=
  .not (.eq (rem (denominatorOf x) p) zero)

private def nonzeroB {m : ℕ} (x : PTm m) : BFm m :=
  BFm.le one (zabs (numeratorOf x))

private def zleB {m : ℕ} (u v : ZT m) : BFm m :=
  BFm.le (u.pos + v.neg) (v.pos + u.neg)

private def ztEqB {m : ℕ} (u v : ZT m) : BFm m :=
  .eq (u.pos + v.neg) (v.pos + u.neg)

private def integralRectRowB {m : ℕ} (p A N i : PTm m) : BFm m :=
  .all N (integralB (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

private def integralRectB {m : ℕ} (p A M N : PTm m) : BFm m :=
  .all M (integralRectRowB (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

private theorem product_eq_matMul (A B m : PTm n) :
    Γ ⊢[PRAAx] matEq (product A B m) (matMul A B m m m) m m := by
  refine matEq_intro (product A B m) (matMul A B m m m) m m ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp := product_cell (Γ := Δ) A₂ B₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hm := RationalMatrixAlgebra.matMul_cell (Γ := Δ) A₂ B₂ m₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, B₂, m₂, Syn.shift, RationalMatrixProductDeterminant.subst_product,
    subst_matMul] using rationalEq_of_eq (hp.eqTrans hm.eqSymm)

private theorem matEq_of_sameCells {A B m : PTm n} (h : Γ ⊢[PRAAx] sameCells A B m) :
    Γ ⊢[PRAAx] matEq A B m m := by
  refine matEq_intro A B m m ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] sameCells A₂ B₂ m₂ := by
    simpa only [Δ, A₂, B₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      RationalGramCertificate.subst_sameCells, Syn.shift] using h.shift.shift.wk.wk
  exact cell_at A₂ B₂ m₂ (var 1) (var 0) h₂ Prf.hyp1 Prf.hyp0

private theorem neg_one_pow_val (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (power (negative scalarOne) m) ⋏
      ZT.eq (value p (power (negative scalarOne) m)) (ZT.ofNat zero) := by
  let p₁ := Syn.shift p
  let invB : BFm (n + 1) :=
    .and (nonzeroB (power (negative scalarOne) (var 0)))
      (ztEqB (value p₁ (power (negative scalarOne) (var 0))) (ZT.ofNat zero))
  let invFm : Fm PTm (n + 1) :=
    nonzero (power (negative scalarOne) (var 0)) ⋏
      ZT.eq (value p₁ (power (negative scalarOne) (var 0))) (ZT.ofNat zero)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · have hp0 : Γ ⊢[PRAAx] prime p := hp
      have hv1 := value_one p hp0
      have hc := congr_value p (power (negative scalarOne) zero) scalarOne hp0 hv1.andE₁
        (rationalEq_of_eq (power_zero (negative scalarOne)))
      simpa only [invFm, p₁, Fm.subst_and, subst_nonzero, ZT.subst_eq, subst_value,
        subst_power, subst_negative, subst_scalarOne, ZT.subst_ofNat, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
        Prf.andI hc.andE₁ (zt_eq_trans hc.andE₂ hv1.andE₂)
    · let Δ := invFm :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
      have ih : Δ ⊢[PRAAx] nonzero (power (negative scalarOne) (var 0)) ⋏
          ZT.eq (value p₁ (power (negative scalarOne) (var 0))) (ZT.ofNat zero) := Prf.hyp0
      have hv1 := value_one p₁ hp₁
      have hneg := value_negative p₁ scalarOne hp₁ hv1.andE₁
      have hneg0 : Δ ⊢[PRAAx] ZT.eq (value p₁ (negative scalarOne)) (ZT.ofNat zero) :=
        zt_eq_trans hneg.andE₂ hv1.andE₂
      have hvm := value_multiply p₁ (power (negative scalarOne) (var 0)) (negative scalarOne)
        hp₁ ih.andE₁ hneg.andE₁
      have hvc := congr_value p₁ (power (negative scalarOne) (succ (var 0)))
        (multiply (power (negative scalarOne) (var 0)) (negative scalarOne))
        hp₁ hvm.andE₁ (rationalEq_of_eq (power_succ (negative scalarOne) (var 0)))
      have heq : Δ ⊢[PRAAx] ZT.eq (value p₁ (power (negative scalarOne) (succ (var 0)))) (ZT.ofNat zero) := by
        refine ZT.derive ?_
        have e1 := ZT.toZ_eq hvc.andE₂
        have e2 := ZT.toZ_eq hvm.andE₂
        have e3 := ZT.toZ_eq ih.andE₂
        have e4 := ZT.toZ_eq hneg0
        simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e2 e3 e4 ⊢
        linear_combination e1 + e2 + e3 + e4
      simpa only [invFm, p₁, Fm.subst_and, subst_nonzero, ZT.subst_eq, subst_value,
        subst_power, subst_negative, subst_scalarOne, ZT.subst_ofNat, PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ] using
        Prf.andI hvc.andE₁ heq
  simpa only [invFm, p₁, Fm.subst_and, subst_nonzero,
    ZT.subst_eq, subst_value, subst_power, subst_negative, subst_scalarOne, ZT.subst_ofNat,
    PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE m

private theorem det_val_matNeg {p A m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matNeg A m m) m) ⋏
      ZT.eq (value p (determinant (matNeg A m m) m)) (value p (determinant A m)) := by
  have hneg := matNeg_eq_scaleMat (Γ := Γ) A m m
  have hdet := rationalEq_trans (determinant_congr_matEq (matNeg A m m)
      (scaleMat (negative scalarOne) A m m) m hneg)
    (determinant_scaleMat (negative scalarOne) A m)
  have hpow := neg_one_pow_val p m hp
  have hvm := value_multiply p (power (negative scalarOne) m) (determinant A m) hp hpow.andE₁ hA
  have hvc := congr_value p (determinant (matNeg A m m) m) _ hp hvm.andE₁ hdet
  refine .andI hvc.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hvc.andE₂
  have e2 := ZT.toZ_eq hvm.andE₂
  have e3 := ZT.toZ_eq hpow.andE₂
  simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e2 e3 ⊢
  linear_combination e1 + e2 + e3

private theorem matNeg_matMul_left (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (matMul A B M K N) M N) (matMul (matNeg A M K) B M K N) M N := by
  have s1 := matNeg_eq_scaleMat (Γ := Γ) (matMul A B M K N) M N
  have s2 := scaleMat_eq_mul_left (Γ := Γ) (negative scalarOne) (matMul A B M K N) M N
  have s3 := matEq_symm (matMul_assoc (Γ := Γ) (RationalLocalInversion.scalarMat (negative scalarOne) M) A B M M K N)
  have s4 := matMul_congr_left B M K N (matEq_symm (scaleMat_eq_mul_left (Γ := Γ) (negative scalarOne) A M K))
  have s5 := matMul_congr_left B M K N (matEq_symm (matNeg_eq_scaleMat (Γ := Γ) A M K))
  exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 s5)))

private theorem diagValSum_mono_subprefix (p A m k1 k2 : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk12 : Γ ⊢[PRAAx] le k1 k2) (hk2m : Γ ⊢[PRAAx] le k2 m)
    (hA : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] zle (diagValSum p A k1) (diagValSum p A k2) := by
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let k₁ := Syn.shift k1
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) m₁) (.imp (BFm.le k₁ (var 0))
      (zleB (diagValSum p₁ A₁ k₁) (diagValSum p₁ A₁ (var 0))))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ le k₁ (var 0) ⟶ zle (diagValSum p₁ A₁ k₁) (diagValSum p₁ A₁ (var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI (.impI ?_)
      have hk0 : (le k1 zero :: le zero m :: Γ) ⊢[PRAAx] k1 ≐ zero := ipra_le_zero_eq Prf.hyp0
      have hz := zle_refl (Γ := le k1 zero :: le zero m :: Γ) (diagValSum p A zero)
      have heq := diagValSum_congr_k (p := p) (A := A) hk0.eqSymm
      have hres := zle_congr heq (zt_eq_refl _) hz
      simpa only [invFm, p₁, A₁, m₁, k₁, Fm.subst_imp, subst_le, subst_zle, subst_diagValSum,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hres
    · refine .impI (.impI ?_)
      let Δ := le k₁ (succ (var 0)) :: le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
      have htm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp1
      have hih : Δ ⊢[PRAAx] le k₁ (var 0) ⟶ zle (diagValSum p₁ A₁ k₁) (diagValSum p₁ A₁ (var 0)) :=
        Prf.impE (Prf.hyp1.wk : Δ ⊢[PRAAx] _) (le_of_lt htm)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk.wk
      have hA₁ : Δ ⊢[PRAAx] integralRect p₁ A₁ m₁ m₁ := by
        simpa only [Δ, p₁, A₁, m₁, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
          Syn.shift] using hA.shift.wk.wk.wk
      have hgoal : Δ ⊢[PRAAx] zle (diagValSum p₁ A₁ k₁) (diagValSum p₁ A₁ (succ (var 0))) := by
        refine .orE (ipra_le_succ_cases (Prf.hyp0 : Δ ⊢[PRAAx] _)) ?_ ?_
        · have hz1 := Prf.impE hih.wk Prf.hyp0
          have hcellInt := integralRect_at (Γ := le k₁ (var 0) :: Δ) hA₁.wk htm.wk htm.wk
          have hcellNN := integral_val_nonneg hp₁.wk hcellInt
          have hadd := zle_add hz1 hcellNN
          have hl : (le k₁ (var 0) :: Δ) ⊢[PRAAx] ZT.eq
              (diagValSum p₁ A₁ k₁ + ZT.ofNat zero) (diagValSum p₁ A₁ k₁) := by
            refine ZT.derive ?_
            simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]
          have hr : (le k₁ (var 0) :: Δ) ⊢[PRAAx] ZT.eq
              (diagValSum p₁ A₁ (var 0) + value p₁ (cell A₁ (var 0) (var 0)))
              (diagValSum p₁ A₁ (succ (var 0))) := by
            refine ZT.derive ?_
            rw [ZT.toZ_add, toZ_diagValSum_succ]
          exact zle_congr hl hr hadd
        · have heq : ((k₁ ≐ succ (var 0)) :: Δ) ⊢[PRAAx]
              ZT.eq (diagValSum p₁ A₁ k₁) (diagValSum p₁ A₁ (succ (var 0))) :=
            diagValSum_congr_k (p := p₁) (A := A₁) Prf.hyp0
          exact zle_congr (zt_eq_symm heq) (zt_eq_refl _) (zle_refl _)
      simpa only [invFm, p₁, A₁, m₁, k₁, Fm.subst_imp, subst_le, subst_zle, subst_diagValSum,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ] using hgoal
  have hit : Γ ⊢[PRAAx] le k2 m ⟶ le k1 k2 ⟶ zle (diagValSum p A k1) (diagValSum p A k2) := by
    simpa only [invFm, p₁, A₁, m₁, k₁, Fm.subst_imp, subst_le, subst_zle,
      subst_diagValSum, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE k2
  exact Prf.impE (Prf.impE hit hk2m) hk12

private theorem subMat_row_split_hcat (L r0 m N1 N2 : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat L r0 zero m (N1 + N2))
      (hcatMat (subMat L r0 zero m N1) (subMat L r0 N1 m N2) m N1 N2) m (N1 + N2) := by
  refine matEq_intro _ _ m (N1 + N2) ?_
  let L₂ := Syn.shift (Syn.shift L); let r0₂ := Syn.shift (Syn.shift r0)
  let m₂ := Syn.shift (Syn.shift m); let N1₂ := Syn.shift (Syn.shift N1)
  let N2₂ := Syn.shift (Syn.shift N2)
  let Δ := lt (var 0) (N1₂ + N2₂) :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have e : Δ ⊢[PRAAx] cell (subMat L₂ r0₂ zero m₂ (N1₂ + N2₂)) (var 1) (var 0) ≐
      cell (hcatMat (subMat L₂ r0₂ zero m₂ N1₂) (subMat L₂ r0₂ N1₂ m₂ N2₂) m₂ N1₂ N2₂)
        (var 1) (var 0) := by
    refine .orE (lt_or_le (var 0) N1₂) ?_ ?_
    · let Δl := lt (var 0) N1₂ :: Δ
      have h1 : Δl ⊢[PRAAx] cell (subMat L₂ r0₂ zero m₂ (N1₂ + N2₂)) (var 1) (var 0) ≐
          cell L₂ (r0₂ + var 1) (zero + var 0) :=
        RationalBlockMatrices.subMat_at L₂ r0₂ zero m₂ (N1₂ + N2₂) (var 1) (var 0)
          Prf.hyp1.wk Prf.hyp0.wk
      have h2 : Δl ⊢[PRAAx] cell (hcatMat (subMat L₂ r0₂ zero m₂ N1₂)
            (subMat L₂ r0₂ N1₂ m₂ N2₂) m₂ N1₂ N2₂) (var 1) (var 0) ≐
          cell (subMat L₂ r0₂ zero m₂ N1₂) (var 1) (var 0) :=
        RationalBlockMatrices.hcatMat_left (subMat L₂ r0₂ zero m₂ N1₂)
          (subMat L₂ r0₂ N1₂ m₂ N2₂) m₂ N1₂ N2₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have h3 : Δl ⊢[PRAAx] cell (subMat L₂ r0₂ zero m₂ N1₂) (var 1) (var 0) ≐
          cell L₂ (r0₂ + var 1) (zero + var 0) :=
        RationalBlockMatrices.subMat_at L₂ r0₂ zero m₂ N1₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      exact h1.eqTrans (h2.eqTrans h3).eqSymm
    · let Δr := le N1₂ (var 0) :: Δ
      have hj : Δr ⊢[PRAAx] lt (PTm.monus (var 0) N1₂) N2₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk
      have h1 : Δr ⊢[PRAAx] cell (subMat L₂ r0₂ zero m₂ (N1₂ + N2₂)) (var 1) (var 0) ≐
          cell L₂ (r0₂ + var 1) (zero + var 0) :=
        RationalBlockMatrices.subMat_at L₂ r0₂ zero m₂ (N1₂ + N2₂) (var 1) (var 0)
          Prf.hyp1.wk Prf.hyp0.wk
      have h2 : Δr ⊢[PRAAx] cell (hcatMat (subMat L₂ r0₂ zero m₂ N1₂)
            (subMat L₂ r0₂ N1₂ m₂ N2₂) m₂ N1₂ N2₂) (var 1) (var 0) ≐
          cell (subMat L₂ r0₂ N1₂ m₂ N2₂) (var 1) (PTm.monus (var 0) N1₂) :=
        RationalBlockMatrices.hcatMat_right (subMat L₂ r0₂ zero m₂ N1₂)
          (subMat L₂ r0₂ N1₂ m₂ N2₂) m₂ N1₂ N2₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have h3 : Δr ⊢[PRAAx] cell (subMat L₂ r0₂ N1₂ m₂ N2₂) (var 1) (PTm.monus (var 0) N1₂) ≐
          cell L₂ (r0₂ + var 1) (N1₂ + PTm.monus (var 0) N1₂) :=
        RationalBlockMatrices.subMat_at L₂ r0₂ N1₂ m₂ N2₂ (var 1) (PTm.monus (var 0) N1₂)
          Prf.hyp1.wk hj
      have h4 : Δr ⊢[PRAAx] cell L₂ (r0₂ + var 1) (N1₂ + PTm.monus (var 0) N1₂) ≐
          cell L₂ (r0₂ + var 1) (zero + var 0) :=
        cell_congr (.eqRefl L₂) (.eqRefl _)
          ((eq_add_of_le (Γ := Δr) Prf.hyp0).eqSymm.eqTrans (ipra_zero_add (var 0)).eqSymm)
      exact h1.eqTrans (h2.eqTrans (h3.eqTrans h4)).eqSymm
  simpa only [Δ, L₂, r0₂, m₂, N1₂, N2₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero, PTm.subst_add] using rationalEq_of_eq e

private theorem subMat_hcat_left_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 zero m u) (subMat A r0 zero m u) m u := by
  refine matEq_intro _ _ m u ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0); let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M); let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) u₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ zero m₂ u₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (var 0) :=
    (RationalBlockMatrices.subMat_at (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ zero m₂ u₂ (var 1) (var 0)
      Prf.hyp1 Prf.hyp0).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (ipra_zero_add (var 0)))
  have hMid : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (var 0) :=
    RationalBlockMatrices.hcatMat_left A₂ B₂ M₂ u₂ c₂ (r0₂ + var 1) (var 0) hRowM Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ zero m₂ u₂) (var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (var 0) :=
    (RationalBlockMatrices.subMat_at A₂ r0₂ zero m₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl A₂) (.eqRefl _) (ipra_zero_add (var 0)))
  simpa only [Δ, A₂, B₂, r0₂, m₂, M₂, u₂, c₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hL.eqTrans (hMid.eqTrans hR.eqSymm))

private theorem subMat_hcat_right_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 u m c) (subMat B r0 zero m c) m c := by
  refine matEq_intro _ _ m c ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0); let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M); let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) c₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ u₂ m₂ c₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (u₂ + var 0) :=
    RationalBlockMatrices.subMat_at (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ u₂ m₂ c₂ (var 1) (var 0)
      Prf.hyp1 Prf.hyp0
  have hMid : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (u₂ + var 0) ≐
      cell B₂ (r0₂ + var 1) (PTm.monus (u₂ + var 0) u₂) :=
    RationalBlockMatrices.hcatMat_right A₂ B₂ M₂ u₂ c₂ (r0₂ + var 1) (u₂ + var 0)
      hRowM (ipra_le_add_right u₂ (var 0)) (ipra_add_lt_add_left Prf.hyp0)
  have hMid' : Δ ⊢[PRAAx] cell B₂ (r0₂ + var 1) (PTm.monus (u₂ + var 0) u₂) ≐
      cell B₂ (r0₂ + var 1) (var 0) :=
    cell_congr (.eqRefl B₂) (.eqRefl _) (add_monus' (var 0) u₂)
  have hR : Δ ⊢[PRAAx] cell (subMat B₂ r0₂ zero m₂ c₂) (var 1) (var 0) ≐
      cell B₂ (r0₂ + var 1) (var 0) :=
    (RationalBlockMatrices.subMat_at B₂ r0₂ zero m₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl B₂) (.eqRefl _) (ipra_zero_add (var 0)))
  simpa only [Δ, A₂, B₂, r0₂, m₂, M₂, u₂, c₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hL.eqTrans (hMid.eqTrans (hMid'.eqTrans hR.eqSymm)))

/-! ## Section 0: Local Matrix & Valuation Helpers -/

/-- The determinant of any `0 × 0` rational matrix equals `1` (`nonzero` and `p`-adic valuation `0`). -/
theorem determinant_size_zero (p A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant A zero) ⋏
      ZT.eq (value p (determinant A zero)) (ZT.ofNat zero) := by
  have hv1 := value_one p hp
  have hc := congr_value p (determinant A zero) scalarOne hp hv1.andE₁ (empty_determinant A)
  exact .andI hc.andE₁ (zt_eq_trans hc.andE₂ hv1.andE₂)

/-- Right cancellation by an invertible square matrix `B`: if `A · B ~ 0` and `det B ≠ 0`, then `A ~ 0`. -/
theorem matMul_eq_zero_cancel_right (p A B M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B N))
    (hAB : Γ ⊢[PRAAx] matEq (matMul A B M N N) (zeroMat M N) M N) :
    Γ ⊢[PRAAx] matEq A (zeroMat M N) M N := by
  let Binv := ratSmithInv p B N
  have hBBinv := ratSmithInv_mul_right p B N hp hB
  have h1 : Γ ⊢[PRAAx] matEq A (matMul A (matMul B Binv N N N) M N N) M N :=
    matEq_trans (matEq_symm (matMul_id_right A M N))
      (matMul_congr_right A M N N (matEq_symm hBBinv))
  have h2 : Γ ⊢[PRAAx] matEq (matMul A (matMul B Binv N N N) M N N)
      (matMul (matMul A B M N N) Binv M N N) M N :=
    matEq_symm (matMul_assoc A B Binv M N N N)
  have h3 : Γ ⊢[PRAAx] matEq (matMul (matMul A B M N N) Binv M N N)
      (matMul (zeroMat M N) Binv M N N) M N :=
    matMul_congr_left Binv M N N hAB
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matMul_zero_left M N N Binv)))

/-- Prefix monotonicity of `diagValSum` for `p`-integral diagonal entries: for `k ≤ m`,
`diagValSum p A k ≤ diagValSum p A m`. -/
theorem diagValSum_mono_prefix (p A m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hkm : Γ ⊢[PRAAx] le k m) (hA : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] zle (diagValSum p A k) (diagValSum p A m) :=
  diagValSum_mono_subprefix p A m k m hp hkm (le_refl m) hA

/-- Tail block multiplicity lower bound on `diagValSum`: if `u + c ≤ m` and every diagonal entry
`u + j` (`j < c`) has `p`-adic valuation at least `d`, then
`diagValSum p A u + c * d ≤ diagValSum p A (u + c)`. -/
theorem diagValSum_split_tail_ge_mul (p A m u c : PTm n) (d : ZT n) (_hp : Γ ⊢[PRAAx] prime p)
    (_huc : Γ ⊢[PRAAx] le (u + c) m)
    (hTail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c) ⟶
      zle ⟨Syn.shift d.pos, Syn.shift d.neg⟩
        (value (Syn.shift p) (cell (Syn.shift A) (Syn.shift u + var 0) (Syn.shift u + var 0))))) :
    Γ ⊢[PRAAx] zle (diagValSum p A u + ZT.ofNat c * d) (diagValSum p A (u + c)) := by
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let u₁ := Syn.shift u
  let c₁ := Syn.shift c
  let d₁ : ZT (n + 1) := ⟨Syn.shift d.pos, Syn.shift d.neg⟩
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) c₁)
      (zleB (diagValSum p₁ A₁ u₁ + ZT.ofNat (var 0) * d₁) (diagValSum p₁ A₁ (u₁ + var 0)))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) c₁ ⟶
      zle (diagValSum p₁ A₁ u₁ + ZT.ofNat (var 0) * d₁) (diagValSum p₁ A₁ (u₁ + var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      have hL : (le zero c :: Γ) ⊢[PRAAx]
          ZT.eq (diagValSum p A u + ZT.ofNat zero * d) (diagValSum p A u) := by
        refine ZT.derive ?_
        simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero]
        ring
      have hR : (le zero c :: Γ) ⊢[PRAAx]
          ZT.eq (diagValSum p A (u + zero)) (diagValSum p A u) :=
        diagValSum_congr_k (p := p) (A := A) (ipra_add_zero u)
      have hz := zle_congr hL.eqSymm hR.eqSymm (zle_refl (diagValSum p A u))
      simpa only [invFm, p₁, A₁, u₁, c₁, d₁, Fm.subst_imp, subst_le, subst_zle, subst_diagValSum,
        ZT.subst_add, ZT.subst_mul, ZT.subst_ofNat, PTm.subst_add, zt_subst_mk,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hz
    · refine .impI ?_
      let Δ := le (succ (var 0)) c₁ :: invFm :: Γ.map Fm.shift
      have htc : Δ ⊢[PRAAx] lt (var 0) c₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] zle (diagValSum p₁ A₁ u₁ + ZT.ofNat (var 0) * d₁)
          (diagValSum p₁ A₁ (u₁ + var 0)) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt htc)
      have hTail₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c₁) ⟶
          zle ⟨Syn.shift d₁.pos, Syn.shift d₁.neg⟩
            (value (Syn.shift p₁) (cell (Syn.shift A₁) (Syn.shift u₁ + var 0) (Syn.shift u₁ + var 0)))) := by
        simpa only [Δ, p₁, A₁, u₁, c₁, d₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_zle, subst_value, subst_cell, PTm.subst_add,
          zt_subst_mk, Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hTail.shift.wk.wk
      have hdAt : Δ ⊢[PRAAx] zle d₁ (value p₁ (cell A₁ (u₁ + var 0) (u₁ + var 0))) := by
        have hstep : Δ ⊢[PRAAx] lt (var 0) c₁ ⟶
            zle d₁ (value p₁ (cell A₁ (u₁ + var 0) (u₁ + var 0))) := by
          simpa only [d₁, Fm.subst_imp, subst_lt, subst_zle, subst_value, subst_cell, PTm.subst_add,
            zt_subst_mk, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
            hTail₁.allE (var 0)
        exact Prf.impE hstep htc
      have hadd := zle_add hih hdAt
      have hL : Δ ⊢[PRAAx]
          ZT.eq ((diagValSum p₁ A₁ u₁ + ZT.ofNat (var 0) * d₁) + d₁)
            (diagValSum p₁ A₁ u₁ + ZT.ofNat (succ (var 0)) * d₁) := by
        refine ZT.derive ?_
        simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_succ, map_add, map_one]
        ring
      have hStepAdd : Δ ⊢[PRAAx]
          ZT.eq (diagValSum p₁ A₁ (u₁ + succ (var 0))) (diagValSum p₁ A₁ (succ (u₁ + var 0))) :=
        diagValSum_congr_k (p := p₁) (A := A₁) (add_succ u₁ (var 0))
      have hR : Δ ⊢[PRAAx]
          ZT.eq (diagValSum p₁ A₁ (u₁ + var 0) + value p₁ (cell A₁ (u₁ + var 0) (u₁ + var 0)))
            (diagValSum p₁ A₁ (u₁ + succ (var 0))) := by
        refine ZT.derive ?_
        have hs := toZ_diagValSum_succ (Γ := Δ) p₁ A₁ (u₁ + var 0)
        have hc := ZT.toZ_eq hStepAdd
        rw [ZT.toZ_add, ← hs, ← hc]
      have hres := zle_congr hL hR hadd
      simpa only [invFm, p₁, A₁, u₁, c₁, d₁, Fm.subst_imp, subst_le, subst_zle, subst_diagValSum,
        ZT.subst_add, ZT.subst_mul, ZT.subst_ofNat, PTm.subst_add, PTm.subst_succ,
        zt_subst_mk, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using hres
  have hit : Γ ⊢[PRAAx] le c c ⟶
      zle (diagValSum p A u + ZT.ofNat c * d) (diagValSum p A (u + c)) := by
    simpa only [invFm, p₁, A₁, u₁, c₁, d₁, Fm.subst_imp, subst_le, subst_zle,
      subst_diagValSum, ZT.subst_add, ZT.subst_mul, ZT.subst_ofNat, PTm.subst_add,
      zt_subst_mk, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE c
  exact Prf.impE hit (le_refl c)

/-- Full diagonal multiplicity lower bound: if `u + c ≤ m`, `A` is `p`-integral (`m × m`), and
every tail entry `u + j` (`j < c`) has valuation at least `d`, then `c * d ≤ diagValSum p A m`. -/
theorem diagValSum_tail_ge_mul (p A m u c : PTm n) (d : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (huc : Γ ⊢[PRAAx] le (u + c) m) (hA : Γ ⊢[PRAAx] integralRect p A m m)
    (hTail : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c) ⟶
      zle ⟨Syn.shift d.pos, Syn.shift d.neg⟩
        (value (Syn.shift p) (cell (Syn.shift A) (Syn.shift u + var 0) (Syn.shift u + var 0))))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat c * d) (diagValSum p A m) := by
  have huLe : Γ ⊢[PRAAx] le u m := le_trans (ipra_le_add_right u c) huc
  have huNN0 := diagValSum_mono_subprefix p A m zero u hp (zero_le u) huLe hA
  have hz0 : Γ ⊢[PRAAx] ZT.eq (diagValSum p A zero) (ZT.ofNat zero) := by
    refine ZT.derive ?_
    rw [toZ_diagValSum_zero, ZT.toZ_ofNat]
    simp only [Q.mk_zero, map_zero]
  have huNN : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (diagValSum p A u) :=
    zle_congr hz0 (zt_eq_refl _) huNN0
  have hSplit := diagValSum_split_tail_ge_mul p A m u c d hp huc hTail
  have hTop := diagValSum_mono_prefix p A m (u + c) hp huc hA
  have hSum := zle_add huNN (zle_refl (ZT.ofNat c * d))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + ZT.ofNat c * d) (ZT.ofNat c * d) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat]
    simp only [Q.mk_zero, map_zero]
    ring
  exact zle_trans (zle_congr hL (zt_eq_refl _) hSum) (zle_trans hSplit hTop)

/-! ## Section 1: Focused Lifting Lemma & Full-Rank Defect Vanishing -/

private theorem hcat_mul_top_unit (Y Z u c : PTm n) :
    let N := u + c
    Γ ⊢[PRAAx] matEq (matMul (hcatMat Y Z N u c) (vcatMat (identityMat u) (zeroMat c u) u c u) N N u) Y N u := by
  intro N
  have hm := matMul_hcat_vcat (Γ := Γ) Y Z (identityMat u) (zeroMat c u) N u c u
  have hr : Γ ⊢[PRAAx] matEq
      (matAdd (matMul Y (identityMat u) N u u) (matMul Z (zeroMat c u) N c u) N u)
      (matAdd Y (zeroMat N u) N u) N u :=
    RationalBlockTriangular.matAdd_congr_matEq (matMul_id_right Y N u) (matMul_zero_right N c u Z)
  exact matEq_trans hm (matEq_trans hr (RationalBlockTriangular.matAdd_zero_right Y N u))

private theorem hcat_mul_bot_unit (Y Z u c : PTm n) :
    let N := u + c
    Γ ⊢[PRAAx] matEq (matMul (hcatMat Y Z N u c) (vcatMat (zeroMat u c) (identityMat c) u c c) N N c) Z N c := by
  intro N
  have hm := matMul_hcat_vcat (Γ := Γ) Y Z (zeroMat u c) (identityMat c) N u c c
  have hr : Γ ⊢[PRAAx] matEq
      (matAdd (matMul Y (zeroMat u c) N u c) (matMul Z (identityMat c) N c c) N c)
      (matAdd (zeroMat N c) Z N c) N c :=
    RationalBlockTriangular.matAdd_congr_matEq (matMul_zero_right N u c Y) (matMul_id_right Z N c)
  exact matEq_trans hm (matEq_trans hr (RationalBlockTriangular.matAdd_zero_left Z N c))

/-- **Focused lifting lemma**: any `p`-integral annihilator `W` (`c × M`) of `T · Y` whose
composition `(W · T) · Z` is `p`-integral factors uniquely on `Z` through the Smith-minimal
filtered kernel `K := filteredKernelMat p T Y Z M u c`, yielding
`v_p(det(K · Z)) ≤ v_p(det(W · T · Z))`. -/
theorem focused_lifting_defect_le (p T Y Z W M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hW : Γ ⊢[PRAAx] integralRect p W c M)
    (hWTZint : Γ ⊢[PRAAx] integralRect p (matMul (matMul W T c M (u + c)) Z c (u + c) c) c c)
    (hWTY0 : Γ ⊢[PRAAx] matEq (matMul (matMul W T c M (u + c)) Y c (u + c) u) (zeroMat c u) c u)
    (hWTZnz : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul W T c M (u + c)) Z c (u + c) c) c)) :
    let N := u + c
    let K := filteredKernelMat p T Y Z M u c
    Γ ⊢[PRAAx] zle (value p (determinant (matMul K Z c N c) c))
      (value p (determinant (matMul (matMul W T c M N) Z c N c) c)) := by
  intro N K
  let D := filteredRowBasis p T Z M N c
  let DY := matMul D Y N N u
  let DZ := matMul D Z N N c
  let L := ratSmithL p DY N u
  let Linv := ratSmithLinv p DY N u
  have hFilt := filtered_stack_defect_eq p T Y Z M u c hp hNM hrankT hB
  have hrankDY := hFilt.andE₁
  have hDYdet := rowBasis_det_val p DY N u hp (ipra_le_add_right u c) hrankDY
  let D0 := rowBasis p T M N
  let Q0 := subMat (matMul W (ratSmithLinv p T M N) c M M) zero zero c N
  let Q := matMul (matMul Q0 (ratSmithLinv p (matMul D0 Z N N c) N c) c N N)
    (RationalLocalClearing.clearDiagInvMat p (matMul D0 Z N N c) N c N) c N N
  have hFac := filteredRowBasis_universal_factor p T Z W c M N c hp hNM hW hWTZint
  have hQInt : Γ ⊢[PRAAx] integralRect p Q c N := hFac.andE₁
  have hWT_eq : Γ ⊢[PRAAx] matEq (matMul W T c M N) (matMul Q D c N N) c N := hFac.andE₂
  have hLunit := rat_local_smith_unimodular_left p DY N u hp
  have hLinvInt : Γ ⊢[PRAAx] integralRect p Linv N N := hLunit.andE₂.andE₁
  have hLinvL : Γ ⊢[PRAAx] matEq (matMul Linv L N N N) (identityMat N) N N :=
    hLunit.andE₂.andE₂.andE₂
  let R := matMul Q Linv c N N
  let R1 := subMat R zero zero c u
  let R2 := subMat R zero u c c
  have hRInt : Γ ⊢[PRAAx] integralRect p R c N := integralRect_matMul p Q Linv c N N hp hQInt hLinvInt
  have hR2Int : Γ ⊢[PRAAx] integralRect p R2 c c :=
    integralRect_subMat p R zero u c c c N (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c))
      (le_refl (u + c)) hRInt
  have hR_hcat : Γ ⊢[PRAAx] matEq R (hcatMat R1 R2 c u c) c N := matEq_hcat_subMat R c u c
  have hQ_RL : Γ ⊢[PRAAx] matEq Q (matMul R L c N N) c N :=
    matEq_trans (matEq_symm (matMul_id_right Q c N))
      (matEq_trans (matMul_congr_right Q c N N (matEq_symm hLinvL)) (matEq_symm (matMul_assoc Q Linv L c N N N)))
  have hLDY_vcat : Γ ⊢[PRAAx] matEq (matMul L DY N N u)
      (vcatMat (rowBasis p DY N u) (zeroMat c u) u c u) N u := by
    have hV := matEq_vcat_subMat (Γ := Γ) (matMul L DY N N u) u c u
    have hTop : Γ ⊢[PRAAx] matEq (subMat (matMul L DY N N u) zero zero u u) (rowBasis p DY N u) u u :=
      matEq_symm (matMul_subMat_rows L DY zero u N N u (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (ipra_le_add_right u c)))
    exact matEq_trans hV (matEq_vcatMat hTop (ratSmithL_mul_bot_zero p DY u c hp))
  have hR1_zero : Γ ⊢[PRAAx] matEq R1 (zeroMat c u) c u := by
    have hq1 : Γ ⊢[PRAAx] matEq (matMul R1 (rowBasis p DY N u) c u u) (zeroMat c u) c u := by
      have s1 : Γ ⊢[PRAAx] matEq (matMul R1 (rowBasis p DY N u) c u u)
          (matAdd (matMul R1 (rowBasis p DY N u) c u u) (matMul R2 (zeroMat c u) c c u) c u) c u :=
        matEq_symm (matEq_trans (RationalBlockTriangular.matAdd_congr_matEq (matEq_refl _ c u)
            (matMul_zero_right c c u R2))
          (RationalBlockTriangular.matAdd_zero_right _ c u))
      have s2 : Γ ⊢[PRAAx] matEq (matAdd (matMul R1 (rowBasis p DY N u) c u u) (matMul R2 (zeroMat c u) c c u) c u)
          (matMul R (matMul L DY N N u) c N u) c u :=
        matEq_symm (matEq_trans (matMul_congr_left (matMul L DY N N u) c N u hR_hcat)
          (matEq_trans (matMul_congr_right (hcatMat R1 R2 c u c) c N u hLDY_vcat)
            (matMul_hcat_vcat R1 R2 (rowBasis p DY N u) (zeroMat c u) c u c u)))
      have s3 : Γ ⊢[PRAAx] matEq (matMul R (matMul L DY N N u) c N u)
          (matMul (matMul W T c M N) Y c N u) c u := by
        have e1 := matEq_symm (matMul_assoc (Γ := Γ) R L DY c N N u)
        have e2 := matMul_congr_left DY c N u (matEq_symm hQ_RL)
        have e3 := matEq_symm (matMul_assoc (Γ := Γ) Q D Y c N N u)
        have e4 := matMul_congr_left Y c N u (matEq_symm hWT_eq)
        exact matEq_trans e1 (matEq_trans e2 (matEq_trans e3 e4))
      exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 hWTY0))
    exact matMul_eq_zero_cancel_right p R1 (rowBasis p DY N u) c u hp hDYdet.andE₁ hq1
  have hLDZ_vcat : Γ ⊢[PRAAx] matEq (matMul L DZ N N c)
      (vcatMat (subMat (matMul L DZ N N c) zero zero u c) (matMul K Z c N c) u c c) N c := by
    have hV := matEq_vcat_subMat (Γ := Γ) (matMul L DZ N N c) u c c
    have hBot : Γ ⊢[PRAAx] matEq (subMat (matMul L DZ N N c) u zero c c) (matMul K Z c N c) c c := by
      have b1 := matEq_symm (matMul_subMat_rows (Γ := Γ) L DZ u c N N c (le_refl (Γ := Γ) (u + c)))
      have b2 := matEq_symm (matMul_assoc (Γ := Γ) (subMat L u zero c N) D Z c N N c)
      exact matEq_trans b1 b2
    exact matEq_trans hV (matEq_vcatMat (matEq_refl _ u c) hBot)
  have hWTZ_fac : Γ ⊢[PRAAx] matEq (matMul (matMul W T c M N) Z c N c)
      (matMul R2 (matMul K Z c N c) c c c) c c := by
    have e1 := matMul_congr_left Z c N c hWT_eq
    have e2 := matMul_assoc (Γ := Γ) Q D Z c N N c
    have e3 := matMul_congr_left DZ c N c hQ_RL
    have e4 := matMul_assoc (Γ := Γ) R L DZ c N N c
    have e5 := matMul_congr_left (matMul L DZ N N c) c N c hR_hcat
    have e6 := matMul_congr_right (hcatMat R1 R2 c u c) c N c hLDZ_vcat
    have e7 := matMul_hcat_vcat (Γ := Γ) R1 R2 (subMat (matMul L DZ N N c) zero zero u c) (matMul K Z c N c) c u c c
    have e8 : Γ ⊢[PRAAx] matEq
        (matAdd (matMul R1 (subMat (matMul L DZ N N c) zero zero u c) c u c)
          (matMul R2 (matMul K Z c N c) c c c) c c)
        (matMul R2 (matMul K Z c N c) c c c) c c :=
      matEq_trans (RationalBlockTriangular.matAdd_congr_matEq
          (matEq_trans (matMul_congr_left _ c u c hR1_zero) (matMul_zero_left c u c _))
          (matEq_refl _ c c))
        (RationalBlockTriangular.matAdd_zero_left _ c c)
    exact matEq_trans e1 (matEq_trans e2 (matEq_trans e3 (matEq_trans e4 (matEq_trans e5
      (matEq_trans e6 (matEq_trans e7 e8))))))
  have hSplit := det_val_split_mul hp hWTZ_fac hWTZnz
  have hR2NN : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant R2 c)) :=
    integral_nonnegative p R2 c hp (integralMatrix_of_integralRect hR2Int)
  have hAdd := zle_add hR2NN (zle_refl (value p (determinant (matMul K Z c N c) c)))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant (matMul K Z c N c) c))
      (value p (determinant (matMul K Z c N c) c)) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero]
    ring
  exact zle_congr hL (zt_eq_symm hSplit.andE₂.andE₂) hAdd

/-- **Rectangular focused lifting lemma**: if `W : P × M` (`c ≤ P`) is a `p`-integral annihilator
of `T · Y` such that `(W · T) · Z` (`P × c`) has full `p`-local column rank `c`, left-reducing `W`
by `rowBasisCoord p (W · T · Z) P c` yields
`v_p(det(K · Z)) ≤ rowLatticeVal p (W · T · Z) P c`. -/
theorem focused_lifting_rect_defect_le (p T Y Z W P M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M) (hcP : Γ ⊢[PRAAx] le c P)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hW : Γ ⊢[PRAAx] integralRect p W P M)
    (hWTZint : Γ ⊢[PRAAx] integralRect p (matMul (matMul W T P M (u + c)) Z P (u + c) c) P c)
    (hWTY0 : Γ ⊢[PRAAx] matEq (matMul (matMul W T P M (u + c)) Y P (u + c) u) (zeroMat P u) P u)
    (hrankWTZ : Γ ⊢[PRAAx] hasFullColRank p (matMul (matMul W T P M (u + c)) Z P (u + c) c) P c) :
    let N := u + c
    let K := filteredKernelMat p T Y Z M u c
    Γ ⊢[PRAAx] zle (value p (determinant (matMul K Z c N c) c))
      (rowLatticeVal p (matMul (matMul W T P M N) Z P N c) P c) := by
  intro N K
  let WTZ := matMul (matMul W T P M N) Z P N c
  let C := rowBasisCoord p WTZ P c
  let R := rowBasis p WTZ P c
  let W' := matMul C W c P M
  have hCInt := rowBasisCoord_integral p WTZ P c hp hcP
  have hW'Int : Γ ⊢[PRAAx] integralRect p W' c M := integralRect_matMul p C W c P M hp hCInt hW
  have hR_eq : Γ ⊢[PRAAx] matEq (matMul (matMul W' T c M N) Z c N c) R c c :=
    matEq_trans (matMul_congr_left Z c N c (matMul_assoc C W T c P M N))
      (matMul_assoc C (matMul W T P M N) Z c P N c)
  have hW'TZint : Γ ⊢[PRAAx] integralRect p (matMul (matMul W' T c M N) Z c N c) c c :=
    integralRect_congr_matEq p _ R c c hp (wellFormedRect_matMul _ Z c N c) hR_eq
      (integralRect_matMul p C WTZ c P c hp hCInt hWTZint)
  have hW'TY0 : Γ ⊢[PRAAx] matEq (matMul (matMul W' T c M N) Y c N u) (zeroMat c u) c u :=
    matEq_trans (matMul_congr_left Y c N u (matMul_assoc C W T c P M N))
      (matEq_trans (matMul_assoc C (matMul W T P M N) Y c P N u)
        (matEq_trans (matMul_congr_right C c P u hWTY0) (matMul_zero_right c P u C)))
  have hRdet := rowBasis_det_val p WTZ P c hp hcP hrankWTZ
  have hW'TZnz := (det_val_of_matEq hp hR_eq hRdet.andE₁).andE₁
  have hW'TZval := (det_val_of_matEq hp hR_eq hRdet.andE₁).andE₂
  have hLift := focused_lifting_defect_le p T Y Z W' M u c hp hNM hrankT hB hW'Int hW'TZint hW'TY0 hW'TZnz
  exact zle_congr (zt_eq_refl _) (zt_eq_trans hW'TZval hRdet.andE₂) hLift

/-- **Focused lifting defect budget**: combines `focused_lifting_defect_le` with
`filtered_stack_defect_eq` and `rowLatticeVal_antitone` on `T · Y` vs `D · Y`, yielding the
explicit kernel bound, lower budget on `rowLatticeVal p (D · Y) N u`, and comparison with `T · Y`. -/
theorem focused_lifting_defect_budget (p T Y Z W M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hW : Γ ⊢[PRAAx] integralRect p W c M)
    (hWTZint : Γ ⊢[PRAAx] integralRect p (matMul (matMul W T c M (u + c)) Z c (u + c) c) c c)
    (hWTY0 : Γ ⊢[PRAAx] matEq (matMul (matMul W T c M (u + c)) Y c (u + c) u) (zeroMat c u) c u)
    (hWTZnz : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul W T c M (u + c)) Z c (u + c) c) c)) :
    let N := u + c
    let B := hcatMat Y Z N u c
    let D := filteredRowBasis p T Z M N c
    let K := filteredKernelMat p T Y Z M u c
    let cap := value p (determinant (matMul (matMul W T c M N) Z c N c) c)
    Γ ⊢[PRAAx] zle (value p (determinant (matMul K Z c N c) c)) cap ⋏
      zle (value p (determinant B N) + filteredRowCost p T Z M N c - cap)
        (rowLatticeVal p (matMul D Y N N u) N u) ⋏
      zle (rowLatticeVal p (matMul T Y M N u) M u) (rowLatticeVal p (matMul D Y N N u) N u) := by
  intro N B D K cap
  have hFilt := filtered_stack_defect_eq p T Y Z M u c hp hNM hrankT hB
  have hLift := focused_lifting_defect_le p T Y Z W M u c hp hNM hrankT hB hW hWTZint hWTY0 hWTZnz
  have hBudget : Γ ⊢[PRAAx] zle (value p (determinant B N) + filteredRowCost p T Z M N c - cap)
      (rowLatticeVal p (matMul D Y N N u) N u) := by
    have hNeg := zle_neg hLift
    have hSum := zle_add (zle_refl (value p (determinant B N) + filteredRowCost p T Z M N c)) hNeg
    have hEqR : Γ ⊢[PRAAx] ZT.eq
        ((value p (determinant B N) + filteredRowCost p T Z M N c) -
          value p (determinant (matMul K Z c N c) c))
        (rowLatticeVal p (matMul D Y N N u) N u) := by
      refine ZT.derive ?_
      have ef := ZT.toZ_eq hFilt.andE₂.andE₂.andE₂
      simp only [ZT.toZ_sub, ZT.toZ_add] at ef ⊢
      linear_combination ef
    exact zle_congr (zt_eq_refl _) hEqR hSum
  have hAnti := (rowLatticeVal_antitone p (matMul D Y N N u) (matMul T Y M N u)
      (RationalLocalLattice.filteredRowBasisCoord p T Z M N c) N M u hp
      (ipra_le_add_right u c) (le_trans (ipra_le_add_right u c) hNM)
      (RationalLocalLattice.filteredRowBasisCoord_integral p T Z M N c hp hNM)
      (matEq_trans (matMul_congr_left Y N N u (RationalLocalLattice.filteredRowBasis_eq_coord_T p T Z M N c))
        (matMul_assoc (RationalLocalLattice.filteredRowBasisCoord p T Z M N c) T Y N M N u))
      hFilt.andE₁).andE₂
  exact .andI hLift (.andI hBudget hAnti)

/-- **Full-rank defect vanishing**: when `TB := T · [Y | Z]` (`M × N`, `N = u + c`) is `p`-integral
with full `F_p`-rank (`rowLatticeVal p TB M N = 0`) and `det B ≠ 0`, `T` has full column rank `N`
and the filtered kernel defect `value p (det(filteredKernelMat · Z))` vanishes identically (`= 0`). -/
theorem filtered_defect_zero_of_full_rank (p T Y Z M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hTBInt : Γ ⊢[PRAAx] integralRect p (matMul T (hcatMat Y Z (u + c) u c) M (u + c) (u + c)) M (u + c))
    (hrankTB : Γ ⊢[PRAAx] hasFullColRank p (matMul T (hcatMat Y Z (u + c) u c) M (u + c) (u + c)) M (u + c))
    (hTB0 : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p (matMul T (hcatMat Y Z (u + c) u c) M (u + c) (u + c)) M (u + c))
      (ZT.ofNat zero)) :
    let N := u + c
    let K := filteredKernelMat p T Y Z M u c
    Γ ⊢[PRAAx] hasFullColRank p T M N ⋏
      ZT.eq (value p (determinant (matMul K Z c N c) c)) (ZT.ofNat zero) := by
  intro N K
  let B := hcatMat Y Z N u c
  let TB := matMul T B M N N
  let RB := rowBasis p TB M N
  let CB := rowBasisCoord p TB M N
  have hCBInt := rowBasisCoord_integral p TB M N hp hNM
  have hRBInt : Γ ⊢[PRAAx] integralRect p RB N N := integralRect_matMul p CB TB N M N hp hCBInt hTBInt
  have hRBdet := rowBasis_det_val p TB M N hp hNM hrankTB
  have hRB0 : Γ ⊢[PRAAx] ZT.eq (value p (determinant RB N)) (ZT.ofNat zero) :=
    zt_eq_trans hRBdet.andE₂ hTB0
  have hRBuni := unimodular_of_det_val_zero p RB N hp hRBInt hRBdet.andE₁ hRB0
  let RBinv := localSmithInv p RB N
  have hRBinvInt : Γ ⊢[PRAAx] integralRect p RBinv N N := hRBuni.andE₂.andE₁
  have hRBinv_mul : Γ ⊢[PRAAx] matEq (matMul RBinv RB N N N) (identityMat N) N N := hRBuni.andE₂.andE₂.andE₂
  let U := matMul RBinv CB N N M
  have hUInt : Γ ⊢[PRAAx] integralRect p U N M := integralRect_matMul p RBinv CB N N M hp hRBinvInt hCBInt
  have hUTB_id : Γ ⊢[PRAAx] matEq (matMul (matMul U T N M N) B N N N) (identityMat N) N N := by
    have s1 := matMul_assoc (Γ := Γ) U T B N M N N
    have s3 := matMul_assoc (Γ := Γ) RBinv CB TB N N M N
    exact matEq_trans s1 (matEq_trans s3 hRBinv_mul)
  have hIdnz : Γ ⊢[PRAAx] nonzero (determinant (identityMat N) N) :=
    (unimodular_det_unit p (identityMat N) (identityMat N) N hp
      (RationalMatrixAlgebra.unimodular_identity p N hp)).andE₁
  have hSplitUT := det_val_split_mul hp (matEq_symm hUTB_id) hIdnz
  have hrankT : Γ ⊢[PRAAx] hasFullColRank p T M N :=
    fullColRank_of_witness p T U M N hp hNM hUInt hSplitUT.andE₁
  let W := subMat U u zero c M
  have hWInt : Γ ⊢[PRAAx] integralRect p W c M :=
    integralRect_subMat p U u zero c M N M (le_refl (u + c))
      (le_congr (ipra_zero_add M).eqSymm (.eqRefl _) (le_refl M)) hUInt
  have hUTY_eq : Γ ⊢[PRAAx] matEq (matMul (matMul U T N M N) Y N N u)
      (vcatMat (identityMat u) (zeroMat c u) u c u) N u := by
    have s1 := matEq_symm (matMul_congr_right (matMul U T N M N) N N u (hcat_mul_top_unit (Γ := Γ) Y Z u c))
    have s2 := matEq_symm (matMul_assoc (Γ := Γ) (matMul U T N M N) B (vcatMat (identityMat u) (zeroMat c u) u c u) N N N u)
    have s3 := matMul_congr_left (vcatMat (identityMat u) (zeroMat c u) u c u) N N u hUTB_id
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matMul_id_left _ N u)))
  have hUTZ_eq : Γ ⊢[PRAAx] matEq (matMul (matMul U T N M N) Z N N c)
      (vcatMat (zeroMat u c) (identityMat c) u c c) N c := by
    have s1 := matEq_symm (matMul_congr_right (matMul U T N M N) N N c (hcat_mul_bot_unit (Γ := Γ) Y Z u c))
    have s2 := matEq_symm (matMul_assoc (Γ := Γ) (matMul U T N M N) B (vcatMat (zeroMat u c) (identityMat c) u c c) N N N c)
    have s3 := matMul_congr_left (vcatMat (zeroMat u c) (identityMat c) u c c) N N c hUTB_id
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matMul_id_left _ N c)))
  have hWTY0 : Γ ⊢[PRAAx] matEq (matMul (matMul W T c M N) Y c N u) (zeroMat c u) c u := by
    have t1 := matMul_congr_left Y c N u (matMul_subMat_rows (Γ := Γ) U T u c N M N (le_refl (Γ := Γ) (u + c)))
    have t2 := matMul_subMat_rows (Γ := Γ) (matMul U T N M N) Y u c N N u (le_refl (Γ := Γ) (u + c))
    have t3 := matEq_subMat (le_refl (u + c)) (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_refl u)) hUTY_eq
    have t4 := matEq_subMat_vcat_bot (Γ := Γ) (identityMat u) (zeroMat c u) u c u
    exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4))
  have hWTZ_id : Γ ⊢[PRAAx] matEq (matMul (matMul W T c M N) Z c N c) (identityMat c) c c := by
    have t1 := matMul_congr_left Z c N c (matMul_subMat_rows (Γ := Γ) U T u c N M N (le_refl (Γ := Γ) (u + c)))
    have t2 := matMul_subMat_rows (Γ := Γ) (matMul U T N M N) Z u c N N c (le_refl (Γ := Γ) (u + c))
    have t3 := matEq_subMat (le_refl (u + c)) (le_congr (ipra_zero_add c).eqSymm (.eqRefl _) (le_refl c)) hUTZ_eq
    have t4 := matEq_subMat_vcat_bot (Γ := Γ) (zeroMat u c) (identityMat c) u c c
    exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4))
  have hWTZint : Γ ⊢[PRAAx] integralRect p (matMul (matMul W T c M N) Z c N c) c c :=
    integralRect_congr_matEq p _ (identityMat c) c c hp (wellFormedRect_matMul _ Z c N c)
      hWTZ_id (integralRect_identityMat p c hp)
  have hIdc := unimodular_det_unit p (identityMat c) (identityMat c) c hp
    (RationalMatrixAlgebra.unimodular_identity p c hp)
  have hWTZval := det_val_of_matEq hp hWTZ_id hIdc.andE₁
  have hLift := focused_lifting_defect_le p T Y Z W M u c hp hNM hrankT hB hWInt hWTZint hWTY0 hWTZval.andE₁
  have hFilt := filtered_stack_defect_eq p T Y Z M u c hp hNM hrankT hB
  have hUb : Γ ⊢[PRAAx] zle (value p (determinant (matMul K Z c N c) c)) (ZT.ofNat zero) :=
    zle_congr (zt_eq_refl _) (zt_eq_trans hWTZval.andE₂ hIdc.andE₂) hLift
  exact .andI hrankT (zle_antisymm hUb hFilt.andE₂.andE₂.andE₁)

/-! ## Section 2: Noether Second Isomorphism & Bounded `k`-Fold Lattice Intersections -/

/-- Explicit Smith-based lattice intersection `A ∩ B` (`N × N`), given by the bottom-left
`N × N` block of `ratSmithL p (vcatMat A B N N N) (N + N) N` multiplying `A`. -/
def latticeInterBasis (p A B N : PTm n) : PTm n :=
  matMul (subMat (ratSmithL p (vcatMat A B N N N) (N + N) N) N zero N N) A N N N

ipra_subst latticeInterBasis [subst_matMul, subst_subMat, subst_ratSmithL, subst_vcatMat]

private theorem latticeInter_blocks_rel (p A B N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let S := vcatMat A B N N N
    let L := ratSmithL p S (N + N) N
    let U1 := subMat L N zero N N
    let U2 := subMat L N N N N
    Γ ⊢[PRAAx] matEq (matMul L S (N + N) (N + N) N)
        (vcatMat (rowBasis p S (N + N) N) (zeroMat N N) N N N) (N + N) N ⋏
      matEq (matAdd (matMul U1 A N N N) (matMul U2 B N N N) N N) (zeroMat N N) N N ⋏
      matEq (matMul U1 A N N N) (matNeg (matMul U2 B N N N) N N) N N ⋏
      matEq (matMul U1 A N N N) (matMul (matNeg U2 N N) B N N N) N N := by
  intro S L U1 U2
  have hLS : Γ ⊢[PRAAx] matEq (matMul L S (N + N) (N + N) N)
      (vcatMat (rowBasis p S (N + N) N) (zeroMat N N) N N N) (N + N) N := by
    have hV := matEq_vcat_subMat (Γ := Γ) (matMul L S (N + N) (N + N) N) N N N
    have hTop : Γ ⊢[PRAAx] matEq (subMat (matMul L S (N + N) (N + N) N) zero zero N N)
        (rowBasis p S (N + N) N) N N :=
      matEq_symm (matMul_subMat_rows L S zero N (N + N) (N + N) N
        (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)))
    exact matEq_trans hV (matEq_vcatMat hTop (ratSmithL_mul_bot_zero p S N N hp))
  have hLbot : Γ ⊢[PRAAx] matEq (subMat L N zero N (N + N)) (hcatMat U1 U2 N N N) N (N + N) :=
    subMat_row_split_hcat L N N N N
  have hAdd0 : Γ ⊢[PRAAx] matEq (matAdd (matMul U1 A N N N) (matMul U2 B N N N) N N) (zeroMat N N) N N := by
    have b1 := matEq_symm (matMul_hcat_vcat (Γ := Γ) U1 U2 A B N N N N)
    have b2 := matMul_congr_left S N (N + N) N (matEq_symm hLbot)
    have b3 := matMul_subMat_rows (Γ := Γ) L S N N (N + N) (N + N) N (le_refl (Γ := Γ) (N + N))
    have b4 := matEq_subMat (le_refl (N + N)) (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hLS
    have b5 := matEq_subMat_vcat_bot (Γ := Γ) (rowBasis p S (N + N) N) (zeroMat N N) N N N
    exact matEq_trans b1 (matEq_trans b2 (matEq_trans b3 (matEq_trans b4 b5)))
  have hNeg1 : Γ ⊢[PRAAx] matEq (matMul U1 A N N N) (matNeg (matMul U2 B N N N) N N) N N :=
    matEq_eq_matNeg_of_matAdd_zero hAdd0
  have hNeg2 : Γ ⊢[PRAAx] matEq (matMul U1 A N N N) (matMul (matNeg U2 N N) B N N N) N N :=
    matEq_trans hNeg1 (matNeg_matMul_left U2 B N N N)
  exact .andI hLS (.andI hAdd0 (.andI hNeg1 hNeg2))

/-- **Noether's Second Isomorphism Theorem** for `p`-local row lattices:
`v_p(det(A ∩ B)) + rowLatticeVal p (vcatMat A B) = v_p(det A) + v_p(det B)`. -/
theorem latticeInter_val_add_sum_eq (p A B N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A N))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B N)) :
    let W := latticeInterBasis p A B N
    let S := vcatMat A B N N N
    Γ ⊢[PRAAx] nonzero (determinant W N) ⋏ hasFullColRank p S (N + N) N ⋏
      ZT.eq (value p (determinant W N) + rowLatticeVal p S (N + N) N)
        (value p (determinant A N) + value p (determinant B N)) := by
  intro W S
  let L := ratSmithL p S (N + N) N
  let E := blockLowerTri A B B N N
  let M := matMul L E (N + N) (N + N) (N + N)
  let U1 := subMat L N zero N N
  let U2 := subMat L N N N N
  have hRel := latticeInter_blocks_rel p A B N hp
  have hLS := hRel.andE₁
  have hLuni := rat_local_smith_unimodular_left p S (N + N) N hp
  have hLdet := unimodular_det_unit p L (ratSmithLinv p S (N + N) N) (N + N) hp hLuni
  have hSrank : Γ ⊢[PRAAx] hasFullColRank p S (N + N) N := by
    let C := hcatMat (identityMat N) (zeroMat N N) N N N
    have hCInt := integralRect_hcatMat p (identityMat N) (zeroMat N N) N N N
      (integralRect_identityMat p N hp) (integralRect_zeroMat p N N hp)
    have hCA : Γ ⊢[PRAAx] matEq (matMul C S N (N + N) N) A N N := by
      have m1 := matMul_hcat_vcat (Γ := Γ) (identityMat N) (zeroMat N N) A B N N N N
      have m2 : Γ ⊢[PRAAx] matEq
          (matAdd (matMul (identityMat N) A N N N) (matMul (zeroMat N N) B N N N) N N)
          (matAdd A (zeroMat N N) N N) N N :=
        RationalBlockTriangular.matAdd_congr_matEq (matMul_id_left A N N) (matMul_zero_left N N N B)
      exact matEq_trans m1 (matEq_trans m2 (RationalBlockTriangular.matAdd_zero_right A N N))
    have hCA_nz := (det_val_of_matEq hp hCA hA).andE₁
    exact fullColRank_of_witness p S C (N + N) N hp (ipra_le_add_right N N) hCInt hCA_nz
  have hSumDet := rowBasis_det_val p S (N + N) N hp (ipra_le_add_right N N) hSrank
  have hE_hcat : Γ ⊢[PRAAx] matEq E (hcatMat S (vcatMat (zeroMat N N) B N N N) (N + N) N N) (N + N) (N + N) := by
    refine matEq_intro E _ (N + N) (N + N) ?_
    let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B); let N₂ := Syn.shift (Syn.shift N)
    let E₂ := blockLowerTri A₂ B₂ B₂ N₂ N₂
    let S₂ := vcatMat A₂ B₂ N₂ N₂ N₂
    let Δ := lt (var 0) (N₂ + N₂) :: lt (var 1) (N₂ + N₂) :: Γ.map (Fm.shift ∘ Fm.shift)
    have e : Δ ⊢[PRAAx] cell E₂ (var 1) (var 0) ≐
        cell (hcatMat S₂ (vcatMat (zeroMat N₂ N₂) B₂ N₂ N₂ N₂) (N₂ + N₂) N₂ N₂) (var 1) (var 0) := by
      refine .orE (lt_or_le (var 1) N₂) ?_ ?_
      · refine .orE (lt_or_le (var 0) N₂) ?_ ?_
        · let Δtl := lt (var 0) N₂ :: lt (var 1) N₂ :: Δ
          exact ((RationalBlockTriangular.blockLowerTri_tl A₂ B₂ B₂ N₂ N₂ (var 1) (var 0)
              (Prf.hyp0.wk : Δtl ⊢[PRAAx] _) Prf.hyp0).eqTrans
            (RationalBlockMatrices.vcatMat_top A₂ B₂ N₂ N₂ N₂ (var 1) (var 0)
              Prf.hyp0.wk Prf.hyp0).eqSymm).eqTrans
            (RationalBlockMatrices.hcatMat_left S₂ _ (N₂ + N₂) N₂ N₂ (var 1) (var 0)
              Prf.hyp1.wk.wk Prf.hyp0).eqSymm
        · let Δtr := le N₂ (var 0) :: lt (var 1) N₂ :: Δ
          have hjN : Δtr ⊢[PRAAx] lt (PTm.monus (var 0) N₂) N₂ :=
            ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
          exact ((RationalBlockTriangular.blockLowerTri_tr A₂ B₂ B₂ N₂ N₂ (var 1) (var 0)
              (Prf.hyp0.wk : Δtr ⊢[PRAAx] _) Prf.hyp0 Prf.hyp0.wk.wk).eqTrans
            ((zeroMat_at N₂ N₂ (var 1) (PTm.monus (var 0) N₂) Prf.hyp0.wk hjN).eqSymm.eqTrans
              (RationalBlockMatrices.vcatMat_top (zeroMat N₂ N₂) B₂ N₂ N₂ N₂
                (var 1) (PTm.monus (var 0) N₂) Prf.hyp0.wk hjN).eqSymm)).eqTrans
            (RationalBlockMatrices.hcatMat_right S₂ _ (N₂ + N₂) N₂ N₂ (var 1) (var 0)
              Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm
      · refine .orE (lt_or_le (var 0) N₂) ?_ ?_
        · let Δbl := lt (var 0) N₂ :: le N₂ (var 1) :: Δ
          have hiN : Δbl ⊢[PRAAx] lt (PTm.monus (var 1) N₂) N₂ :=
            ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
          exact ((RationalBlockTriangular.blockLowerTri_bl A₂ B₂ B₂ N₂ N₂ (var 1) (var 0)
              (Prf.hyp0.wk : Δbl ⊢[PRAAx] _) Prf.hyp1.wk.wk Prf.hyp0).eqTrans
            (RationalBlockMatrices.vcatMat_bot A₂ B₂ N₂ N₂ N₂ (var 1) (var 0)
              Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqSymm).eqTrans
            (RationalBlockMatrices.hcatMat_left S₂ _ (N₂ + N₂) N₂ N₂ (var 1) (var 0)
              Prf.hyp1.wk.wk Prf.hyp0).eqSymm
        · let Δbr := le N₂ (var 0) :: le N₂ (var 1) :: Δ
          have hiN : Δbr ⊢[PRAAx] lt (PTm.monus (var 1) N₂) N₂ :=
            ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
          have hjN : Δbr ⊢[PRAAx] lt (PTm.monus (var 0) N₂) N₂ :=
            ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
          exact ((RationalBlockTriangular.blockLowerTri_br A₂ B₂ B₂ N₂ N₂ (var 1) (var 0)
              (Prf.hyp0.wk : Δbr ⊢[PRAAx] _) Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk).eqTrans
            (RationalBlockMatrices.vcatMat_bot (zeroMat N₂ N₂) B₂ N₂ N₂ N₂
              (var 1) (PTm.monus (var 0) N₂) Prf.hyp0.wk Prf.hyp1.wk.wk hjN).eqSymm).eqTrans
            (RationalBlockMatrices.hcatMat_right S₂ _ (N₂ + N₂) N₂ N₂ (var 1) (var 0)
              Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm
    simpa only [Δ, E, S, E₂, S₂, A₂, B₂, N₂, Syn.shift, subst_vcatMat, subst_hcatMat,
      subst_zeroMat, RationalBlockTriangular.subst_blockLowerTri, PTm.subst_add] using rationalEq_of_eq e
  have hM_hcat : Γ ⊢[PRAAx] matEq M
      (hcatMat (matMul L S (N + N) (N + N) N)
        (matMul L (vcatMat (zeroMat N N) B N N N) (N + N) (N + N) N) (N + N) N N) (N + N) (N + N) :=
    matEq_trans (matMul_congr_right L (N + N) (N + N) (N + N) hE_hcat)
      (matMul_hcat_right L S (vcatMat (zeroMat N N) B N N N) (N + N) (N + N) N N)
  have hM_bl : Γ ⊢[PRAAx] matEq (subMat M N zero N N) (zeroMat N N) N N := by
    have s1 := matEq_subMat (le_refl (N + N)) (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) hM_hcat
    have s2 := subMat_hcat_left_gen (Γ := Γ) (matMul L S (N + N) (N + N) N)
      (matMul L (vcatMat (zeroMat N N) B N N N) (N + N) (N + N) N) N N (N + N) N N (le_refl (Γ := Γ) (N + N))
    have s3 := matEq_subMat (le_refl (N + N)) (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hLS
    have s4 := matEq_subMat_vcat_bot (Γ := Γ) (rowBasis p S (N + N) N) (zeroMat N N) N N N
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))
  have hM_tl : Γ ⊢[PRAAx] matEq (subMat M zero zero N N) (rowBasis p S (N + N) N) N N := by
    have leN : Γ ⊢[PRAAx] le (zero + N) (N + N) :=
      le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)
    have s1 := matEq_subMat leN leN hM_hcat
    have s2 := subMat_hcat_left_gen (Γ := Γ) (matMul L S (N + N) (N + N) N)
      (matMul L (vcatMat (zeroMat N N) B N N N) (N + N) (N + N) N) zero N (N + N) N N leN
    have s3 := matEq_subMat leN (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hLS
    have s4 := RationalLocalDefect.matEq_subMat_vcat_top (Γ := Γ) (rowBasis p S (N + N) N) (zeroMat N N) N N N
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))
  have hM_br : Γ ⊢[PRAAx] matEq (subMat M N N N N) (matNeg W N N) N N := by
    have s1 := matEq_subMat (le_refl (N + N)) (le_refl (N + N)) hM_hcat
    have s2 := subMat_hcat_right_gen (Γ := Γ) (matMul L S (N + N) (N + N) N)
      (matMul L (vcatMat (zeroMat N N) B N N N) (N + N) (N + N) N) N N (N + N) N N (le_refl (Γ := Γ) (N + N))
    have s3 := matEq_symm (matMul_subMat_rows (Γ := Γ) L (vcatMat (zeroMat N N) B N N N) N N (N + N) (N + N) N (le_refl (Γ := Γ) (N + N)))
    have s4 := matMul_congr_left (vcatMat (zeroMat N N) B N N N) N (N + N) N (subMat_row_split_hcat (Γ := Γ) L N N N N)
    have s5 := matMul_hcat_vcat (Γ := Γ) U1 U2 (zeroMat N N) B N N N N
    have s6 : Γ ⊢[PRAAx] matEq
        (matAdd (matMul U1 (zeroMat N N) N N N) (matMul U2 B N N N) N N) (matMul U2 B N N N) N N :=
      matEq_trans (RationalBlockTriangular.matAdd_congr_matEq (matMul_zero_right N N N U1) (matEq_refl _ N N))
        (RationalBlockTriangular.matAdd_zero_left _ N N)
    have s7 : Γ ⊢[PRAAx] matEq (matMul U2 B N N N) (matNeg W N N) N N :=
      matEq_eq_matNeg_of_matAdd_zero (matEq_trans (RationalBlockTriangular.matAdd_comm _ _ N N) hRel.andE₂.andE₁)
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 (matEq_trans s5 (matEq_trans s6 s7)))))
  have hM_tri : Γ ⊢[PRAAx] matEq M
      (blockUpperTri (rowBasis p S (N + N) N) (subMat M zero N N N) (matNeg W N N) N N) (N + N) (N + N) :=
    matEq_trans (matEq_blockUpperTri_of_subMat_zero M N N hM_bl)
      (RationalBlockTriangular.matEq_blockUpperTri hM_tl (matEq_refl _ N N) hM_br)
  have hE_det := determinant_blockLowerTri (Γ := Γ) A B B N N
  have hAB_nz : Γ ⊢[PRAAx] nonzero (determinant E (N + N)) ⋏
      ZT.eq (value p (determinant E (N + N))) (value p (determinant A N) + value p (determinant B N)) := by
    have vm := value_multiply p (determinant A N) (determinant B N) hp hA hB
    have cv := congr_value p (determinant E (N + N)) _ hp vm.andE₁ hE_det
    exact .andI cv.andE₁ (ZT.derive ((ZT.toZ_eq cv.andE₂).trans (ZT.toZ_eq vm.andE₂)))
  have hM_val := det_val_mul_right hp hLdet.andE₁ hAB_nz.andE₁
  have hTriDet := rationalEq_trans (determinant_congr_matEq M
      (blockUpperTri (rowBasis p S (N + N) N) (subMat M zero N N N) (matNeg W N N) N N) (N + N) hM_tri)
    (determinant_blockUpperTri (rowBasis p S (N + N) N) (subMat M zero N N N) (matNeg W N N) N N)
  have hTriNz := nonzero_of_rationalEq hM_val.andE₁ (rationalEq_symm hTriDet)
  have hTriParts := (RationalLocalSmith.nonzero_multiply_iff
    (determinant (rowBasis p S (N + N) N) N) (determinant (matNeg W N N) N)).iffMp hTriNz
  have hW_nz : Γ ⊢[PRAAx] nonzero (determinant W N) := by
    have hNegNeg := det_val_matNeg hp hTriParts.andE₂
    have hNN_eq : Γ ⊢[PRAAx] matEq W (matNeg (matNeg W N N) N N) N N :=
      matEq_eq_matNeg_of_matAdd_zero (RationalBlockTriangular.matAdd_neg_cancel W N N)
    exact (det_val_of_matEq hp hNN_eq hNegNeg.andE₁).andE₁
  have hNegW := det_val_matNeg hp hW_nz
  have hvmT := value_multiply p (determinant (rowBasis p S (N + N) N) N) (determinant (matNeg W N N) N)
    hp hSumDet.andE₁ hNegW.andE₁
  have hvcT := congr_value p (determinant M (N + N)) _ hp hvmT.andE₁ hTriDet
  refine .andI hW_nz (.andI hSrank (ZT.derive ?_))
  have eM := ZT.toZ_eq hM_val.andE₂
  have eL := ZT.toZ_eq hLdet.andE₂
  have eE := ZT.toZ_eq hAB_nz.andE₂
  have ec := ZT.toZ_eq hvcT.andE₂
  have em := ZT.toZ_eq hvmT.andE₂
  have es := ZT.toZ_eq hSumDet.andE₂
  have en := ZT.toZ_eq hNegW.andE₂
  simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at eM eL eE em ⊢
  linear_combination eM + eL + eE - ec - em - es - en

/-- Explicit left-factor witness `P` witnessing `C1 · A = C2 · B = P · (A ∩ B)`. -/
def latticeInterFactor (p A B C1 C2 P N : PTm n) : PTm n :=
  subMat (matMul (hcatMat C1 (matNeg C2 P N) P N N)
    (ratSmithLinv p (vcatMat A B N N N) (N + N) N) P (N + N) (N + N)) zero N P N

ipra_subst latticeInterFactor [subst_subMat, subst_matMul, subst_hcatMat, subst_matNeg,
  subst_ratSmithLinv, subst_vcatMat]

private theorem subMat_bot_top_left (L N : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (subMat L N zero N (N + N)) zero zero N N) (subMat L N zero N N) N N := by
  refine matEq_intro _ _ N N ?_
  let L₂ := Syn.shift (Syn.shift L); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have e1 : Δ ⊢[PRAAx] cell (subMat (subMat L₂ N₂ zero N₂ (N₂ + N₂)) zero zero N₂ N₂) (var 1) (var 0) ≐
      cell (subMat L₂ N₂ zero N₂ (N₂ + N₂)) (var 1) (var 0) :=
    subMat_zero_at _ N₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have e2 : Δ ⊢[PRAAx] cell (subMat L₂ N₂ zero N₂ (N₂ + N₂)) (var 1) (var 0) ≐
      cell L₂ (N₂ + var 1) (zero + var 0) :=
    RationalBlockMatrices.subMat_at L₂ N₂ zero N₂ (N₂ + N₂) (var 1) (var 0)
      Prf.hyp1 (lt_of_lt_of_le Prf.hyp0 (ipra_le_add_right N₂ N₂))
  have e3 : Δ ⊢[PRAAx] cell (subMat L₂ N₂ zero N₂ N₂) (var 1) (var 0) ≐
      cell L₂ (N₂ + var 1) (zero + var 0) :=
    RationalBlockMatrices.subMat_at L₂ N₂ zero N₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, L₂, N₂, Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero, PTm.subst_add] using
    rationalEq_of_eq ((e1.eqTrans e2).eqTrans e3.eqSymm)

/-- **Left-factor containment & universal property** for `W := latticeInterBasis p A B N`:
`W = U1 · A = (-U2) · B` with `p`-integral left factors, and any common left multiple
`X ~ C1 · A ~ C2 · B` (`C1, C2` `p`-integral `P × N`) factors `p`-integrally through `W`
via `F := latticeInterFactor p A B C1 C2 P N`. -/
theorem latticeInter_universal (p A B C1 C2 P N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A N))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B N))
    (hC1 : Γ ⊢[PRAAx] integralRect p C1 P N)
    (hC2 : Γ ⊢[PRAAx] integralRect p C2 P N)
    (hEq : Γ ⊢[PRAAx] matEq (matMul C1 A P N N) (matMul C2 B P N N) P N) :
    let S := vcatMat A B N N N
    let L := ratSmithL p S (N + N) N
    let U1 := subMat L N zero N N
    let U2neg := matNeg (subMat L N N N N) N N
    let W := latticeInterBasis p A B N
    let F := latticeInterFactor p A B C1 C2 P N
    Γ ⊢[PRAAx] integralRect p U1 N N ⋏
      integralRect p U2neg N N ⋏
      matEq W (matMul U1 A N N N) N N ⋏
      matEq W (matMul U2neg B N N N) N N ⋏
      integralRect p F P N ⋏
      matEq (matMul C1 A P N N) (matMul F W P N N) P N := by
  intro S L U1 U2neg W F
  have hRel := latticeInter_blocks_rel p A B N hp
  have hLS := hRel.andE₁
  have hLuni := rat_local_smith_unimodular_left p S (N + N) N hp
  have hLInt := hLuni.andE₁
  have hLinvInt := hLuni.andE₂.andE₁
  have hLinvL := hLuni.andE₂.andE₂.andE₂
  have hU1Int : Γ ⊢[PRAAx] integralRect p U1 N N :=
    integralRect_subMat p L N zero N N (N + N) (N + N) (le_refl (N + N))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) hLInt
  have hU2Int : Γ ⊢[PRAAx] integralRect p (subMat L N N N N) N N :=
    integralRect_subMat p L N N N N (N + N) (N + N) (le_refl (N + N)) (le_refl (N + N)) hLInt
  have hU2negInt : Γ ⊢[PRAAx] integralRect p U2neg N N := integralRect_matNeg p _ N N hp hU2Int
  have hNoether := latticeInter_val_add_sum_eq p A B N hp hA hB
  have hSrank := hNoether.andE₂.andE₁
  have hSumDet := rowBasis_det_val p S (N + N) N hp (ipra_le_add_right N N) hSrank
  let C := hcatMat C1 (matNeg C2 P N) P N N
  have hCInt : Γ ⊢[PRAAx] integralRect p C P (N + N) :=
    integralRect_hcatMat p C1 (matNeg C2 P N) P N N hC1 (integralRect_matNeg p C2 P N hp hC2)
  let R := matMul C (ratSmithLinv p S (N + N) N) P (N + N) (N + N)
  have hRInt : Γ ⊢[PRAAx] integralRect p R P (N + N) :=
    integralRect_matMul p C (ratSmithLinv p S (N + N) N) P (N + N) (N + N) hp hCInt hLinvInt
  have hFInt : Γ ⊢[PRAAx] integralRect p F P N :=
    integralRect_subMat p R zero N P N P (N + N)
      (le_congr (ipra_zero_add P).eqSymm (.eqRefl _) (le_refl P)) (le_refl (N + N)) hRInt
  let R1 := subMat R zero zero P N
  have hR_hcat : Γ ⊢[PRAAx] matEq R (hcatMat R1 F P N N) P (N + N) := matEq_hcat_subMat R P N N
  have hCS0 : Γ ⊢[PRAAx] matEq (matMul C S P (N + N) N) (zeroMat P N) P N := by
    have s1 := matMul_hcat_vcat (Γ := Γ) C1 (matNeg C2 P N) A B P N N N
    have s2 : Γ ⊢[PRAAx] matEq
        (matAdd (matMul C1 A P N N) (matMul (matNeg C2 P N) B P N N) P N)
        (matAdd (matMul C1 A P N N) (matNeg (matMul C2 B P N N) P N) P N) P N :=
      RationalBlockTriangular.matAdd_congr_matEq (matEq_refl _ P N)
        (matEq_symm (matNeg_matMul_left C2 B P N N))
    have s3 := RationalBlockTriangular.matAdd_congr_matEq hEq (matEq_refl (matNeg (matMul C2 B P N N) P N) P N)
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (RationalBlockTriangular.matAdd_neg_cancel _ P N)))
  have hC_RL : Γ ⊢[PRAAx] matEq C (matMul R L P (N + N) (N + N)) P (N + N) :=
    matEq_trans (matEq_symm (matMul_id_right C P (N + N)))
      (matEq_trans (matMul_congr_right C P (N + N) (N + N) (matEq_symm hLinvL))
        (matEq_symm (matMul_assoc C (ratSmithLinv p S (N + N) N) L P (N + N) (N + N) (N + N))))
  have hR1_zero : Γ ⊢[PRAAx] matEq R1 (zeroMat P N) P N := by
    have hq1 : Γ ⊢[PRAAx] matEq (matMul R1 (rowBasis p S (N + N) N) P N N) (zeroMat P N) P N := by
      have s1 : Γ ⊢[PRAAx] matEq (matMul R1 (rowBasis p S (N + N) N) P N N)
          (matAdd (matMul R1 (rowBasis p S (N + N) N) P N N) (matMul F (zeroMat N N) P N N) P N) P N :=
        matEq_symm (matEq_trans (RationalBlockTriangular.matAdd_congr_matEq (matEq_refl _ P N)
            (matMul_zero_right P N N F))
          (RationalBlockTriangular.matAdd_zero_right _ P N))
      have s2 : Γ ⊢[PRAAx] matEq
          (matAdd (matMul R1 (rowBasis p S (N + N) N) P N N) (matMul F (zeroMat N N) P N N) P N)
          (matMul R (matMul L S (N + N) (N + N) N) P (N + N) N) P N :=
        matEq_symm (matEq_trans (matMul_congr_left (matMul L S (N + N) (N + N) N) P (N + N) N hR_hcat)
          (matEq_trans (matMul_congr_right (hcatMat R1 F P N N) P (N + N) N hLS)
            (matMul_hcat_vcat R1 F (rowBasis p S (N + N) N) (zeroMat N N) P N N N)))
      have s3 : Γ ⊢[PRAAx] matEq (matMul R (matMul L S (N + N) (N + N) N) P (N + N) N)
          (matMul C S P (N + N) N) P N :=
        matEq_trans (matEq_symm (matMul_assoc R L S P (N + N) (N + N) N))
          (matMul_congr_left S P (N + N) N (matEq_symm hC_RL))
      exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 hCS0))
    exact matMul_eq_zero_cancel_right p R1 (rowBasis p S (N + N) N) P N hp hSumDet.andE₁ hq1
  have hC1_FU1 : Γ ⊢[PRAAx] matEq C1 (matMul F U1 P N N) P N := by
    have e1 := matEq_symm (matEq_subMat_hcat_left (Γ := Γ) C1 (matNeg C2 P N) P N N)
    have e2 := matEq_subMat (le_congr (ipra_zero_add P).eqSymm (.eqRefl _) (le_refl P))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) hC_RL
    have e3 : Γ ⊢[PRAAx] matEq (matMul R L P (N + N) (N + N))
        (matMul F (subMat L N zero N (N + N)) P N (N + N)) P (N + N) := by
      have q1 := matMul_congr_left L P (N + N) (N + N) (matEq_trans hR_hcat (matEq_hcatMat hR1_zero (matEq_refl F P N)))
      have q2 := matMul_congr_right (hcatMat (zeroMat P N) F P N N) P (N + N) (N + N) (matEq_vcat_subMat (Γ := Γ) L N N (N + N))
      have q3 := matMul_hcat_vcat (Γ := Γ) (zeroMat P N) F (subMat L zero zero N (N + N)) (subMat L N zero N (N + N)) P N N (N + N)
      have q4 : Γ ⊢[PRAAx] matEq
          (matAdd (matMul (zeroMat P N) (subMat L zero zero N (N + N)) P N (N + N))
            (matMul F (subMat L N zero N (N + N)) P N (N + N)) P (N + N))
          (matMul F (subMat L N zero N (N + N)) P N (N + N)) P (N + N) :=
        matEq_trans (RationalBlockTriangular.matAdd_congr_matEq (matMul_zero_left P N (N + N) _)
            (matEq_refl _ P (N + N)))
          (RationalBlockTriangular.matAdd_zero_left _ P (N + N))
      exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
    have e4 := matEq_subMat (le_congr (ipra_zero_add P).eqSymm (.eqRefl _) (le_refl P))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) e3
    have e5 := matEq_symm (matMul_subMat_cols (Γ := Γ) F (subMat L N zero N (N + N)) P N zero N (N + N)
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)))
    have e6 := matMul_congr_right F P N N (subMat_bot_top_left (Γ := Γ) L N)
    exact matEq_trans e1 (matEq_trans e2 (matEq_trans e4 (matEq_trans e5 e6)))
  have hC1A_FW : Γ ⊢[PRAAx] matEq (matMul C1 A P N N) (matMul F W P N N) P N :=
    matEq_trans (matMul_congr_left A P N N hC1_FU1) (matMul_assoc F U1 A P N N N)
  exact .andI hU1Int (.andI hU2negInt (.andI (matEq_refl W N N) (.andI hRel.andE₂.andE₂.andE₂ (.andI hFInt hC1A_FW))))

/-- When `A, B` (`N × N`) are `p`-integral and nonsingular, `W := latticeInterBasis p A B N` is
`p`-integral, factors `p`-integrally through both `A` and `B` (`W · A⁻¹`, `W · B⁻¹` integral),
is nonsingular, and satisfies `v_p(det W) ≤ v_p(det A) + v_p(det B)`. -/
theorem latticeInter_integral_and_subadd (p A B N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAInt : Γ ⊢[PRAAx] integralRect p A N N)
    (hBInt : Γ ⊢[PRAAx] integralRect p B N N)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A N))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B N)) :
    let W := latticeInterBasis p A B N
    Γ ⊢[PRAAx] integralRect p W N N ⋏
      integralRect p (matMul W (ratSmithInv p A N) N N N) N N ⋏
      integralRect p (matMul W (ratSmithInv p B N) N N N) N N ⋏
      nonzero (determinant W N) ⋏
      zle (value p (determinant W N)) (value p (determinant A N) + value p (determinant B N)) := by
  intro W
  let S := vcatMat A B N N N
  let L := ratSmithL p S (N + N) N
  let U1 := subMat L N zero N N
  let U2neg := matNeg (subMat L N N N N) N N
  have hRel := latticeInter_blocks_rel p A B N hp
  have hLInt := (rat_local_smith_unimodular_left p S (N + N) N hp).andE₁
  have hU1Int : Γ ⊢[PRAAx] integralRect p U1 N N :=
    integralRect_subMat p L N zero N N (N + N) (N + N) (le_refl (N + N))
      (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (ipra_le_add_right N N)) hLInt
  have hU2Int : Γ ⊢[PRAAx] integralRect p (subMat L N N N N) N N :=
    integralRect_subMat p L N N N N (N + N) (N + N) (le_refl (N + N)) (le_refl (N + N)) hLInt
  have hU2negInt : Γ ⊢[PRAAx] integralRect p U2neg N N := integralRect_matNeg p _ N N hp hU2Int
  have hWInt : Γ ⊢[PRAAx] integralRect p W N N := integralRect_matMul p U1 A N N N hp hU1Int hAInt
  have hWAinv_eq : Γ ⊢[PRAAx] matEq (matMul W (ratSmithInv p A N) N N N) U1 N N :=
    matEq_trans (matMul_assoc U1 A (ratSmithInv p A N) N N N N)
      (matEq_trans (matMul_congr_right U1 N N N (ratSmithInv_mul_right p A N hp hA)) (matMul_id_right U1 N N))
  have hWAinvInt : Γ ⊢[PRAAx] integralRect p (matMul W (ratSmithInv p A N) N N N) N N :=
    integralRect_congr_matEq p _ U1 N N hp (wellFormedRect_matMul W (ratSmithInv p A N) N N N) hWAinv_eq hU1Int
  have hWBinv_eq : Γ ⊢[PRAAx] matEq (matMul W (ratSmithInv p B N) N N N) U2neg N N := by
    have s1 := matMul_congr_left (ratSmithInv p B N) N N N hRel.andE₂.andE₂.andE₂
    have s2 := matMul_assoc (Γ := Γ) U2neg B (ratSmithInv p B N) N N N N
    have s3 := matMul_congr_right U2neg N N N (ratSmithInv_mul_right p B N hp hB)
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matMul_id_right U2neg N N)))
  have hWBinvInt : Γ ⊢[PRAAx] integralRect p (matMul W (ratSmithInv p B N) N N N) N N :=
    integralRect_congr_matEq p _ U2neg N N hp (wellFormedRect_matMul W (ratSmithInv p B N) N N N)
      hWBinv_eq hU2negInt
  have hNoether := latticeInter_val_add_sum_eq p A B N hp hA hB
  have hSInt : Γ ⊢[PRAAx] integralRect p S (N + N) N := integralRect_vcatMat p A B N N N hAInt hBInt
  have hSBasisInt : Γ ⊢[PRAAx] integralRect p (rowBasis p S (N + N) N) N N :=
    integralRect_matMul p (rowBasisCoord p S (N + N) N) S N (N + N) N hp
      (rowBasisCoord_integral p S (N + N) N hp (ipra_le_add_right N N)) hSInt
  have hSumDet := rowBasis_det_val p S (N + N) N hp (ipra_le_add_right N N) hNoether.andE₂.andE₁
  have hSumNN0 := integral_nonnegative p (rowBasis p S (N + N) N) N hp (integralMatrix_of_integralRect hSBasisInt)
  have hSumNN : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (rowLatticeVal p S (N + N) N) :=
    zle_congr (zt_eq_refl _) hSumDet.andE₂ hSumNN0
  have hSub := zle_add (zle_refl (value p (determinant W N))) hSumNN
  have hL : Γ ⊢[PRAAx] ZT.eq (value p (determinant W N) + ZT.ofNat zero) (value p (determinant W N)) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat]
    simp only [Q.mk_zero, map_zero]
    ring
  exact .andI hWInt (.andI hWAinvInt (.andI hWBinvInt
    (.andI hNoether.andE₁ (zle_congr hL hNoether.andE₂.andE₂ hSub))))

private def interBase : PTm 1 := identityMat (sndT (sndT (var 0)))
private def interStep : PTm 3 :=
  latticeInterBasis (fstT (var 2)) (var 1) (entry (fstT (sndT (var 2))) (var 0)) (sndT (sndT (var 2)))
private def interF : PR 2 := rec2 interBase interStep

/-- Bounded `k`-fold lattice intersection of the sequence `entry seqMat j` (`j < k`) of
`N × N` matrices. -/
def latticeInterSeq (p seqMat k N : PTm n) : PTm n :=
  ap2 interF k (pairT p (pairT seqMat N))

ipra_subst latticeInterSeq [subst_ap2, subst_pairT]

/-- `PTm 2` sum integrand `(j, (p, (seqMat, N))) ↦ natVal p (det (entry seqMat j) N)` for
the subadditivity bound of `latticeInterSeq`. -/
def natDetValBody : PTm 2 :=
  natVal (fstT (var 1)) (determinant (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1))))

private theorem latticeInterSeq_zero (p seqMat N : PTm n) :
    Γ ⊢[PRAAx] latticeInterSeq p seqMat zero N ≐ identityMat N := by
  have e := rec2_zero (Γ := Γ) interBase interStep (pairT p (pairT seqMat N))
  simp only [interBase, subst_identityMat, subst_sndT, Syn.subst_var] at e
  have hN : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT seqMat N))) ≐ N :=
    (congrSnd (snd_pair p (pairT seqMat N))).eqTrans (snd_pair seqMat N)
  exact e.eqTrans (by ipra_congr (identityMat (var 0) : PTm 1) with [hN] using [subst_identityMat])

private theorem latticeInterSeq_succ (p seqMat j N : PTm n) :
    Γ ⊢[PRAAx] latticeInterSeq p seqMat (succ j) N ≐
      latticeInterBasis p (latticeInterSeq p seqMat j N) (entry seqMat j) N := by
  have e := rec2_succ (Γ := Γ) interBase interStep j (pairT p (pairT seqMat N))
  simp only [interStep, subst_latticeInterBasis, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e
  change Γ ⊢[PRAAx] latticeInterSeq p seqMat (succ j) N ≐
      latticeInterBasis (fstT (pairT p (pairT seqMat N))) (latticeInterSeq p seqMat j N)
        (entry (fstT (sndT (pairT p (pairT seqMat N)))) j)
        (sndT (sndT (pairT p (pairT seqMat N)))) at e
  have hp : Γ ⊢[PRAAx] fstT (pairT p (pairT seqMat N)) ≐ p := fst_pair _ _
  have hS : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT seqMat N))) ≐ seqMat :=
    (congrFst (snd_pair p (pairT seqMat N))).eqTrans (fst_pair seqMat N)
  have hN : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT seqMat N))) ≐ N :=
    (congrSnd (snd_pair p (pairT seqMat N))).eqTrans (snd_pair seqMat N)
  have hs : Γ ⊢[PRAAx] entry (fstT (sndT (pairT p (pairT seqMat N)))) j ≐ entry seqMat j :=
    by ipra_congr (entry (var 0) (var 1) : PTm 2) with [hS, .eqRefl j] using [subst_entry]
  exact e.eqTrans (by
    ipra_congr (latticeInterBasis (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [hp, .eqRefl (latticeInterSeq p seqMat j N), hs, hN] using [subst_latticeInterBasis])

private theorem natDetValBody_at (p seqMat i N : PTm n) :
    Γ ⊢[PRAAx] inst2 natDetValBody i (pairT p (pairT seqMat N)) ≐
      natVal p (determinant (entry seqMat i) N) := by
  have hsub : inst2 natDetValBody i (pairT p (pairT seqMat N)) =
      natVal (fstT (pairT p (pairT seqMat N)))
        (determinant (entry (fstT (sndT (pairT p (pairT seqMat N)))) i)
          (sndT (sndT (pairT p (pairT seqMat N))))) := by
    simp only [natDetValBody, inst2, subst_natVal, subst_determinant, subst_entry,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  have hp : Γ ⊢[PRAAx] fstT (pairT p (pairT seqMat N)) ≐ p := fst_pair _ _
  have hS : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT seqMat N))) ≐ seqMat :=
    (congrFst (snd_pair p (pairT seqMat N))).eqTrans (fst_pair seqMat N)
  have hN : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT seqMat N))) ≐ N :=
    (congrSnd (snd_pair p (pairT seqMat N))).eqTrans (snd_pair seqMat N)
  ipra_congr (natVal (var 0) (determinant (entry (var 1) (var 2)) (var 3)) : PTm 4)
    with [hp, hS, .eqRefl i, hN] using [subst_natVal, subst_determinant, subst_entry]

private theorem latticeInterSeq_basic (p seqMat k t N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (htk : Γ ⊢[PRAAx] le t k)
    (hAllInt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      integralRect (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift N) (Syn.shift N)))
    (hAllNz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      nonzero (determinant (entry (Syn.shift seqMat) (var 0)) (Syn.shift N)))) :
    let W := latticeInterSeq p seqMat t N
    Γ ⊢[PRAAx] integralRect p W N N ⋏
      nonzero (determinant W N) ⋏
      le (natVal p (determinant W N)) (ap2 (sumF natDetValBody) t (pairT p (pairT seqMat N))) := by
  let p₁ := Syn.shift p
  let S₁ := Syn.shift seqMat
  let k₁ := Syn.shift k
  let N₁ := Syn.shift N
  let stepInvB : BFm (n + 1) :=
    .imp (BFm.le (var 0) k₁)
      (.and (integralRectB p₁ (latticeInterSeq p₁ S₁ (var 0) N₁) N₁ N₁)
        (.and (nonzeroB (determinant (latticeInterSeq p₁ S₁ (var 0) N₁) N₁))
          (BFm.le (natVal p₁ (determinant (latticeInterSeq p₁ S₁ (var 0) N₁) N₁))
            (ap2 (sumF natDetValBody) (var 0) (pairT p₁ (pairT S₁ N₁))))))
  let stepInvFm : Fm PTm (n + 1) :=
    le (var 0) k₁ ⟶
      integralRect p₁ (latticeInterSeq p₁ S₁ (var 0) N₁) N₁ N₁ ⋏
      nonzero (determinant (latticeInterSeq p₁ S₁ (var 0) N₁) N₁) ⋏
      le (natVal p₁ (determinant (latticeInterSeq p₁ S₁ (var 0) N₁) N₁))
        (ap2 (sumF natDetValBody) (var 0) (pairT p₁ (pairT S₁ N₁)))
  have hMainAll : Γ ⊢[PRAAx] .all stepInvFm := by
    refine induction_of_formula (P := stepInvFm) stepInvB rfl ?_ ?_
    · refine .impI ?_
      have hp0 : (le zero k :: Γ) ⊢[PRAAx] prime p := hp.wk
      have h0eq := latticeInterSeq_zero (Γ := le zero k :: Γ) p seqMat N
      have hIdInt := integralRect_identityMat p N hp0
      have hIdUni := RationalMatrixAlgebra.unimodular_identity p N hp0
      have hIdDet := unimodular_det_unit p (identityMat N) (identityMat N) N hp0 hIdUni
      have hWInt : (le zero k :: Γ) ⊢[PRAAx] integralRect p (latticeInterSeq p seqMat zero N) N N := by
        ipra_eqSubsts (integralRect (var 0) (var 1) (var 2) (var 2) : Fm PTm 3)
          with [.eqRefl p, h0eq.eqSymm, .eqRefl N] from hIdInt using [subst_integralRect]
      have hWdet : (le zero k :: Γ) ⊢[PRAAx] nonzero (determinant (latticeInterSeq p seqMat zero N) N) := by
        ipra_eqSubsts (nonzero (determinant (var 0) (var 1)) : Fm PTm 2)
          with [h0eq.eqSymm, .eqRefl N] from hIdDet.andE₁ using [subst_nonzero, subst_determinant]
      have hWnat : (le zero k :: Γ) ⊢[PRAAx] natVal p (determinant (latticeInterSeq p seqMat zero N) N) ≐ zero := by
        have hv : (le zero k :: Γ) ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p (determinant (latticeInterSeq p seqMat zero N) N)))
            (ZT.ofNat zero) := by
          have h1 := local_natVal_eq_value hp0 (determinant_integral p _ N hp0 (integralMatrix_of_integralRect hWInt))
          have h2 : (le zero k :: Γ) ⊢[PRAAx] ZT.eq (value p (determinant (latticeInterSeq p seqMat zero N) N))
              (ZT.ofNat zero) := by
            have hc := congr_value p (determinant (latticeInterSeq p seqMat zero N) N)
              (determinant (identityMat N) N) hp0 hIdDet.andE₁
              (rationalEq_of_eq (by ipra_congr (determinant (var 0) (var 1) : PTm 2) with [h0eq, .eqRefl N] using [subst_determinant]))
            exact zt_eq_trans hc.andE₂ hIdDet.andE₂
          exact zt_eq_trans h1 h2
        exact le_antisymm (le_of_zle_ofNat (zle_congr (zt_eq_symm hv) (zt_eq_refl _) (zle_refl (ZT.ofNat zero)))) (zero_le _)
      have hSum0 := sum_zero (Γ := le zero k :: Γ) natDetValBody (pairT p (pairT seqMat N))
      have hLe := le_congr hWnat.eqSymm hSum0.eqSymm (le_refl zero)
      simpa only [stepInvFm, p₁, S₁, k₁, N₁, Fm.subst_imp, Fm.subst_and, subst_le,
        subst_integralRect, subst_nonzero, subst_determinant, subst_latticeInterSeq,
        subst_natVal, subst_ap2, subst_pairT, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using Prf.andI hWInt (.andI hWdet hLe)
    · refine .impI ?_
      let Δ := le (succ (var 0)) k₁ :: stepInvFm :: Γ.map Fm.shift
      have hltk : Δ ⊢[PRAAx] lt (var 0) k₁ := Prf.hyp0
      have hih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hltk)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hAllInt₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₁) ⟶
          integralRect (Syn.shift p₁) (entry (Syn.shift S₁) (var 0)) (Syn.shift N₁) (Syn.shift N₁)) := by
        simpa only [Δ, p₁, S₁, k₁, N₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_integralRect, subst_entry,
          Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAllInt.shift.wk.wk
      have hAllNz₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₁) ⟶
          nonzero (determinant (entry (Syn.shift S₁) (var 0)) (Syn.shift N₁))) := by
        simpa only [Δ, S₁, k₁, N₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant, subst_entry,
          Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAllNz.shift.wk.wk
      have hAiInt : Δ ⊢[PRAAx] integralRect p₁ (entry S₁ (var 0)) N₁ N₁ := by
        have e : Δ ⊢[PRAAx] lt (var 0) k₁ ⟶ integralRect p₁ (entry S₁ (var 0)) N₁ N₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_integralRect, subst_entry,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAllInt₁.allE (var 0)
        exact Prf.impE e hltk
      have hAiNz : Δ ⊢[PRAAx] nonzero (determinant (entry S₁ (var 0)) N₁) := by
        have e : Δ ⊢[PRAAx] lt (var 0) k₁ ⟶ nonzero (determinant (entry S₁ (var 0)) N₁) := by
          simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant, subst_entry,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAllNz₁.allE (var 0)
        exact Prf.impE e hltk
      have hSub := latticeInter_integral_and_subadd p₁ (latticeInterSeq p₁ S₁ (var 0) N₁)
        (entry S₁ (var 0)) N₁ hp₁ hih.andE₁ hAiInt hih.andE₂.andE₁ hAiNz
      have hSucc := latticeInterSeq_succ (Γ := Δ) p₁ S₁ (var 0) N₁
      have hW'Int : Δ ⊢[PRAAx] integralRect p₁ (latticeInterSeq p₁ S₁ (succ (var 0)) N₁) N₁ N₁ := by
        ipra_eqSubsts (integralRect (var 0) (var 1) (var 2) (var 2) : Fm PTm 3)
          with [.eqRefl p₁, hSucc.eqSymm, .eqRefl N₁] from hSub.andE₁ using [subst_integralRect]
      have hW'Nz : Δ ⊢[PRAAx] nonzero (determinant (latticeInterSeq p₁ S₁ (succ (var 0)) N₁) N₁) := by
        ipra_eqSubsts (nonzero (determinant (var 0) (var 1)) : Fm PTm 2)
          with [hSucc.eqSymm, .eqRefl N₁] from hSub.andE₂.andE₂.andE₂.andE₁
          using [subst_nonzero, subst_determinant]
      have hW'Eq : Δ ⊢[PRAAx] ZT.eq
          (value p₁ (determinant (latticeInterSeq p₁ S₁ (succ (var 0)) N₁) N₁))
          (value p₁ (determinant (latticeInterBasis p₁ (latticeInterSeq p₁ S₁ (var 0) N₁) (entry S₁ (var 0)) N₁) N₁)) :=
        (congr_value p₁ _ _ hp₁ hSub.andE₂.andE₂.andE₂.andE₁
          (rationalEq_of_eq (by ipra_congr (determinant (var 0) (var 1) : PTm 2) with [hSucc, .eqRefl N₁] using [subst_determinant]))).andE₂
      have hvL := local_natVal_eq_value hp₁ (determinant_integral p₁ _ N₁ hp₁ (integralMatrix_of_integralRect hW'Int))
      have hvP := local_natVal_eq_value hp₁ (determinant_integral p₁ _ N₁ hp₁ (integralMatrix_of_integralRect hih.andE₁))
      have hvA := local_natVal_eq_value hp₁ (determinant_integral p₁ _ N₁ hp₁ (integralMatrix_of_integralRect hAiInt))
      have hZleSum : Δ ⊢[PRAAx] zle
          (ZT.ofNat (natVal p₁ (determinant (latticeInterSeq p₁ S₁ (succ (var 0)) N₁) N₁)))
          (ZT.ofNat (ap2 (sumF natDetValBody) (var 0) (pairT p₁ (pairT S₁ N₁)) +
            natVal p₁ (determinant (entry S₁ (var 0)) N₁))) := by
        have h1 := zle_congr (zt_eq_symm (zt_eq_trans hvL hW'Eq)) (zt_eq_refl _) hSub.andE₂.andE₂.andE₂.andE₂
        have h2 := zle_add (zle_ofNat_le hih.andE₂.andE₂) (zle_refl (ZT.ofNat (natVal p₁ (determinant (entry S₁ (var 0)) N₁))))
        have h2' : Δ ⊢[PRAAx] zle
            (value p₁ (determinant (latticeInterSeq p₁ S₁ (var 0) N₁) N₁) +
              value p₁ (determinant (entry S₁ (var 0)) N₁))
            (ZT.ofNat (ap2 (sumF natDetValBody) (var 0) (pairT p₁ (pairT S₁ N₁)) +
              natVal p₁ (determinant (entry S₁ (var 0)) N₁))) := by
          refine zle_congr ?_ ?_ h2
          · refine ZT.derive ?_
            rw [ZT.toZ_add, ZT.toZ_eq hvP, ZT.toZ_eq hvA, ZT.toZ_add]
          · refine ZT.derive ?_
            simp only [ZT.toZ_ofNat, ZT.toZ_add, Q.mk_add, map_add]
        exact zle_trans h1 h2'
      have hSumStep : Δ ⊢[PRAAx]
          ap2 (sumF natDetValBody) (var 0) (pairT p₁ (pairT S₁ N₁)) +
            natVal p₁ (determinant (entry S₁ (var 0)) N₁) ≐
          ap2 (sumF natDetValBody) (succ (var 0)) (pairT p₁ (pairT S₁ N₁)) :=
        (congrAdd (.eqRefl _) (natDetValBody_at p₁ S₁ (var 0) N₁).eqSymm).eqTrans
          (sum_succ' natDetValBody (var 0) (pairT p₁ (pairT S₁ N₁))).eqSymm
      have hW'Le := le_congr (.eqRefl _) hSumStep (le_of_zle_ofNat hZleSum)
      simpa only [stepInvFm, p₁, S₁, k₁, N₁, Fm.subst_imp, Fm.subst_and, subst_le,
        subst_integralRect, subst_nonzero, subst_determinant, subst_latticeInterSeq,
        subst_natVal, subst_ap2, subst_pairT, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, PTm.subst_succ] using Prf.andI hW'Int (.andI hW'Nz hW'Le)
  have hi : Γ ⊢[PRAAx] le t k ⟶
      integralRect p (latticeInterSeq p seqMat t N) N N ⋏
      nonzero (determinant (latticeInterSeq p seqMat t N) N) ⋏
      le (natVal p (determinant (latticeInterSeq p seqMat t N) N))
        (ap2 (sumF natDetValBody) t (pairT p (pairT seqMat N))) := by
    simpa only [stepInvFm, p₁, S₁, k₁, N₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_integralRect,
      subst_nonzero, subst_determinant, subst_latticeInterSeq, subst_natVal, subst_ap2, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hMainAll.allE t
  exact Prf.impE hi htk

/-- Properties of the bounded `k`-fold intersection `W := latticeInterSeq p seqMat k N`:
when each `entry seqMat j` (`j < k`) is `p`-integral and nonsingular, `W` is `p`-integral,
nonsingular, satisfies `natVal p (det W) ≤ ∑_{j < k} natVal p (det (entry seqMat j))` (and hence
`value p (det W) ≤ ∑ v_p(det A_j)`), and for every `i < k`, `W · A_i⁻¹` is `p`-integral and
witnesses `W ~ (W · A_i⁻¹) · A_i`. -/
theorem latticeInterSeq_props (p seqMat k N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAllInt : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      integralRect (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift N) (Syn.shift N)))
    (hAllNz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      nonzero (determinant (entry (Syn.shift seqMat) (var 0)) (Syn.shift N)))) :
    let W := latticeInterSeq p seqMat k N
    Γ ⊢[PRAAx] integralRect p W N N ⋏
      nonzero (determinant W N) ⋏
      le (natVal p (determinant W N)) (ap2 (sumF natDetValBody) k (pairT p (pairT seqMat N))) ⋏
      zle (value p (determinant W N)) (ZT.ofNat (ap2 (sumF natDetValBody) k (pairT p (pairT seqMat N)))) ⋏
      .all (lt (var 0) (Syn.shift k) ⟶
        integralRect (Syn.shift p)
          (matMul (latticeInterSeq (Syn.shift p) (Syn.shift seqMat) (Syn.shift k) (Syn.shift N))
            (ratSmithInv (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift N))
            (Syn.shift N) (Syn.shift N) (Syn.shift N)) (Syn.shift N) (Syn.shift N) ⋏
        matEq (latticeInterSeq (Syn.shift p) (Syn.shift seqMat) (Syn.shift k) (Syn.shift N))
          (matMul (matMul (latticeInterSeq (Syn.shift p) (Syn.shift seqMat) (Syn.shift k) (Syn.shift N))
              (ratSmithInv (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift N))
              (Syn.shift N) (Syn.shift N) (Syn.shift N))
            (entry (Syn.shift seqMat) (var 0)) (Syn.shift N) (Syn.shift N) (Syn.shift N))
          (Syn.shift N) (Syn.shift N)) := by
  intro W
  have hMainAt := latticeInterSeq_basic p seqMat k k N hp (le_refl k) hAllInt hAllNz
  have hvW := local_natVal_eq_value hp (determinant_integral p W N hp (integralMatrix_of_integralRect hMainAt.andE₁))
  have hZleBound : Γ ⊢[PRAAx] zle (value p (determinant W N))
      (ZT.ofNat (ap2 (sumF natDetValBody) k (pairT p (pairT seqMat N)))) :=
    zle_congr hvW (zt_eq_refl _) (zle_ofNat_le hMainAt.andE₂.andE₂)
  let p₁ := Syn.shift p; let S₁ := Syn.shift seqMat; let k₁ := Syn.shift k; let N₁ := Syn.shift N
  have hAllCov : Γ ⊢[PRAAx] .all (lt (var 0) k₁ ⟶
      integralRect p₁
        (matMul (latticeInterSeq p₁ S₁ k₁ N₁) (ratSmithInv p₁ (entry S₁ (var 0)) N₁) N₁ N₁ N₁) N₁ N₁ ⋏
      matEq (latticeInterSeq p₁ S₁ k₁ N₁)
        (matMul (matMul (latticeInterSeq p₁ S₁ k₁ N₁) (ratSmithInv p₁ (entry S₁ (var 0)) N₁) N₁ N₁ N₁)
          (entry S₁ (var 0)) N₁ N₁ N₁) N₁ N₁) := by
    refine .allI (.impI ?_)
    let Δi := lt (var 0) k₁ :: Γ.map Fm.shift
    let i₀ : PTm (n + 1) := var 0
    let Aᵢ := entry S₁ i₀
    let p₂ := Syn.shift p₁; let S₂ := Syn.shift S₁; let k₂ := Syn.shift k₁
    let N₂ := Syn.shift N₁; let i₂ := Syn.shift i₀
    let covB : BFm (n + 2) :=
      .imp (BFm.le (succ i₂) (var 0)) (.imp (BFm.le (var 0) k₂)
        (integralRectB p₂ (matMul (latticeInterSeq p₂ S₂ (var 0) N₂) (ratSmithInv p₂ (entry S₂ i₂) N₂) N₂ N₂ N₂) N₂ N₂))
    let covFm : Fm PTm (n + 2) :=
      le (succ i₂) (var 0) ⟶ le (var 0) k₂ ⟶
        integralRect p₂ (matMul (latticeInterSeq p₂ S₂ (var 0) N₂) (ratSmithInv p₂ (entry S₂ i₂) N₂) N₂ N₂ N₂) N₂ N₂
    have hp₁ : Δi ⊢[PRAAx] prime p₁ := by
      simpa only [Δi, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hAllInt₁ : Δi ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₁) ⟶
        integralRect (Syn.shift p₁) (entry (Syn.shift S₁) (var 0)) (Syn.shift N₁) (Syn.shift N₁)) := by
      simpa only [Δi, p₁, S₁, k₁, N₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_integralRect, subst_entry, Syn.subst_var, Syn.up_zero, subst_up_shift,
        subst_succ_eq_shift] using hAllInt.shift.wk
    have hAllNz₁ : Δi ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₁) ⟶
        nonzero (determinant (entry (Syn.shift S₁) (var 0)) (Syn.shift N₁))) := by
      simpa only [Δi, S₁, k₁, N₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_nonzero, subst_determinant, subst_entry, Syn.subst_var, Syn.up_zero, subst_up_shift,
        subst_succ_eq_shift] using hAllNz.shift.wk
    have hAiInt₁ : Δi ⊢[PRAAx] integralRect p₁ Aᵢ N₁ N₁ := by
      have e : Δi ⊢[PRAAx] lt i₀ k₁ ⟶ integralRect p₁ Aᵢ N₁ N₁ := by
        simpa only [Fm.subst_imp, subst_lt, subst_integralRect, subst_entry,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAllInt₁.allE i₀
      exact Prf.impE e Prf.hyp0
    have hAiNz₁ : Δi ⊢[PRAAx] nonzero (determinant Aᵢ N₁) := by
      have e : Δi ⊢[PRAAx] lt i₀ k₁ ⟶ nonzero (determinant Aᵢ N₁) := by
        simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant, subst_entry,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAllNz₁.allE i₀
      exact Prf.impE e Prf.hyp0
    have hCovAll : Δi ⊢[PRAAx] .all covFm := by
      refine induction_of_formula (P := covFm) covB rfl ?_ ?_
      · refine .impI (.impI ?_)
        have hBot : (le zero k₁ :: le (succ i₀) zero :: Δi) ⊢[PRAAx]
            integralRect p₁ (matMul (latticeInterSeq p₁ S₁ zero N₁) (ratSmithInv p₁ Aᵢ N₁) N₁ N₁ N₁) N₁ N₁ :=
          lt_zero_absurd _ Prf.hyp0.wk
        simpa only [covFm, p₂, S₂, k₂, N₂, i₂, Aᵢ, i₀, Fm.subst_imp, subst_le, subst_integralRect,
          subst_matMul, subst_latticeInterSeq, subst_ratSmithInv, subst_entry, PTm.subst_succ,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hBot
      · refine .impI (.impI ?_)
        let Δt := le (succ (var 0)) k₂ :: le (succ i₂) (succ (var 0)) :: covFm :: Δi.map Fm.shift
        have htk : Δt ⊢[PRAAx] lt (var 0) k₂ := Prf.hyp0
        have hisucc : Δt ⊢[PRAAx] lt i₂ (succ (var 0)) := Prf.hyp1
        have hih : Δt ⊢[PRAAx] le (succ i₂) (var 0) ⟶ le (var 0) k₂ ⟶
            integralRect p₂ (matMul (latticeInterSeq p₂ S₂ (var 0) N₂) (ratSmithInv p₂ (entry S₂ i₂) N₂) N₂ N₂ N₂) N₂ N₂ :=
          Prf.hyp1.wk
        have hp₂ : Δt ⊢[PRAAx] prime p₂ := by
          simpa only [Δt, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
            hp₁.shift.wk.wk.wk
        have hAllInt₂ : Δt ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₂) ⟶
            integralRect (Syn.shift p₂) (entry (Syn.shift S₂) (var 0)) (Syn.shift N₂) (Syn.shift N₂)) := by
          simpa only [Δt, p₂, S₂, k₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
            Fm.subst_all, Fm.subst_imp, subst_lt, subst_integralRect, subst_entry,
            Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAllInt₁.shift.wk.wk.wk
        have hAllNz₂ : Δt ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₂) ⟶
            nonzero (determinant (entry (Syn.shift S₂) (var 0)) (Syn.shift N₂))) := by
          simpa only [Δt, S₂, k₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
            Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant, subst_entry,
            Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAllNz₁.shift.wk.wk.wk
        have hMain₂ := latticeInterSeq_basic p₂ S₂ k₂ (var 0) N₂ hp₂ (le_of_lt htk) hAllInt₂ hAllNz₂
        have hAtInt : Δt ⊢[PRAAx] integralRect p₂ (entry S₂ (var 0)) N₂ N₂ := by
          have e : Δt ⊢[PRAAx] lt (var 0) k₂ ⟶ integralRect p₂ (entry S₂ (var 0)) N₂ N₂ := by
            simpa only [Fm.subst_imp, subst_lt, subst_integralRect, subst_entry,
              Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAllInt₂.allE (var 0)
          exact Prf.impE e htk
        have hAtNz : Δt ⊢[PRAAx] nonzero (determinant (entry S₂ (var 0)) N₂) := by
          have e : Δt ⊢[PRAAx] lt (var 0) k₂ ⟶ nonzero (determinant (entry S₂ (var 0)) N₂) := by
            simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_determinant, subst_entry,
              Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAllNz₂.allE (var 0)
          exact Prf.impE e htk
        have hSub := latticeInter_integral_and_subadd p₂ (latticeInterSeq p₂ S₂ (var 0) N₂)
          (entry S₂ (var 0)) N₂ hp₂ hMain₂.andE₁ hAtInt hMain₂.andE₂.andE₁ hAtNz
        have hSucc := latticeInterSeq_succ (Γ := Δt) p₂ S₂ (var 0) N₂
        have hgoal : Δt ⊢[PRAAx] integralRect p₂
            (matMul (latticeInterSeq p₂ S₂ (succ (var 0)) N₂) (ratSmithInv p₂ (entry S₂ i₂) N₂) N₂ N₂ N₂) N₂ N₂ := by
          refine .orE (ipra_lt_succ_cases hisucc) ?_ ?_
          · -- `i₂ < var 0`, so `L_{t} · A_i⁻¹` is integral by IH and `L_{t+1} = U1 · L_t`
            have hIH : (lt i₂ (var 0) :: Δt) ⊢[PRAAx] integralRect p₂
                (matMul (latticeInterSeq p₂ S₂ (var 0) N₂) (ratSmithInv p₂ (entry S₂ i₂) N₂) N₂ N₂ N₂) N₂ N₂ :=
              Prf.impE (Prf.impE hih.wk Prf.hyp0) (le_of_lt htk.wk)
            let Lt := latticeInterSeq p₂ S₂ (var 0) N₂
            let At := entry S₂ (var 0)
            let Inv := ratSmithInv p₂ (entry S₂ i₂) N₂
            have hU1Int : (lt i₂ (var 0) :: Δt) ⊢[PRAAx]
                integralRect p₂ (matMul (latticeInterBasis p₂ Lt At N₂) (ratSmithInv p₂ Lt N₂) N₂ N₂ N₂) N₂ N₂ :=
              hSub.andE₂.andE₁.wk
            have hEqM : (lt i₂ (var 0) :: Δt) ⊢[PRAAx]
                matEq (matMul (latticeInterSeq p₂ S₂ (succ (var 0)) N₂) Inv N₂ N₂ N₂)
                  (matMul (matMul (latticeInterBasis p₂ Lt At N₂) (ratSmithInv p₂ Lt N₂) N₂ N₂ N₂)
                    (matMul Lt Inv N₂ N₂ N₂) N₂ N₂ N₂) N₂ N₂ := by
              have m2 := matMul_congr_right (latticeInterBasis p₂ Lt At N₂) N₂ N₂ N₂
                (matEq_symm (matMul_id_left (Γ := lt i₂ (var 0) :: Δt) Inv N₂ N₂))
              have m3 := matMul_congr_right (Γ := lt i₂ (var 0) :: Δt) (latticeInterBasis p₂ Lt At N₂) N₂ N₂ N₂
                (matMul_congr_left Inv N₂ N₂ N₂ (matEq_symm (ratSmithInv_mul_left (Γ := lt i₂ (var 0) :: Δt) p₂ Lt N₂ hp₂.wk hMain₂.andE₂.andE₁.wk)))
              have m4 := matMul_congr_right (latticeInterBasis p₂ Lt At N₂) N₂ N₂ N₂
                (matMul_assoc (Γ := lt i₂ (var 0) :: Δt) (ratSmithInv p₂ Lt N₂) Lt Inv N₂ N₂ N₂ N₂)
              have m5 := matEq_symm (matMul_assoc (Γ := lt i₂ (var 0) :: Δt) (latticeInterBasis p₂ Lt At N₂) (ratSmithInv p₂ Lt N₂)
                (matMul Lt Inv N₂ N₂ N₂) N₂ N₂ N₂ N₂)
              have meq0 : (lt i₂ (var 0) :: Δt) ⊢[PRAAx]
                  matEq (matMul (latticeInterSeq p₂ S₂ (succ (var 0)) N₂) Inv N₂ N₂ N₂)
                    (matMul (latticeInterBasis p₂ Lt At N₂) Inv N₂ N₂ N₂) N₂ N₂ :=
                matEq_of_eq (by
                  ipra_congr (matMul (var 0) (var 1) (var 2) (var 2) (var 2) : PTm 3)
                    with [hSucc.wk, .eqRefl Inv, .eqRefl N₂] using [subst_matMul])
              exact matEq_trans meq0 (matEq_trans m2 (matEq_trans m3 (matEq_trans m4 m5)))
            exact integralRect_congr_matEq p₂ _ _ N₂ N₂ hp₂.wk
              (wellFormedRect_matMul _ _ N₂ N₂ N₂) hEqM (integralRect_matMul p₂ _ _ N₂ N₂ N₂ hp₂.wk hU1Int hIH)
          · -- `i₂ ≐ var 0`, so `entry S₂ i₂ = entry S₂ (var 0)`
            have hAi : ((i₂ ≐ var 0) :: Δt) ⊢[PRAAx] entry S₂ i₂ ≐ entry S₂ (var 0) := by
              ipra_congr (entry (var 0) (var 1) : PTm 2) with [.eqRefl S₂, Prf.hyp0] using [subst_entry]
            have hEqM : ((i₂ ≐ var 0) :: Δt) ⊢[PRAAx]
                matMul (latticeInterSeq p₂ S₂ (succ (var 0)) N₂) (ratSmithInv p₂ (entry S₂ i₂) N₂) N₂ N₂ N₂ ≐
                matMul (latticeInterBasis p₂ (latticeInterSeq p₂ S₂ (var 0) N₂) (entry S₂ (var 0)) N₂)
                  (ratSmithInv p₂ (entry S₂ (var 0)) N₂) N₂ N₂ N₂ := by
              ipra_congr (matMul (var 0) (ratSmithInv (var 1) (var 2) (var 3)) (var 3) (var 3) (var 3) : PTm 4)
                with [hSucc.wk, .eqRefl p₂, hAi, .eqRefl N₂] using [subst_matMul, subst_ratSmithInv]
            have hIntRight : ((i₂ ≐ var 0) :: Δt) ⊢[PRAAx] _ := hSub.andE₂.andE₂.andE₁.wk
            ipra_eqSubsts (integralRect (var 0) (var 1) (var 2) (var 2) : Fm PTm 3)
              with [.eqRefl p₂, hEqM.eqSymm, .eqRefl N₂] from hIntRight using [subst_integralRect]
        simpa only [covFm, p₂, S₂, k₂, N₂, i₂, Fm.subst_imp, subst_le, subst_integralRect,
          subst_matMul, subst_latticeInterSeq, subst_ratSmithInv, subst_entry, PTm.subst_succ,
          Syn.subst_var, Syn.repl_zero, subst_repl_shift] using hgoal
    have hCovK : Δi ⊢[PRAAx] le (succ i₀) k₁ ⟶ le k₁ k₁ ⟶
        integralRect p₁ (matMul (latticeInterSeq p₁ S₁ k₁ N₁) (ratSmithInv p₁ Aᵢ N₁) N₁ N₁ N₁) N₁ N₁ := by
      simpa only [covFm, p₂, S₂, k₂, N₂, i₂, Aᵢ, i₀, Fm.subst_imp, subst_le, subst_integralRect,
        subst_matMul, subst_latticeInterSeq, subst_ratSmithInv, subst_entry, PTm.subst_succ,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hCovAll.allE k₁
    have hCovInt := Prf.impE (Prf.impE hCovK Prf.hyp0) (le_refl k₁)
    have hEqAi : Δi ⊢[PRAAx] matEq (latticeInterSeq p₁ S₁ k₁ N₁)
        (matMul (matMul (latticeInterSeq p₁ S₁ k₁ N₁) (ratSmithInv p₁ Aᵢ N₁) N₁ N₁ N₁) Aᵢ N₁ N₁ N₁) N₁ N₁ :=
      matEq_trans (matEq_symm (matMul_id_right _ N₁ N₁))
        (matEq_trans (matMul_congr_right _ N₁ N₁ N₁ (matEq_symm (ratSmithInv_mul_left p₁ Aᵢ N₁ hp₁ hAiNz₁)))
          (matEq_symm (matMul_assoc _ (ratSmithInv p₁ Aᵢ N₁) Aᵢ N₁ N₁ N₁ N₁)))
    exact .andI hCovInt hEqAi
  exact .andI hMainAt.andE₁ (.andI hMainAt.andE₂.andE₁ (.andI hMainAt.andE₂.andE₂ (.andI hZleBound hAllCov)))

/-! ## Section 3: Multilevel Layer-Spanning Colength Drop -/

private theorem smithS_topLeft_diag_val (p T M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hTInt : Γ ⊢[PRAAx] integralRect p T M (u + c))
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c)) :
    let S := smithS p T M (u + c)
    Γ ⊢[PRAAx] nonzero (determinant (subMat S zero zero u u) u) ⋏
      ZT.eq (value p (determinant (subMat S zero zero u u) u)) (diagValSum p S u) := by
  intro S
  have hSmith := rowLatticeVal_eq_diagValSum_smithS p T M (u + c) hp hNM hTInt hrankT
  have hSdiagU : Γ ⊢[PRAAx] RationalLocalSmith.isDiagMat (subMat S zero zero u u) u := by
    refine RationalLocalSmith.isDiagMat_intro _ u ?_
    let p₂ := Syn.shift (Syn.shift p); let T₂ := Syn.shift (Syn.shift T)
    let M₂ := Syn.shift (Syn.shift M); let u₂ := Syn.shift (Syn.shift u)
    let c₂ := Syn.shift (Syn.shift c); let N₂ := u₂ + c₂
    let S₂ := smithS p₂ T₂ M₂ N₂
    let Δ := neg ((var 1 : PTm (n + 2)) ≐ var 0) :: lt (var 0) u₂ :: lt (var 1) u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk.wk
    have hNM₂ : Δ ⊢[PRAAx] le N₂ M₂ := by
      simpa only [Δ, M₂, u₂, c₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
        PTm.subst_add, Syn.shift] using hNM.shift.shift.wk.wk.wk
    have hTInt₂ : Δ ⊢[PRAAx] integralRect p₂ T₂ M₂ N₂ := by
      simpa only [Δ, p₂, T₂, M₂, u₂, c₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, PTm.subst_add, Syn.shift] using hTInt.shift.shift.wk.wk.wk
    have hsub := subMat_zero_at S₂ u₂ u₂ (var 1) (var 0) (Prf.hyp1.wk : Δ ⊢[PRAAx] _) (Prf.hyp0.wk : Δ ⊢[PRAAx] _)
    have h0 := RationalLocalSmith.local_smith_off_diag_zero p₂ T₂ M₂ N₂ (var 1) (var 0) hp₂ hTInt₂
      (lt_of_lt_of_le Prf.hyp1.wk (le_trans (ipra_le_add_right u₂ c₂) hNM₂))
      (lt_of_lt_of_le Prf.hyp0.wk (ipra_le_add_right u₂ c₂)) Prf.hyp0
    simpa only [Δ, S₂, p₂, T₂, M₂, u₂, c₂, N₂, S, Syn.shift, subst_subMat, subst_smithS,
      ConciseIPRA.PTm.subst_zero, PTm.subst_add] using rationalEq_trans (rationalEq_of_eq hsub) h0
  have hSdiagNzU : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift u) ⟶
      nonzero (cell (Syn.shift (subMat S zero zero u u)) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift u) :: Γ.map Fm.shift
    have hSAll : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift (u + c))) ⟶
        nonzero (cell (Syn.shift (Syn.shift S)) (var 0) (var 0))) := by
      simpa only [Δ, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
        Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hSmith.andE₂.andE₂.shift.wk
    have hAt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (u + c)) ⟶ nonzero (cell (Syn.shift S) (var 0) (var 0)) := by
      simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using hSAll.allE (var 0)
    have hnz : Δ ⊢[PRAAx] nonzero (cell (Syn.shift S) (var 0) (var 0)) :=
      Prf.impE hAt (lt_of_lt_of_le Prf.hyp0 (by simpa only [PTm.subst_add, Syn.shift] using ipra_le_add_right (Syn.shift u) (Syn.shift c)))
    have hsub := subMat_zero_at (Syn.shift S) (Syn.shift u) (Syn.shift u) (var 0) (var 0)
      (Prf.hyp0 : Δ ⊢[PRAAx] _) (Prf.hyp0 : Δ ⊢[PRAAx] _)
    simpa only [Δ, Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using
      nonzero_of_rationalEq hnz (rationalEq_of_eq hsub)
  have hS_prod := RationalLocalSmith.determinant_diag_val p (subMat S zero zero u u) u hp hSdiagU hSdiagNzU
  have hS_diagEq : Γ ⊢[PRAAx] ZT.eq (diagValSum p (subMat S zero zero u u) u) (diagValSum p S u) := by
    let p₁ := Syn.shift p; let S₁ := Syn.shift S; let u₁ := Syn.shift u
    let eqB : BFm (n + 1) :=
      .imp (BFm.le (var 0) u₁) (ztEqB (diagValSum p₁ (subMat S₁ zero zero u₁ u₁) (var 0)) (diagValSum p₁ S₁ (var 0)))
    let eqFm : Fm PTm (n + 1) :=
      le (var 0) u₁ ⟶ ZT.eq (diagValSum p₁ (subMat S₁ zero zero u₁ u₁) (var 0)) (diagValSum p₁ S₁ (var 0))
    have hall : Γ ⊢[PRAAx] .all eqFm := by
      refine induction_of_formula (P := eqFm) eqB rfl ?_ ?_
      · refine .impI ?_
        have h0 : (le zero u :: Γ) ⊢[PRAAx] ZT.eq (diagValSum p (subMat S zero zero u u) zero) (diagValSum p S zero) := by
          refine ZT.derive ?_
          rw [toZ_diagValSum_zero, toZ_diagValSum_zero]
        simpa only [eqFm, p₁, S₁, u₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum, subst_subMat,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h0
      · refine .impI ?_
        let Δ := le (succ (var 0)) u₁ :: eqFm :: Γ.map Fm.shift
        have htu : Δ ⊢[PRAAx] lt (var 0) u₁ := Prf.hyp0
        have hih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt htu)
        have hcell := subMat_zero_at S₁ u₁ u₁ (var 0) (var 0) htu htu
        have hv := value_eq_congr (.eqRefl p₁) hcell
        have hs : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ (subMat S₁ zero zero u₁ u₁) (succ (var 0)))
            (diagValSum p₁ S₁ (succ (var 0))) := by
          refine ZT.derive ?_
          rw [toZ_diagValSum_succ, toZ_diagValSum_succ, ZT.toZ_eq hih, ZT.toZ_eq hv]
        simpa only [eqFm, p₁, S₁, u₁, Fm.subst_imp, subst_le, ZT.subst_eq, subst_diagValSum, subst_subMat,
          ConciseIPRA.PTm.subst_zero, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using hs
    have hi : Γ ⊢[PRAAx] le u u ⟶ ZT.eq (diagValSum p (subMat S zero zero u u) u) (diagValSum p S u) := by
      simpa only [eqFm, p₁, S₁, u₁, Fm.subst_imp, subst_le, ZT.subst_eq,
        subst_diagValSum, subst_subMat, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hall.allE u
    exact Prf.impE hi (le_refl u)
  exact .andI hS_prod.andE₁ (zt_eq_trans hS_prod.andE₂ hS_diagEq)

/-- **Multilevel colength drop from a tail block**: stacking `A` (`c × (u + c)`) below a
`p`-integral full-column-rank matrix `T` (`M × (u + c)`, `u + c ≤ M`), let `L, S, R` be the Smith
normal form of `T` and `A2 := subMat (A · R) zero u c c`. If `A2` is nonsingular, then `vcatMat T A`
has full column rank and `rowLatticeVal p (vcatMat T A) (M + c) (u + c) ≤ diagValSum p S u + v_p(det A2)`. -/
theorem rowLatticeVal_vcat_drop_of_tail_block (p T A M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hTInt : Γ ⊢[PRAAx] integralRect p T M (u + c))
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hA2nz : Γ ⊢[PRAAx] nonzero (determinant (subMat (matMul A (smithR p T M (u + c)) c (u + c) (u + c)) zero u c c) c)) :
    let N := u + c
    let S := smithS p T M N
    let R := smithR p T M N
    let A2 := subMat (matMul A R c N N) zero u c c
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat T A M c N) (M + c) N ⋏
      zle (rowLatticeVal p (vcatMat T A M c N) (M + c) N)
        (diagValSum p S u + value p (determinant A2 c)) := by
  intro N S R A2
  let L := smithL p T M N
  have hUL := local_smith_unimodular_left p T M N hp hTInt
  have hUR := local_smith_unimodular_right p T M N hp hTInt
  have hFac := local_smith_factorization p T M N hp hTInt
  have hLInt := hUL.andE₁
  have hRdet := unimodular_det_unit p R (RationalLocalSmith.smithRinv p T M N) N hp hUR
  let Ltop := subMat L zero zero u M
  let C := vcatMat (hcatMat Ltop (zeroMat u c) u M c) (hcatMat (zeroMat c M) (identityMat c) c M c) u c (M + c)
  have hLtopInt : Γ ⊢[PRAAx] integralRect p Ltop u M :=
    integralRect_subMat p L zero zero u M M M (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_trans (ipra_le_add_right u c) hNM))
      (le_congr (ipra_zero_add M).eqSymm (.eqRefl _) (le_refl M)) hLInt
  have hCInt : Γ ⊢[PRAAx] integralRect p C N (M + c) :=
    integralRect_vcatMat p _ _ u c (M + c)
      (integralRect_hcatMat p Ltop (zeroMat u c) u M c hLtopInt (integralRect_zeroMat p u c hp))
      (integralRect_hcatMat p (zeroMat c M) (identityMat c) c M c (integralRect_zeroMat p c M hp)
        (integralRect_identityMat p c hp))
  let W := vcatMat T A M c N
  let CR := matMul (matMul C W N (M + c) N) R N N N
  have hCW_vcat : Γ ⊢[PRAAx] matEq (matMul C W N (M + c) N) (vcatMat (matMul Ltop T u M N) A u c N) N N := by
    have m1 := matMul_vcat_left (Γ := Γ) (hcatMat Ltop (zeroMat u c) u M c) (hcatMat (zeroMat c M) (identityMat c) c M c) W u c (M + c) N
    have top1 := matMul_hcat_vcat (Γ := Γ) Ltop (zeroMat u c) T A u M c N
    have top2 : Γ ⊢[PRAAx] matEq (matAdd (matMul Ltop T u M N) (matMul (zeroMat u c) A u c N) u N) (matMul Ltop T u M N) u N :=
      matEq_trans (RationalBlockTriangular.matAdd_congr_matEq (matEq_refl _ u N) (matMul_zero_left u c N A))
        (RationalBlockTriangular.matAdd_zero_right _ u N)
    have bot1 := matMul_hcat_vcat (Γ := Γ) (zeroMat c M) (identityMat c) T A c M c N
    have bot2 : Γ ⊢[PRAAx] matEq (matAdd (matMul (zeroMat c M) T c M N) (matMul (identityMat c) A c c N) c N) A c N :=
      matEq_trans (RationalBlockTriangular.matAdd_congr_matEq (matMul_zero_left c M N T) (matMul_id_left A c N))
        (RationalBlockTriangular.matAdd_zero_left A c N)
    exact matEq_trans m1 (matEq_vcatMat (matEq_trans top1 top2) (matEq_trans bot1 bot2))
  have hCR_vcat : Γ ⊢[PRAAx] matEq CR (vcatMat (subMat S zero zero u N) (matMul A R c N N) u c N) N N := by
    have s1 := matMul_congr_left R N N N hCW_vcat
    have s2 := matMul_vcat_left (Γ := Γ) (matMul Ltop T u M N) A R u c N N
    have sTop : Γ ⊢[PRAAx] matEq (matMul (matMul Ltop T u M N) R u N N) (subMat S zero zero u N) u N := by
      have q1 := matMul_congr_left R u N N (matMul_subMat_rows (Γ := Γ) L T zero u M M N
        (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_trans (ipra_le_add_right u c) hNM)))
      have q2 := matMul_subMat_rows (Γ := Γ) (matMul L T M M N) R zero u M N N
        (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_trans (ipra_le_add_right u c) hNM))
      have q3 := matEq_subMat (le_congr (ipra_zero_add u).eqSymm (.eqRefl _) (le_trans (ipra_le_add_right u c) hNM))
        (le_congr (ipra_zero_add N).eqSymm (.eqRefl _) (le_refl N)) hFac
      exact matEq_trans q1 (matEq_trans q2 (matEq_symm q3))
    exact matEq_trans s1 (matEq_trans s2 (matEq_vcatMat sTop (matEq_refl _ c N)))
  have hCR_tri : Γ ⊢[PRAAx] matEq CR
      (blockLowerTri (subMat S zero zero u u) (subMat CR u zero c u) A2 u c) N N := by
    have hUR0 : Γ ⊢[PRAAx] matEq (subMat CR zero u u c) (zeroMat u c) u c := by
      refine matEq_intro (subMat CR zero u u c) (zeroMat u c) u c ?_
      let CR₂ := Syn.shift (Syn.shift CR)
      let A₂ := Syn.shift (Syn.shift A); let R₂ := Syn.shift (Syn.shift R)
      let T₂ := Syn.shift (Syn.shift T); let p₂ := Syn.shift (Syn.shift p)
      let M₂ := Syn.shift (Syn.shift M); let u₂ := Syn.shift (Syn.shift u)
      let c₂ := Syn.shift (Syn.shift c); let N₂ := u₂ + c₂
      let S₂ := smithS p₂ T₂ M₂ N₂
      let Δ := lt (var 0) c₂ :: lt (var 1) u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
        simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.shift.wk.wk
      have hNM₂ : Δ ⊢[PRAAx] le N₂ M₂ := by
        simpa only [Δ, M₂, u₂, c₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
          PTm.subst_add, Syn.shift] using hNM.shift.shift.wk.wk
      have hTInt₂ : Δ ⊢[PRAAx] integralRect p₂ T₂ M₂ N₂ := by
        simpa only [Δ, p₂, T₂, M₂, u₂, c₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
          subst_integralRect, PTm.subst_add, Syn.shift] using hTInt.shift.shift.wk.wk
      have hCR₂ : Δ ⊢[PRAAx] matEq CR₂ (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂) N₂ N₂ := by
        simpa only [Δ, CR₂, S₂, A₂, R₂, p₂, T₂, M₂, u₂, c₂, N₂, S, N, Fm.shift, List.map_map,
          Function.comp_apply, Syn.shift, subst_matEq, subst_matMul, subst_vcatMat, subst_subMat,
          subst_smithS, ConciseIPRA.PTm.subst_zero, PTm.subst_add] using hCR_vcat.shift.shift.wk.wk
      have a1 : Δ ⊢[PRAAx] cell (subMat CR₂ zero u₂ u₂ c₂) (var 1) (var 0) ≐
          cell CR₂ (zero + var 1) (u₂ + var 0) :=
        RationalBlockMatrices.subMat_at CR₂ zero u₂ u₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have a2 : Δ ⊢[PRAAx] rationalEq (cell CR₂ (zero + var 1) (u₂ + var 0))
          (cell (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂)
            (zero + var 1) (u₂ + var 0)) :=
        matEq_at hCR₂ (lt_congr (ipra_zero_add _).eqSymm (.eqRefl _) (lt_of_lt_of_le Prf.hyp1 (ipra_le_add_right u₂ c₂)))
          (ipra_add_lt_add_left Prf.hyp0)
      have a3 : Δ ⊢[PRAAx] cell (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂)
            (zero + var 1) (u₂ + var 0) ≐
          cell (subMat S₂ zero zero u₂ N₂) (zero + var 1) (u₂ + var 0) :=
        RationalBlockMatrices.vcatMat_top _ _ u₂ c₂ N₂ (zero + var 1) (u₂ + var 0)
          (lt_congr (ipra_zero_add _).eqSymm (.eqRefl _) Prf.hyp1) (ipra_add_lt_add_left Prf.hyp0)
      have a4 : Δ ⊢[PRAAx] cell (subMat S₂ zero zero u₂ N₂) (zero + var 1) (u₂ + var 0) ≐
          cell S₂ (zero + var 1) (u₂ + var 0) :=
        subMat_zero_at S₂ u₂ N₂ (zero + var 1) (u₂ + var 0)
          (lt_congr (ipra_zero_add _).eqSymm (.eqRefl _) Prf.hyp1) (ipra_add_lt_add_left Prf.hyp0)
      have hne : Δ ⊢[PRAAx] neg ((zero + var 1 : PTm (n + 2)) ≐ u₂ + var 0) := by
        have hlt : Δ ⊢[PRAAx] lt (zero + var 1) (u₂ + var 0) :=
          lt_of_lt_of_le (lt_congr (ipra_zero_add _).eqSymm (.eqRefl _) Prf.hyp1) (ipra_le_add_right u₂ (var 0))
        exact Common.ne_of_lt hlt
      have a5 : Δ ⊢[PRAAx] rationalEq (cell S₂ (zero + var 1) (u₂ + var 0)) scalarZero :=
        RationalLocalSmith.local_smith_off_diag_zero p₂ T₂ M₂ N₂ (zero + var 1) (u₂ + var 0) hp₂ hTInt₂
          (lt_of_lt_of_le (lt_congr (ipra_zero_add _).eqSymm (.eqRefl _) Prf.hyp1)
            (le_trans (ipra_le_add_right u₂ c₂) hNM₂))
          (ipra_add_lt_add_left Prf.hyp0) hne
      have a6 : Δ ⊢[PRAAx] cell (zeroMat u₂ c₂) (var 1) (var 0) ≐ scalarZero :=
        zeroMat_at u₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have req := rationalEq_trans (rationalEq_of_eq a1)
        (rationalEq_trans a2 (rationalEq_trans (rationalEq_of_eq (a3.eqTrans a4))
          (rationalEq_trans a5 (rationalEq_of_eq a6.eqSymm))))
      simpa only [Δ, CR₂, u₂, c₂, Syn.shift, subst_subMat, subst_zeroMat, ConciseIPRA.PTm.subst_zero] using req
    have hTL : Γ ⊢[PRAAx] matEq (subMat CR zero zero u u) (subMat S zero zero u u) u u := by
      refine matEq_intro _ _ u u ?_
      let CR₂ := Syn.shift (Syn.shift CR); let S₂ := Syn.shift (Syn.shift S)
      let A₂ := Syn.shift (Syn.shift A); let R₂ := Syn.shift (Syn.shift R)
      let u₂ := Syn.shift (Syn.shift u); let c₂ := Syn.shift (Syn.shift c); let N₂ := u₂ + c₂
      let Δ := lt (var 0) u₂ :: lt (var 1) u₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hCR₂ : Δ ⊢[PRAAx] matEq CR₂ (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂) N₂ N₂ := by
        simpa only [Δ, CR₂, S₂, A₂, R₂, u₂, c₂, N₂, N, Fm.shift, List.map_map, Function.comp_apply,
          Syn.shift, subst_matEq, subst_matMul, subst_vcatMat, subst_subMat,
          ConciseIPRA.PTm.subst_zero, PTm.subst_add] using hCR_vcat.shift.shift.wk.wk
      have a1 : Δ ⊢[PRAAx] cell (subMat CR₂ zero zero u₂ u₂) (var 1) (var 0) ≐ cell CR₂ (var 1) (var 0) :=
        subMat_zero_at CR₂ u₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have a2 : Δ ⊢[PRAAx] rationalEq (cell CR₂ (var 1) (var 0))
          (cell (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂) (var 1) (var 0)) :=
        matEq_at hCR₂ (lt_of_lt_of_le Prf.hyp1 (ipra_le_add_right u₂ c₂))
          (lt_of_lt_of_le Prf.hyp0 (ipra_le_add_right u₂ c₂))
      have a3 : Δ ⊢[PRAAx] cell (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂) (var 1) (var 0) ≐
          cell (subMat S₂ zero zero u₂ N₂) (var 1) (var 0) :=
        RationalBlockMatrices.vcatMat_top _ _ u₂ c₂ N₂ (var 1) (var 0) Prf.hyp1
          (lt_of_lt_of_le Prf.hyp0 (ipra_le_add_right u₂ c₂))
      have a4 : Δ ⊢[PRAAx] cell (subMat S₂ zero zero u₂ N₂) (var 1) (var 0) ≐ cell S₂ (var 1) (var 0) :=
        subMat_zero_at S₂ u₂ N₂ (var 1) (var 0) Prf.hyp1 (lt_of_lt_of_le Prf.hyp0 (ipra_le_add_right u₂ c₂))
      have a5 : Δ ⊢[PRAAx] cell (subMat S₂ zero zero u₂ u₂) (var 1) (var 0) ≐ cell S₂ (var 1) (var 0) :=
        subMat_zero_at S₂ u₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have req := rationalEq_trans (rationalEq_of_eq a1) (rationalEq_trans a2 (rationalEq_of_eq (a3.eqTrans (a4.eqTrans a5.eqSymm))))
      simpa only [Δ, CR₂, S₂, u₂, c₂, Syn.shift, subst_subMat, ConciseIPRA.PTm.subst_zero] using req
    have hBR : Γ ⊢[PRAAx] matEq (subMat CR u u c c) A2 c c := by
      refine matEq_intro _ _ c c ?_
      let CR₂ := Syn.shift (Syn.shift CR); let S₂ := Syn.shift (Syn.shift S)
      let A₂ := Syn.shift (Syn.shift A); let R₂ := Syn.shift (Syn.shift R)
      let u₂ := Syn.shift (Syn.shift u); let c₂ := Syn.shift (Syn.shift c); let N₂ := u₂ + c₂
      let Δ := lt (var 0) c₂ :: lt (var 1) c₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hCR₂ : Δ ⊢[PRAAx] matEq CR₂ (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂) N₂ N₂ := by
        simpa only [Δ, CR₂, S₂, A₂, R₂, u₂, c₂, N₂, N, Fm.shift, List.map_map, Function.comp_apply,
          Syn.shift, subst_matEq, subst_matMul, subst_vcatMat, subst_subMat,
          ConciseIPRA.PTm.subst_zero, PTm.subst_add] using hCR_vcat.shift.shift.wk.wk
      have a1 : Δ ⊢[PRAAx] cell (subMat CR₂ u₂ u₂ c₂ c₂) (var 1) (var 0) ≐
          cell CR₂ (u₂ + var 1) (u₂ + var 0) :=
        RationalBlockMatrices.subMat_at CR₂ u₂ u₂ c₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have a2 : Δ ⊢[PRAAx] rationalEq (cell CR₂ (u₂ + var 1) (u₂ + var 0))
          (cell (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂)
            (u₂ + var 1) (u₂ + var 0)) :=
        matEq_at hCR₂ (ipra_add_lt_add_left Prf.hyp1) (ipra_add_lt_add_left Prf.hyp0)
      have a3 : Δ ⊢[PRAAx] cell (vcatMat (subMat S₂ zero zero u₂ N₂) (matMul A₂ R₂ c₂ N₂ N₂) u₂ c₂ N₂)
            (u₂ + var 1) (u₂ + var 0) ≐
          cell (matMul A₂ R₂ c₂ N₂ N₂) (PTm.monus (u₂ + var 1) u₂) (u₂ + var 0) :=
        RationalBlockMatrices.vcatMat_bot _ _ u₂ c₂ N₂ (u₂ + var 1) (u₂ + var 0)
          (ipra_le_add_right u₂ (var 1)) (ipra_add_lt_add_left Prf.hyp1) (ipra_add_lt_add_left Prf.hyp0)
      have a4 : Δ ⊢[PRAAx] cell (matMul A₂ R₂ c₂ N₂ N₂) (PTm.monus (u₂ + var 1) u₂) (u₂ + var 0) ≐
          cell (matMul A₂ R₂ c₂ N₂ N₂) (zero + var 1) (u₂ + var 0) :=
        cell_congr (.eqRefl _) ((add_monus' (var 1) u₂).eqTrans (ipra_zero_add _).eqSymm) (.eqRefl _)
      have a5 : Δ ⊢[PRAAx] cell (subMat (matMul A₂ R₂ c₂ N₂ N₂) zero u₂ c₂ c₂) (var 1) (var 0) ≐
          cell (matMul A₂ R₂ c₂ N₂ N₂) (zero + var 1) (u₂ + var 0) :=
        RationalBlockMatrices.subMat_at (matMul A₂ R₂ c₂ N₂ N₂) zero u₂ c₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have req := rationalEq_trans (rationalEq_of_eq a1) (rationalEq_trans a2 (rationalEq_of_eq ((a3.eqTrans a4).eqTrans a5.eqSymm)))
      simpa only [Δ, CR₂, A₂, R₂, u₂, c₂, N₂, A2, N, Syn.shift, subst_subMat, subst_matMul,
        ConciseIPRA.PTm.subst_zero, PTm.subst_add] using req
    exact matEq_trans (RationalLocalDefect.matEq_blockLowerTri_of_subMat_zero CR u c hUR0)
      (RationalBlockTriangular.matEq_blockLowerTri hTL (matEq_refl _ c u) hBR)
  have hS_top := smithS_topLeft_diag_val p T M u c hp hNM hTInt hrankT
  have hTri_det := determinant_blockLowerTri (Γ := Γ) (subMat S zero zero u u) (subMat CR u zero c u) A2 u c
  have hTri_vm := value_multiply p (determinant (subMat S zero zero u u) u) (determinant A2 c) hp hS_top.andE₁ hA2nz
  have hTri_val := congr_value p (determinant CR N) _ hp hTri_vm.andE₁
    (rationalEq_trans (determinant_congr_matEq CR _ N hCR_tri) hTri_det)
  have hCR_eq : Γ ⊢[PRAAx] matEq CR (matMul C (matMul W R (M + c) N N) N (M + c) N) N N :=
    matMul_assoc C W R N (M + c) N N
  have hBound := rowLatticeVal_le_of_integral_comb p (matMul W R (M + c) N N) C (M + c) N hp
    (le_trans hNM (ipra_le_add_right M c)) hCInt
    ((det_val_of_matEq hp (matEq_symm hCR_eq) hTri_val.andE₁).andE₁)
  have hWrank : Γ ⊢[PRAAx] hasFullColRank p W (M + c) N :=
    fullColRank_of_witness p W (matMul R C (N) N (M + c)) (M + c) N hp
      (le_trans hNM (ipra_le_add_right M c))
      (integralRect_matMul p R C N N (M + c) hp hUR.andE₁ hCInt)
      (by
        have hRCW_eq : Γ ⊢[PRAAx] matEq (matMul (matMul R C N N (M + c)) W N (M + c) N)
            (matMul R (matMul C W N (M + c) N) N N N) N N :=
          matMul_assoc R C W N N (M + c) N
        have hCW_det : Γ ⊢[PRAAx] nonzero (determinant (matMul C W N (M + c) N) N) :=
          (det_val_split_mul hp (matEq_refl CR N N) hTri_val.andE₁).andE₁
        exact (det_val_of_matEq hp hRCW_eq (det_val_mul_right hp hRdet.andE₁ hCW_det).andE₁).andE₁)
  have hMulR := rowLatticeVal_mul_right p W R (M + c) N hp (le_trans hNM (ipra_le_add_right M c)) hWrank hRdet.andE₁
  have hDrop : Γ ⊢[PRAAx] zle (rowLatticeVal p W (M + c) N) (diagValSum p S u + value p (determinant A2 c)) := by
    refine zle_congr ?_ ?_ hBound.andE₂
    · refine ZT.derive ?_
      have e1 := ZT.toZ_eq hMulR.andE₂
      have e2 := ZT.toZ_eq hRdet.andE₂
      simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 ⊢
      linear_combination e1 + e2
    · refine ZT.derive ?_
      have e1 := ZT.toZ_eq (det_val_of_matEq hp (matEq_symm hCR_eq) hTri_val.andE₁).andE₂
      have e2 := ZT.toZ_eq hTri_val.andE₂
      have e3 := ZT.toZ_eq hTri_vm.andE₂
      have e4 := ZT.toZ_eq hS_top.andE₂
      simp only [ZT.toZ_add] at e3 ⊢
      linear_combination e1 + e2 + e3 + e4
  exact .andI hWrank hDrop

/-- **Near-identity tail colength drop**: when `A2 := subMat (A · R) zero u c c` is
`p`-adically close to the identity (`A2 ~ I_c + P` with `pDivRect p P c c`), `A2` is
`p`-unimodular (`v_p(det A2) = 0`), so stacking `A` drops `rowLatticeVal` below `diagValSum p S u`. -/
theorem rowLatticeVal_vcat_drop_of_nearId_tail (p T A P M u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hTInt : Γ ⊢[PRAAx] integralRect p T M (u + c))
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hP : Γ ⊢[PRAAx] pDivRect p P c c)
    (hNearId : Γ ⊢[PRAAx] matEq (subMat (matMul A (smithR p T M (u + c)) c (u + c) (u + c)) zero u c c)
      (matAdd (identityMat c) P c c) c c) :
    let N := u + c
    let S := smithS p T M N
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat T A M c N) (M + c) N ⋏
      zle (rowLatticeVal p (vcatMat T A M c N) (M + c) N) (diagValSum p S u) := by
  intro N S
  let A2 := subMat (matMul A (smithR p T M N) c N N) zero u c c
  have hUni := nearId_add_unimodular p P c hp hP
  have hIdDet := unimodular_det_unit p (matAdd (identityMat c) P c c)
    (localSmithInv p (matAdd (identityMat c) P c c) c) c hp hUni
  have hA2Det := det_val_of_matEq hp hNearId hIdDet.andE₁
  have hTail := rowLatticeVal_vcat_drop_of_tail_block p T A M u c hp hNM hTInt hrankT hA2Det.andE₁
  have hR : Γ ⊢[PRAAx] ZT.eq (diagValSum p S u + value p (determinant A2 c)) (diagValSum p S u) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hA2Det.andE₂
    have e2 := ZT.toZ_eq hIdDet.andE₂
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e2 ⊢
    linear_combination e1 + e2
  exact .andI hTail.andE₁ (zle_congr (zt_eq_refl _) hR hTail.andE₂)

/-- **Multilevel layer-spanning colength drop (`≥ c · d`)**: if the last `c` Smith invariant
factors `(smithS p T M (u + c))_{u+j, u+j}` (`j < c`) each have valuation `≥ d`, and appending
`A` produces a near-identity `c × c` tail block in `R`-coordinates, then the vertical stack
`vcatMat T A` lowers `rowLatticeVal` by at least `c * d`. -/
theorem rowLatticeVal_vcat_drop_ge_layer (p T A P M u c : PTm n) (d : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hTInt : Γ ⊢[PRAAx] integralRect p T M (u + c))
    (hrankT : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hLayer : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift c) ⟶
      zle ⟨Syn.shift d.pos, Syn.shift d.neg⟩
        (value (Syn.shift p) (cell (Syn.shift (smithS p T M (u + c))) (Syn.shift u + var 0) (Syn.shift u + var 0)))))
    (hP : Γ ⊢[PRAAx] pDivRect p P c c)
    (hNearId : Γ ⊢[PRAAx] matEq (subMat (matMul A (smithR p T M (u + c)) c (u + c) (u + c)) zero u c c)
      (matAdd (identityMat c) P c c) c c) :
    let N := u + c
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat T A M c N) (M + c) N ⋏
      zle (ZT.ofNat c * d) (rowLatticeVal p T M N - rowLatticeVal p (vcatMat T A M c N) (M + c) N) := by
  intro N
  let S := smithS p T M N
  have hDrop := rowLatticeVal_vcat_drop_of_nearId_tail p T A P M u c hp hNM hTInt hrankT hP hNearId
  have hSmith := rowLatticeVal_eq_diagValSum_smithS p T M N hp hNM hTInt hrankT
  have hTailMul := diagValSum_split_tail_ge_mul p S N u c d hp (le_refl (u + c)) hLayer
  have hAdd := zle_add hTailMul (zle_neg hDrop.andE₂)
  have hL : Γ ⊢[PRAAx] ZT.eq
      ((diagValSum p S u + ZT.ofNat c * d) + -(diagValSum p S u)) (ZT.ofNat c * d) := by
    refine ZT.derive ?_
    simp only [ZT.toZ_add, ZT.toZ_neg]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq
      (diagValSum p S N + -(rowLatticeVal p (vcatMat T A M c N) (M + c) N))
      (rowLatticeVal p T M N - rowLatticeVal p (vcatMat T A M c N) (M + c) N) := by
    refine ZT.derive ?_
    have eS := ZT.toZ_eq hSmith.andE₁
    simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at eS ⊢
    linear_combination -eS
  exact .andI hDrop.andE₁ (zle_congr hL hR hAdd)

/-! ## Section 4: Hadamard Metric Transform & Local Price Invariance -/

private theorem gramMatrix_eq_matMul (H B m : PTm n) :
    Γ ⊢[PRAAx] matEq (gramMatrix H B m)
      (matMul (matMul (transpose B m m) H m m m) B m m m) m m := by
  have p1 := product_eq_matMul (Γ := Γ) (product (transpose B m m) H m) B m
  have p2 := matMul_congr_left B m m m (product_eq_matMul (Γ := Γ) (transpose B m m) H m)
  exact matEq_trans p1 p2

private theorem gramMatrix_congr_transform (H A B m : PTm n) :
    Γ ⊢[PRAAx] matEq (gramMatrix H (matMul A B m m m) m)
      (gramMatrix (gramMatrix H A m) B m) m m := by
  have g1 := gramMatrix_eq_matMul (Γ := Γ) H (matMul A B m m m) m
  have g2 := matEq_symm (gramMatrix_eq_matMul (Γ := Γ) (gramMatrix H A m) B m)
  have t1 := transpose_matMul (Γ := Γ) A B m m m
  have m1 := matMul_congr_left (matMul A B m m m) m m m (matMul_congr_left H m m m t1)
  have m2 := matMul_congr_left (matMul A B m m m) m m m
    (matMul_assoc (Γ := Γ) (transpose B m m) (transpose A m m) H m m m m)
  have m3 := matEq_symm (matMul_assoc (Γ := Γ) (matMul (transpose B m m) (matMul (transpose A m m) H m m m) m m m) A B m m m m)
  have m4 := matMul_congr_left B m m m (matMul_assoc (Γ := Γ) (transpose B m m) (matMul (transpose A m m) H m m m) A m m m m)
  have m5 := matMul_congr_left B m m m
    (matMul_congr_right (transpose B m m) m m m (matEq_symm (gramMatrix_eq_matMul (Γ := Γ) H A m)))
  exact matEq_trans g1 (matEq_trans m1 (matEq_trans m2 (matEq_trans m3 (matEq_trans m4 (matEq_trans m5 g2)))))

/-- **Local price invariance under a `p`-unimodular metric frame**: if `U` is `p`-unimodular with
inverse `Uinv`, changing variables `(T, H, B) ↦ (T · Uinv, gramMatrix H Uinv N, U · B)` leaves
`hasFullColRank`, `rowLatticeVal`, `v_p(det B)`, `v_p(det H)`, `v_p(det (gramMatrix H B N))`,
and the local price gap `v_p(det B) - rowLatticeVal p T M N` completely invariant, while satisfying
`gramMatrix (gramMatrix H Uinv N) (U · B) N ~ gramMatrix H B N`. -/
theorem metricTransform_local_invariance (p T H B U Uinv M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hU : Γ ⊢[PRAAx] unimodular p U Uinv N)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H N))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B N)) :
    let T' := matMul T Uinv M N N
    let H' := gramMatrix H Uinv N
    let B' := matMul U B N N N
    Γ ⊢[PRAAx] hasFullColRank p T' M N ⋏
      ZT.eq (rowLatticeVal p T' M N) (rowLatticeVal p T M N) ⋏
      nonzero (determinant B' N) ⋏
      ZT.eq (value p (determinant B' N)) (value p (determinant B N)) ⋏
      nonzero (determinant H' N) ⋏
      ZT.eq (value p (determinant H' N)) (value p (determinant H N)) ⋏
      matEq (gramMatrix H' B' N) (gramMatrix H B N) N N ⋏
      nonzero (determinant (gramMatrix H B N) N) ⋏
      nonzero (determinant (gramMatrix H' B' N) N) ⋏
      ZT.eq (value p (determinant (gramMatrix H' B' N) N))
        (value p (determinant (gramMatrix H B N) N)) ⋏
      ZT.eq (value p (determinant B' N) - rowLatticeVal p T' M N)
        (value p (determinant B N) - rowLatticeVal p T M N) := by
  intro T' H' B'
  have hUdet := unimodular_det_unit p U Uinv N hp hU
  have hUinvDet := unimodular_det_unit p Uinv U N hp (unimodular_symm hU)
  have hTrank := rowLatticeVal_mul_right p T Uinv M N hp hNM hrank hUinvDet.andE₁
  have hTEq : Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p T' M N) (rowLatticeVal p T M N) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hTrank.andE₂
    have e2 := ZT.toZ_eq hUinvDet.andE₂
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 ⊢
    linear_combination e1 + e2
  have hBdet := det_val_mul_right hp hUdet.andE₁ hB
  have hBEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant B' N)) (value p (determinant B N)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hBdet.andE₂
    have e2 := ZT.toZ_eq hUdet.andE₂
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 ⊢
    linear_combination e1 + e2
  have hHdet := gram_matrix_value p H Uinv N hp hH hUinvDet.andE₁
  have hHEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant H' N)) (value p (determinant H N)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hHdet.andE₂
    have e2 := ZT.toZ_eq hUinvDet.andE₂
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, two, one, Q.mk_succ, Q.mk_zero,
      map_add, map_one, map_zero, _root_.zero_add] at e1 e2 ⊢
    linear_combination e1 + 2 * e2
  have hGramEq : Γ ⊢[PRAAx] matEq (gramMatrix H' B' N) (gramMatrix H B N) N N := by
    have c1 := matEq_symm (gramMatrix_congr_transform (Γ := Γ) H Uinv B' N)
    have c2 : Γ ⊢[PRAAx] matEq (matMul Uinv B' N N N) B N N :=
      matEq_trans (matEq_symm (matMul_assoc Uinv U B N N N N))
        (matEq_trans (matMul_congr_left B N N N hU.andE₂.andE₂.andE₂) (matMul_id_left B N N))
    have d1 := gramMatrix_eq_matMul (Γ := Γ) H (matMul Uinv B' N N N) N
    have d2 := matMul_congr_left (matMul Uinv B' N N N) N N N
      (matMul_congr_left H N N N (transpose_congr_matEq c2))
    have d3 := matMul_congr_right (matMul (transpose B N N) H N N N) N N N c2
    have d4 := matEq_symm (gramMatrix_eq_matMul (Γ := Γ) H B N)
    have c3 := matEq_trans d1 (matEq_trans d2 (matEq_trans d3 d4))
    exact matEq_trans c1 c3
  have hGnz := (gram_matrix_value p H B N hp hH hB).andE₁
  have hG' := det_val_of_matEq hp hGramEq hGnz
  have hPrice : Γ ⊢[PRAAx] ZT.eq (value p (determinant B' N) - rowLatticeVal p T' M N)
      (value p (determinant B N) - rowLatticeVal p T M N) := by
    refine ZT.derive ?_
    rw [ZT.toZ_sub, ZT.toZ_sub, ZT.toZ_eq hBEq, ZT.toZ_eq hTEq]
  exact .andI hTrank.andE₁ (.andI hTEq (.andI hBdet.andE₁ (.andI hBEq
    (.andI hHdet.andE₁ (.andI hHEq (.andI hGramEq (.andI hGnz (.andI hG'.andE₁ (.andI hG'.andE₂ hPrice)))))))))

/-- `PTm 2` integrand `(k, (p, (H, m))) ↦ val p (denominatorOf (pivot H m k))`. -/
def pivotDenValBody : PTm 2 :=
  val (fstT (var 1)) (denominatorOf (pivot (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)))

/-- Sum `∑_{k < m} v_p(denominatorOf (pivot H m k))` tracking the negative valuation shift of
`scaledFactor H m` relative to `unitFactor H m`. -/
def pivotDenValSum (p H m : PTm n) : PTm n :=
  ap2 (sumF pivotDenValBody) m (pairT p (pairT H m))

ipra_subst pivotDenValSum [subst_ap2, subst_pairT]

private theorem pivotDenValBody_at (p H m k : PTm n) :
    Γ ⊢[PRAAx] inst2 pivotDenValBody k (pairT p (pairT H m)) ≐
      val p (denominatorOf (pivot H m k)) := by
  have hsub : inst2 pivotDenValBody k (pairT p (pairT H m)) =
      val (fstT (pairT p (pairT H m)))
        (denominatorOf (pivot (fstT (sndT (pairT p (pairT H m))))
          (sndT (sndT (pairT p (pairT H m)))) k)) := by
    simp only [pivotDenValBody, inst2, subst_val, subst_denominatorOf,
      RationalSymmetricFactorization.subst_pivot, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  have hp : Γ ⊢[PRAAx] fstT (pairT p (pairT H m)) ≐ p := fst_pair _ _
  have hH : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT H m))) ≐ H :=
    (congrFst (snd_pair p (pairT H m))).eqTrans (fst_pair H m)
  have hm : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT H m))) ≐ m :=
    (congrSnd (snd_pair p (pairT H m))).eqTrans (snd_pair H m)
  ipra_congr (val (var 0) (denominatorOf (pivot (var 1) (var 2) (var 3))) : PTm 4)
    with [hp, hH, hm, .eqRefl k] using [subst_val, subst_denominatorOf,
      RationalSymmetricFactorization.subst_pivot]

/-- **Cholesky determinant denominator shift identity**: for any symmetric `m × m` matrix `H`
with positive Schur pivots, `det (scaledFactor H m) = - ∑_{k < m} v_p(den(pivot_k))` at valuation `v_p`,
and `v_p(det H) = v_p(det (metric pivotWeight m (H, m))) - 2 * ∑_{k < m} v_p(den(pivot_k))`. -/
theorem symmetric_cholesky_det_shift (p H m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    let L := scaledFactor H m
    let D := metric pivotWeight m (pairT H m)
    Γ ⊢[PRAAx] nonzero (determinant L m) ⋏
      ZT.eq (value p (determinant L m)) (-(ZT.ofNat (pivotDenValSum p H m))) ⋏
      nonzero (determinant H m) ⋏
      nonzero (determinant D m) ⋏
      ZT.eq (value p (determinant H m))
        (value p (determinant D m) - ZT.ofNat two * ZT.ofNat (pivotDenValSum p H m)) := by
  intro L D
  have hNZ := positive_pivots_nonzero H m hPos
  have hLTri := row_scale_upper_triangular pivotScale (unitFactor H m) m (pairT H m)
    (unit_factor_upper_triangular H m hSym hNZ)
  have hDetProd := upper_triangular_determinant L m hLTri
  let p₁ := Syn.shift p; let H₁ := Syn.shift H; let m₁ := Syn.shift m
  let L₁ := scaledFactor H₁ m₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) m₁)
      (.and (nonzeroB (diagonalProduct L₁ (var 0)))
        (ztEqB (value p₁ (diagonalProduct L₁ (var 0)))
          ⟨zero, ap2 (sumF pivotDenValBody) (var 0) (pairT p₁ (pairT H₁ m₁))⟩))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶
      nonzero (diagonalProduct L₁ (var 0)) ⋏
      ZT.eq (value p₁ (diagonalProduct L₁ (var 0)))
        ⟨zero, ap2 (sumF pivotDenValBody) (var 0) (pairT p₁ (pairT H₁ m₁))⟩
  have hAll : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      have hp0 : (le zero m :: Γ) ⊢[PRAAx] prime p := hp.wk
      have hv1 := value_one p hp0
      have hcz := congr_value p (diagonalProduct L zero) scalarOne hp0 hv1.andE₁
        (rationalEq_of_eq (product_zero diagCellBody L))
      have hsum0 := sum_zero (Γ := le zero m :: Γ) pivotDenValBody (pairT p (pairT H m))
      have heq : (le zero m :: Γ) ⊢[PRAAx] ZT.eq (value p (diagonalProduct L zero))
          ⟨zero, ap2 (sumF pivotDenValBody) zero (pairT p (pairT H m))⟩ := by
        refine ZT.derive ?_
        have e1 := ZT.toZ_eq hcz.andE₂
        have e2 := ZT.toZ_eq hv1.andE₂
        have e3 := natEq hsum0
        simp only [ZT.toZ_ofNat] at e2
        simp only [ZT.toZ, Q.mk_zero, map_zero] at e1 e2 e3 ⊢
        linear_combination e1 + e2 + e3
      simpa only [invFm, p₁, H₁, m₁, L₁, L, Fm.subst_imp, Fm.subst_and, subst_le,
        subst_nonzero, subst_diagonalProduct, subst_scaledFactor, ZT.subst_eq,
        subst_value, zt_subst_mk, subst_ap2, subst_pairT, PTm.subst_zero, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using Prf.andI hcz.andE₁ heq
    · refine .impI ?_
      let Δ := le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
      have htm : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
      have hih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt htm)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hPos₁ : Δ ⊢[PRAAx] positivePivots H₁ m₁ := by
        simpa only [Δ, H₁, m₁, Fm.shift, List.map_map, Function.comp_apply,
          RationalSymmetricFactorization.subst_positivePivots, Syn.shift] using hPos.shift.wk.wk
      have hNZ₁ := positive_pivots_nonzero H₁ m₁ hPos₁
      have hpivNz := nonzero_pivot_at hNZ₁ htm
      let d := denominatorOf (pivot H₁ m₁ (var 0))
      have hdPos : Δ ⊢[PRAAx] le one d := denominator_positive _
      have hScaleAt := pivot_scale_at (Γ := Δ) H₁ m₁ (var 0)
      have hUnitAt := unit_factor_cell (Γ := Δ) H₁ m₁ (var 0) (var 0) htm htm
      have hDivSelf : Δ ⊢[PRAAx] divide (cell (RationalSymmetricFactorization.residual H₁ m₁ (var 0)) (var 0) (var 0))
          (pivot H₁ m₁ (var 0)) ≐ scalarOne :=
        divide_self (pivot H₁ m₁ (var 0)) hpivNz
      have hCellL : Δ ⊢[PRAAx] rationalEq (cell L₁ (var 0) (var 0)) (normalize (ZT.ofNat one) d) := by
        have r1 := rationalEq_of_eq (row_scale_cell pivotScale (unitFactor H₁ m₁) m₁ (pairT H₁ m₁) (var 0) (var 0) htm htm)
        have r2 := rationalEq_of_eq (multiply_congr hScaleAt (hUnitAt.eqTrans hDivSelf))
        have r3 := rationalEq_of_eq (multiply_one_right (Γ := Δ) (normalize (ZT.ofNat one) d))
        exact rationalEq_trans r1 (rationalEq_trans r2 (rationalEq_trans r3 (rationalEq_recode (normalize (ZT.ofNat one) d))))
      have hNormVal := value_of_representation p₁ (normalize (ZT.ofNat one) d) d (ZT.ofNat one)
        hp₁ (le_congr (.eqRefl one) (zabs_ofNat one).eqSymm (le_refl one)) hdPos
        (normalize_preserves_value (ZT.ofNat one) d hdPos)
      have hCellVal := congr_value p₁ (cell L₁ (var 0) (var 0)) (normalize (ZT.ofNat one) d)
        hp₁ hNormVal.andE₁ hCellL
      have hProdSucc : Δ ⊢[PRAAx] diagonalProduct L₁ (succ (var 0)) ≐
          multiply (diagonalProduct L₁ (var 0)) (cell L₁ (var 0) (var 0)) := by
        have dc : inst2 diagCellBody (var 0) L₁ = cell L₁ (var 0) (var 0) := by
          simp only [diagCellBody, inst2, subst_cell, Syn.subst_var,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        simpa only [diagonalProduct, dc] using product_succ diagCellBody (var 0) L₁
      have hMul := value_multiply p₁ (diagonalProduct L₁ (var 0)) (cell L₁ (var 0) (var 0))
        hp₁ hih.andE₁ hCellVal.andE₁
      have hProdVal := congr_value p₁ (diagonalProduct L₁ (succ (var 0))) _
        hp₁ hMul.andE₁ (rationalEq_of_eq hProdSucc)
      have hValOne : Δ ⊢[PRAAx] val p₁ (zabs (ZT.ofNat one)) ≐ zero :=
        (val_congr (.eqRefl p₁) (zabs_ofNat one)).eqTrans (val_one hp₁.andE₁)
      have hSumStep := (congrAdd (.eqRefl _) (pivotDenValBody_at (Γ := Δ) p₁ H₁ m₁ (var 0)).eqSymm).eqTrans
        (sum_succ' pivotDenValBody (var 0) (pairT p₁ (pairT H₁ m₁))).eqSymm
      have heq : Δ ⊢[PRAAx] ZT.eq (value p₁ (diagonalProduct L₁ (succ (var 0))))
          ⟨zero, ap2 (sumF pivotDenValBody) (succ (var 0)) (pairT p₁ (pairT H₁ m₁))⟩ := by
        refine ZT.derive ?_
        have e1 := ZT.toZ_eq hProdVal.andE₂
        have e2 := ZT.toZ_eq hMul.andE₂
        have e3 : ZT.toZ Δ (value p₁ (diagonalProduct L₁ (var 0))) =
            ZT.toZ Δ ⟨zero, ap2 (sumF pivotDenValBody) (var 0) (pairT p₁ (pairT H₁ m₁))⟩ :=
          ZT.toZ_eq hih.andE₂
        have e4 := ZT.toZ_eq hCellVal.andE₂
        have e5 := ZT.toZ_eq hNormVal.andE₂
        have e6 := natEq hValOne
        have e7 := natEq hSumStep
        rw [ZT.toZ_add] at e2
        simp only [d, ZT.toZ, Q.mk_zero, Q.mk_add, map_zero, map_add, _root_.zero_sub] at e1 e2 e3 e4 e5 e6 e7 ⊢
        linear_combination e1 + e2 + e3 + e4 + e5 + e6 - e7
      simpa only [invFm, p₁, H₁, m₁, L₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_nonzero,
        subst_diagonalProduct, subst_scaledFactor, ZT.subst_eq, subst_value, zt_subst_mk,
        subst_ap2, subst_pairT, PTm.subst_zero, PTm.subst_succ, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift] using Prf.andI hProdVal.andE₁ heq
  have hAt : Γ ⊢[PRAAx] nonzero (diagonalProduct L m) ⋏
      ZT.eq (value p (diagonalProduct L m)) ⟨zero, pivotDenValSum p H m⟩ := by
    have hi : Γ ⊢[PRAAx] le m m ⟶
        nonzero (diagonalProduct L m) ⋏ ZT.eq (value p (diagonalProduct L m)) ⟨zero, pivotDenValSum p H m⟩ := by
      simpa only [invFm, p₁, H₁, m₁, L₁, L,
        pivotDenValSum, Fm.subst_imp, Fm.subst_and, subst_le, subst_nonzero,
        subst_diagonalProduct, subst_scaledFactor, ZT.subst_eq, subst_value, zt_subst_mk,
        subst_ap2, subst_pairT, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hAll.allE m
    exact Prf.impE hi (le_refl m)
  have hLDetVal := congr_value p (determinant L m) (diagonalProduct L m) hp hAt.andE₁ hDetProd
  have hLShiftEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant L m)) (-(ZT.ofNat (pivotDenValSum p H m))) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hLDetVal.andE₂
    have e2 := ZT.toZ_eq hAt.andE₂
    rw [ZT.toZ_neg, ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_zero, map_zero, _root_.zero_sub] at e1 e2 ⊢
    linear_combination e1 + e2
  have hDnz : Γ ⊢[PRAAx] nonzero (determinant D m) :=
    metric_nonzero pivotWeight m (pairT H m) (positive_pivots_weights H m hPos)
  have hCval := gram_matrix_value p D L m hp hDnz hLDetVal.andE₁
  have hH_eq : Γ ⊢[PRAAx] matEq H (gramMatrix D L m) m m :=
    matEq_of_sameCells (symmetric_positive_certificate H m hSym hPos)
  have hHval := det_val_of_matEq hp hH_eq hCval.andE₁
  have hHEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant H m))
      (value p (determinant D m) - ZT.ofNat two * ZT.ofNat (pivotDenValSum p H m)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hHval.andE₂
    have e2 := ZT.toZ_eq hCval.andE₂
    have e3 := ZT.toZ_eq hLShiftEq
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat, two, one,
      Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero, _root_.zero_add] at e2 e3 ⊢
    linear_combination e1 + e2 + 2 * e3
  exact .andI hLDetVal.andE₁ (.andI hLShiftEq (.andI hHval.andE₁ (.andI hDnz hHEq)))

/-- **Symmetric Cholesky metric transform invariance**: when the Cholesky factor `L := scaledFactor H m`
is `p`-integral (`integralRect p L m m`), its negative-valuation denominator shift vanishes identically,
so `L` is `p`-unimodular with explicit inverse `localSmithInv p L m`, `metricTransform_local_invariance`
applies to `(T, H, B)`, and `gramMatrix (metric pivotWeight m (pairT H m)) (L · B) m ~ gramMatrix H B m`. -/
theorem symmetric_cholesky_metricTransform_invariance (p T H B M m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hmM : Γ ⊢[PRAAx] le m M)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hLInt : Γ ⊢[PRAAx] integralRect p (scaledFactor H m) m m)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M m)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    let L := scaledFactor H m
    let Linv := localSmithInv p L m
    let D := metric pivotWeight m (pairT H m)
    let T' := matMul T Linv M m m
    let B' := matMul L B m m m
    Γ ⊢[PRAAx] unimodular p L Linv m ⋏
      ZT.eq (value p (determinant L m)) (ZT.ofNat zero) ⋏
      hasFullColRank p T' M m ⋏
      ZT.eq (rowLatticeVal p T' M m) (rowLatticeVal p T M m) ⋏
      nonzero (determinant B' m) ⋏
      ZT.eq (value p (determinant B' m)) (value p (determinant B m)) ⋏
      ZT.eq (value p (determinant H m)) (value p (determinant D m)) ⋏
      matEq (gramMatrix D B' m) (gramMatrix H B m) m m ⋏
      nonzero (determinant (gramMatrix H B m) m) ⋏
      nonzero (determinant (gramMatrix D B' m) m) ⋏
      ZT.eq (value p (determinant (gramMatrix D B' m) m)) (value p (determinant (gramMatrix H B m) m)) ⋏
      ZT.eq (value p (determinant B' m) - rowLatticeVal p T' M m)
        (value p (determinant B m) - rowLatticeVal p T M m) := by
  intro L Linv D T' B'
  have hShift := symmetric_cholesky_det_shift p H m hp hSym hPos
  have hLNN := integral_nonnegative p L m hp (integralMatrix_of_integralRect hLInt)
  have hLZero : Γ ⊢[PRAAx] ZT.eq (value p (determinant L m)) (ZT.ofNat zero) := by
    refine zle_antisymm ?_ hLNN
    have hNeg : Γ ⊢[PRAAx] zle (-(ZT.ofNat (pivotDenValSum p H m))) (ZT.ofNat zero) := by
      change Γ ⊢[PRAAx] le (zero + zero) (zero + pivotDenValSum p H m)
      exact le_congr (ipra_zero_add zero).eqSymm (ipra_zero_add _).eqSymm (zero_le (pivotDenValSum p H m))
    exact zle_congr (zt_eq_symm hShift.andE₂.andE₁) (zt_eq_refl _) hNeg
  have hUni := unimodular_of_det_val_zero p L m hp hLInt hShift.andE₁ hLZero
  have hInv := metricTransform_local_invariance p T H B L Linv M m hp hmM hUni hrank
    hShift.andE₂.andE₂.andE₁ hB
  have hSumZero : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pivotDenValSum p H m)) (ZT.ofNat zero) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hLZero
    have e2 := ZT.toZ_eq hShift.andE₂.andE₁
    simp only [L, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 ⊢
    linear_combination e2 - e1
  have hH_D_Eq : Γ ⊢[PRAAx] ZT.eq (value p (determinant H m)) (value p (determinant D m)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hShift.andE₂.andE₂.andE₂.andE₂
    have e2 := ZT.toZ_eq hSumZero
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, two, one, Q.mk_succ, Q.mk_zero,
      map_add, map_one, map_zero, _root_.zero_add] at e1 e2 ⊢
    linear_combination e1 - 2 * e2
  have hCert : Γ ⊢[PRAAx] matEq H (gramMatrix D L m) m m :=
    matEq_of_sameCells (symmetric_positive_certificate H m hSym hPos)
  have hDB'Eq : Γ ⊢[PRAAx] matEq (gramMatrix D B' m) (gramMatrix H B m) m m := by
    have c1 := gramMatrix_congr_transform (Γ := Γ) D L B m
    have g1 := gramMatrix_eq_matMul (Γ := Γ) (gramMatrix D L m) B m
    have g2 := matMul_congr_left B m m m
      (matMul_congr_right (transpose B m m) m m m (matEq_symm hCert))
    have g3 := matEq_symm (gramMatrix_eq_matMul (Γ := Γ) H B m)
    exact matEq_trans c1 (matEq_trans g1 (matEq_trans g2 g3))
  have hDB' := det_val_of_matEq hp hDB'Eq hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact .andI hUni (.andI hLZero (.andI hInv.andE₁ (.andI hInv.andE₂.andE₁
    (.andI hInv.andE₂.andE₂.andE₁ (.andI hInv.andE₂.andE₂.andE₂.andE₁
      (.andI hH_D_Eq (.andI hDB'Eq (.andI hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        (.andI hDB'.andE₁ (.andI hDB'.andE₂ hInv.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))))))))))

/-! ## Section 5: Axiom Verification -/

#print axioms determinant_size_zero
#print axioms matMul_eq_zero_cancel_right
#print axioms diagValSum_mono_prefix
#print axioms diagValSum_split_tail_ge_mul
#print axioms diagValSum_tail_ge_mul
#print axioms focused_lifting_defect_le
#print axioms focused_lifting_rect_defect_le
#print axioms focused_lifting_defect_budget
#print axioms filtered_defect_zero_of_full_rank
#print axioms latticeInterBasis
#print axioms subst_latticeInterBasis
#print axioms latticeInter_val_add_sum_eq
#print axioms latticeInterFactor
#print axioms subst_latticeInterFactor
#print axioms latticeInter_universal
#print axioms latticeInter_integral_and_subadd
#print axioms latticeInterSeq
#print axioms subst_latticeInterSeq
#print axioms natDetValBody
#print axioms latticeInterSeq_props
#print axioms rowLatticeVal_vcat_drop_of_tail_block
#print axioms rowLatticeVal_vcat_drop_of_nearId_tail
#print axioms rowLatticeVal_vcat_drop_ge_layer
#print axioms metricTransform_local_invariance
#print axioms pivotDenValBody
#print axioms pivotDenValSum
#print axioms subst_pivotDenValSum
#print axioms symmetric_cholesky_det_shift
#print axioms symmetric_cholesky_metricTransform_invariance

end LeanProofs.IPRA.Analysis.RationalLocalLifting

