import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDuality
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowCauchyBinet
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Foundations.BooleanizationCorollaries

/-!
# Sharp Maximal Minors, Relation-Matrix Extraction, and Block Fitting Bounds in iPRA

General `p`-local linear algebra module (outside `GRH/`) formalizing the constructive iPRA
analogues of `Lib/General/Algebra/SharpMinors.lean` and `Lib/General/Algebra/BlockFittingBound.lean`:

- **Section 0**: Rectangular Cauchy–Binet valuation floor (`atLeast_det_matMul_of_rowMinors`) via
  `RowCauchyBinet`, column/row selection matrices (`colSelectMat`, `rowSelectRect`, `rowSelectMat`),
  bounded least sharp-minor search (`firstSharpMinor`, `exists_rowMinor_val_le`), and single-row
  diagonal scaling (`singleRowDiagMat`, `atLeast_det_of_row_atLeast`).
- **Section 1**: Sharp maximal minors (`augMat`, `rightKerLattice`, `sharpMinorWord`,
  `sharpMinorMat`, `sharpMinor_upper_bound`, `sharpMinor_attains`, `sharpMinor_isLeast`): the least
  `p`-adic valuation among nonzero maximal minors of `(A; p^e I_r)` equals `modLen` of the right
  kernel modulo `p^e`.
- **Section 2**: Constructive relation-matrix extraction and block Fitting bounds
  (`isModLattice_weaken_exp`, `spanModLattice_sub_of_le`, `rightKerLattice_modLen_mono`,
  `spanCombCoord`, `spanCombMat`, `spanCombMat_congr_spanModLattice`,
  `spanCombMat_det_val_eq_of_lt`, `sharpMinor_pure_rows_of_lt`,
  `rightKerLattice_stabilizes_of_lt`, `blockFitting_comb_bound`,
  `blockFitting_comb_bound_of_succ`, `blockFitting_rowMinor_bound`).
- **Section 3**: Axiom audit for all public results.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalSharpMinors

open_ipra
open LeanProofs.IPRA (one two inst2 inst3 subst_inst2 subst_inst3 congrInst2
  rec2_zero rec2_succ add_le_add₂ add_le_add_left add_le_add_right subst_repl_shift
  pw pw_zero pw_add pw_succ zero_or_succ succ_mul zero_mul one_mul zero_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_le first_found first_before)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant determinant_embedding)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  embed subst_embed embed_eq_iff embed_canonical embed_zero embed_one embed_multiply embed_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (add_congr multiply_congr multiply_commutative multiply_associative)
open RationalArithmetic (add multiply negative productDenominator
  subst_add subst_multiply subst_negative multiply_guard product_denominator_positive)
open RationalDivision (divide subtract reciprocal reciprocal_nonzero multiply_reciprocal_right
  multiply_reciprocal_left multiply_one_right rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_recode rationalEq_multiply_congr)
open RationalSupMetric (numeratorOf subst_numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral integral_multiply denominator_valuation_zero
  determinant_integral subst_integral)
open RationalPrimeIntegralTransfer (integral_of_equal)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_one value_reciprocal atLeast_mono
  atLeast_congr_bound atLeast_of_rationalEq_zero atLeast_zero_of_integral atLeast_multiply
  zle_refl zle_trans zle_congr zle_add zle_neg zle_sub_add_iff zle_antisymm le_of_add_le_add_left)
open RationalPrimeSumFloor (atLeast subst_atLeast floor_of_equal sum_floor scale_iff)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalGaussianRealPart (realBody real_zero real_product real_sum rational_sum_zero)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup sum_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero subst_qzero qmul subst_qmul canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarBody scalarData
  subst_scalarData scalar_body_at)
open GaussianRationalValueEquality (valueEqual value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual
  scalar_det_congr)
open GaussianScalarRectangularDeterminant (rectangularProduct subst_rectangularProduct
  rectangular_product_lookup selectedColumns subst_selectedColumns selected_columns_lookup
  orderedData subst_orderedData)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity
  (digitRows subst_digitRows digit_rows_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinor
  (rowMinor subst_rowMinor row_minor_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowIncreasing
  (increasingWordBit subst_increasingWordBit increasing_rows_bit_cases
  increasing_word_bit_reflection increasingRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowCauchyBinet
  (groupedSum subst_groupedSum groupedBody grouped_body_kept
  grouped_body_skipped rectangular_cauchy_binet_all)
open RationalMatrixAlgebra (subst_up_shift subst_succ_eq_shift
  isEq subst_isEq isEq_congr isEq_cases isEq_of_eq eq_of_isEq_one ne_of_isEq_zero isEq_of_ne isEq_self
  isLt subst_isLt isLt_congr isLt_of_lt isLt_of_le isLt_cases
  condVal subst_condVal condVal_congr condVal_one condVal_zero cell_congr
  matMul_cell matMul_cell_embedding qsum_single_term integral_one integral_zero integral_congr
  identityMat subst_identityMat identityMat_at wellFormedRect_identityMat determinant_identityMat
  determinant_congr_matEq determinant_matMul
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_of_eq subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul
  wellFormedRect wellFormedRect_matMul wellFormed_congr
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq
  integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect
  subst_integralRect)
open RationalBlockMatrices (vcatMat subst_vcatMat vcatMat_top vcatMat_bot integralRect_vcatMat
  hcatMat subst_hcatMat integralRect_hcatMat hcatMat_left subMat subst_subMat)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at integralRect_zeroMat matNeg subst_matNeg
  integralRect_matNeg matAdd subst_matAdd integralRect_matAdd matAdd_congr_matEq matAdd_comm
  matAdd_assoc matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matEq_vcatMat
  matMul_zero_left matMul_zero_right matMul_hcat_vcat matMul_vcat_left)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matAdd_sub_cancel)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
  integralRect_scaleMat localSmithInv subst_localSmithInv localSmithInv_mul_right
  localSmithInv_mul_left)
open RationalLocalSmith (nonzero_multiply_iff isDiagMat isDiagMat_intro isDiagMat_at
  determinant_diag_val diagValSum subst_diagValSum toZ_diagValSum_zero toZ_diagValSum_succ)
open RationalLocalLattice (rowBasis subst_rowBasis rowBasisCoord subst_rowBasisCoord
  rowBasisSpan subst_rowBasisSpan rowBasisCoord_integral rowBasisSpan_integral rowBasis_span_eq
  integralRect_subMat_zero matEq_subMat_zero matMul_topRows)
open RationalLocalDefect (integralRect_subMat matEq_subMat matEq_hcat_subMat matMul_subMat_rows)
open RationalLocalOptimalCarry (integralRect_transpose)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalModuleLength (pPow subst_pPow pInvPow subst_pInvPow pPow_props pInvPow_props
  scaleMat_pInvPow_pPow scaleMat_pPow_pInvPow natVal_eq_value
  integral_mul_pInvPow_of_atLeast
  peDivRect subst_peDivRect peDivRect_congr_matEq peDivRect_matAdd peDivRect_matSub
  peDivRect_matMul_left peDivRect_matMul_right peDivRect_scale_pPow peDivRect_at
  peDivRect_intro_atLeast peDivRect_zeroMat
  isModLattice subst_isModLattice isModLattice_id modLen subst_modLen modLen_add_det_val
  toZ_modLen modLen_congr_matEq
  subModLattice subst_subModLattice subModLattice_of_factor subModLattice_factor
  subModLattice_refl subModLattice_trans subModLattice_congr_matEq
  subModLattice_of_scale_id subModLattice_to_id modLen_le_of_subModLattice
  spanModLattice subst_spanModLattice isModLattice_spanModLattice spanModLattice_contains_rows
  spanModLattice_universal
  kerLattice subst_kerLattice kerLattice_integral subModLattice_kerLattice
  kerLattice_annihilates kerLattice_universal isModLattice_kerLattice kerLattice_mono)
open RationalLocalExceptional (natVal subst_natVal)
open RationalLocalTiltingDescent (integralRect_matSub subModLattice_rev_of_modLen_eq)
open RationalLocalDuality (peDivRect_modLen_eq kerLattice_transpose_eq_dual_span
  modLen_ker_le_det_val modLen_ker_right_le_det_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 0: Local Helpers, Selection Matrices, Cauchy–Binet Floor, and Bounded Minor Search -/

private theorem subst_one {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem subst_pw {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    Syn.subst σ (pw a b) = pw (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [pw, subst_ap2]

private theorem pw_congr {a a' b b' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') : Γ ⊢[PRAAx] pw a b ≐ pw a' b' := by
  ipra_congr (pw (var 0) (var 1) : PTm 2) with [ha, hb] using [subst_pw]

private theorem lt_succ_self (a : PTm n) : Γ ⊢[PRAAx] lt a (succ a) :=
  Order.lt_succ_of_le (le_refl a)

private theorem le_of_eq_ipra {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl a) h (le_refl a)

private theorem all_shift_var0 {P : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] .all P) :
    Γ.map Fm.shift ⊢[PRAAx] P := by
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      .all (P.subst (Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))))) := by
    simpa only [Fm.shift, Syn.shift, Fm.subst_all] using h.shift
  have ha : Γ.map Fm.shift ⊢[PRAAx] P.subst (fun i => Syn.subst (Syn.inst (var 0))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) := by
    simpa only [Syn.inst_zero, Fm.subst_subst] using hs.allE (var 0)
  have hid : (fun i : Fin (n + 1) => Syn.subst (Syn.inst (var 0))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      (var : Fin (n + 1) → PTm (n + 1)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [Syn.inst, Syn.up]
  simpa only [hid, Fm.subst_id] using ha

private theorem all_shift2_var0 {P : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] .all P) :
    Γ.map (Fm.shift ∘ Fm.shift) ⊢[PRAAx]
      P.subst (Fin.cons (var 0) (fun j : Fin n => var j.succ.succ)) := by
  have hs : Γ.map (Fm.shift ∘ Fm.shift) ⊢[PRAAx]
      .all ((P.subst (Syn.up (fun i : Fin n => (var i.succ : PTm (n + 1))))).subst
        (Syn.up (fun i : Fin (n + 1) => (var i.succ : PTm (n + 1 + 1))))) := by
    have h2 := h.shift.shift
    rw [List.map_map] at h2
    simpa only [Fm.shift, Syn.shift, Fm.subst_all] using h2
  have ha := hs.allE (var 0)
  have hid : (fun i : Fin (n + 1) =>
      Syn.subst (fun j : Fin (n + 1 + 1) =>
        Syn.subst (Syn.inst (var 0)) (Syn.up (fun k : Fin (n + 1) => (var k.succ : PTm (n + 1 + 1))) j))
        (Syn.up (fun k : Fin n => (var k.succ : PTm (n + 1))) i)) =
      Fin.cons (var 0) (fun j : Fin n => var j.succ.succ) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [Syn.inst, Syn.up]
  rw [Fm.subst_subst, Fm.subst_subst] at ha
  simpa only [hid] using ha

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem zt_eq_ofNat_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) := by
  refine ZT.derive ?_
  have e := natEq h
  simp only [ZT.toZ_ofNat]
  rw [e]

private theorem zle_ofNat_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b) :=
  le_congr (add_zero a).eqSymm (add_zero b).eqSymm h

private theorem le_of_zle_ofNat {a b : PTm n} (h : Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (add_zero a) (add_zero b) h

private theorem eq_of_zt_ofNat {a b : PTm n}
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b)) : Γ ⊢[PRAAx] a ≐ b :=
  le_antisymm
    (le_of_zle_ofNat (zle_congr (zt_eq_symm h) (zt_eq_refl (ZT.ofNat b)) (zle_refl _)))
    (le_of_zle_ofNat (zle_congr h (zt_eq_refl (ZT.ofNat a)) (zle_refl _)))

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  le_add_right a b

private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  le_add_left a b

private theorem digit_congr {b b' w w' j j' : PTm n}
    (hb : Γ ⊢[PRAAx] b ≐ b') (hw : Γ ⊢[PRAAx] w ≐ w') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] digit b w j ≐ digit b' w' j' := by
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [hb, hw, hj] using [subst_digit]

private theorem determinant_congr {A A' m m' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] determinant A m ≐ determinant A' m' := by
  ipra_congr (determinant (var 0) (var 1) : PTm 2) with [hA, hm] using [subst_determinant]

private theorem nonzero_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (ha : Γ ⊢[PRAAx] nonzero a) :
    Γ ⊢[PRAAx] nonzero b :=
  nonzero_of_rationalEq ha (rationalEq_of_eq h.eqSymm)

private theorem det_val_split_mul {p P A B m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq P (matMul A B m m m) m m)
    (hP : Γ ⊢[PRAAx] nonzero (determinant P m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ nonzero (determinant B m) ⋏
      ZT.eq (value p (determinant P m)) (value p (determinant A m) + value p (determinant B m)) := by
  have hdet := rationalEq_trans (determinant_congr_matEq P (matMul A B m m m) m heq)
    (determinant_matMul A B m)
  have hnzProd := nonzero_of_rationalEq hP (rationalEq_symm hdet)
  have hnzParts := (nonzero_multiply_iff (determinant A m) (determinant B m)).iffMp hnzProd
  have hvm := value_multiply p (determinant A m) (determinant B m) hp hnzParts.andE₁ hnzParts.andE₂
  have hvc := congr_value p (determinant P m) _ hp hvm.andE₁ hdet
  exact .andI hnzParts.andE₁ (.andI hnzParts.andE₂ (ZT.derive ((ZT.toZ_eq hvc.andE₂).trans (ZT.toZ_eq hvm.andE₂))))

private theorem atLeast_of_rationalEq {p x y : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] rationalEq x y) (hy : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k x := by
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have hc := congr_value p y x hp.wk Prf.hyp0 (rationalEq_symm heq.wk)
  have hyv := Prf.impE hy.wk hc.andE₁
  exact zle_congr (zt_eq_refl k) hc.andE₂ hyv

private theorem determinant_zero_eq_one (A : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant A zero) scalarOne := by
  refine rationalEq_trans (determinant_congr_matEq A (identityMat zero) zero (matEq_intro _ _ _ _ ?_))
    (determinant_identityMat zero)
  let Δ := lt (var 0) (Syn.shift (Syn.shift zero)) ::
    lt (var 1) (Syn.shift (Syn.shift zero)) :: Γ.map (Fm.shift ∘ Fm.shift)
  exact .botE _ (lt_zero_absurd _ (by simpa only [Δ, Syn.shift, PTm.subst_zero] using (Prf.hyp1 : Δ ⊢[PRAAx] _)))

private theorem det_val_le_of_subModLattice {p B₁ B₂ r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hSub : Γ ⊢[PRAAx] subModLattice p B₁ B₂ r)
    (hB₁Int : Γ ⊢[PRAAx] integralRect p B₁ r r)
    (hB₂Int : Γ ⊢[PRAAx] integralRect p B₂ r r)
    (hB₁Nz : Γ ⊢[PRAAx] nonzero (determinant B₁ r))
    (hB₂Nz : Γ ⊢[PRAAx] nonzero (determinant B₂ r)) :
    Γ ⊢[PRAAx] zle (value p (determinant B₂ r)) (value p (determinant B₁ r)) ⋏
      le (natVal p (determinant B₂ r)) (natVal p (determinant B₁ r)) := by
  have hFac := subModLattice_factor (B₁ := B₁) hp hB₂Int hB₂Nz
  have hSplit := det_val_split_mul hp hFac hB₁Nz
  have hXNonneg := integral_nonnegative p (matMul B₁ (localSmithInv p B₂ r) r r r) r hp
    (integralMatrix_of_integralRect hSub)
  have hZeroEq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant B₂ r))
      (value p (determinant B₂ r)) := by
    refine ZT.derive ?_
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add]
  have hZ : Γ ⊢[PRAAx] zle (value p (determinant B₂ r)) (value p (determinant B₁ r)) :=
    zle_congr hZeroEq (zt_eq_symm hSplit.andE₂.andE₂) (zle_add hXNonneg (zle_refl _))
  have hD₁ := determinant_integral p B₁ r hp (integralMatrix_of_integralRect hB₁Int)
  have hD₂ := determinant_integral p B₂ r hp (integralMatrix_of_integralRect hB₂Int)
  have hv₁ := natVal_eq_value p (determinant B₁ r) hp hD₁ hB₁Nz
  have hv₂ := natVal_eq_value p (determinant B₂ r) hp hD₂ hB₂Nz
  exact .andI hZ (le_of_zle_ofNat (zle_congr (zt_eq_symm hv₂) (zt_eq_symm hv₁) hZ))

/-! ### Digit bounds and rational row/column selection matrices -/

/-- Any digit in base `b ≥ 1` lies strictly below `b`. -/
theorem digit_lt_of_one_le (b w j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lt (digit b w j) b :=
  Prf.andE₂ (div_mod_at (x := quo w (pw b j)) (Common.pos_of_one_le hb))

private def colSelectBody : PTm 3 :=
  cell (fstT (var 2)) (var 0) (digit (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 1))

/-- Rational `r × r` matrix selecting the columns indexed by the digits of `w` in base `b`
from an `r × b` rational matrix `A`. -/
def colSelectMat (A b r w : PTm n) : PTm n :=
  table colSelectBody r r (pairT A (pairT b w))

ipra_subst colSelectMat [subst_table, subst_pairT]

theorem colSelectMat_at (A b r w i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (colSelectMat A b r w) i j ≐ cell A i (digit b w j) := by
  refine (table_lookup colSelectBody r r (pairT A (pairT b w)) i j hi hj).eqTrans ?_
  simp only [colSelectBody, inst3, subst_cell, subst_digit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact cell_congr (fst_pair _ _) (.eqRefl i)
    (digit_congr (snd_pair _ _).fstE (snd_pair _ _).sndE (.eqRefl j))

theorem integralRect_colSelectMat (p A b r w : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hA : Γ ⊢[PRAAx] integralRect p A r b) :
    Γ ⊢[PRAAx] integralRect p (colSelectMat A b r w) r r := by
  refine integralRect_intro p (colSelectMat A b r w) r r ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let b₂ := Syn.shift (Syn.shift b)
  let r₂ := Syn.shift (Syn.shift r)
  let w₂ := Syn.shift (Syn.shift w)
  let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ r₂ b₂ := by
    simpa only [Δ, p₂, A₂, r₂, b₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hb₂ : Δ ⊢[PRAAx] le one b₂ := by
    simpa only [Δ, b₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, subst_one,
      Syn.shift] using hb.shift.shift.wk.wk
  have hdig : Δ ⊢[PRAAx] lt (digit b₂ w₂ (var 0)) b₂ := digit_lt_of_one_le b₂ w₂ (var 0) hb₂
  have hCell := integralRect_at hA₂ Prf.hyp1 hdig
  have hEq : Δ ⊢[PRAAx] _ := colSelectMat_at A₂ b₂ r₂ w₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hRes := integral_congr (.eqRefl p₂) hEq.eqSymm hCell
  simpa only [Δ, p₂, A₂, b₂, r₂, w₂, Syn.shift, subst_colSelectMat] using hRes

private def rowSelectBody : PTm 3 :=
  cell (fstT (var 2)) (digit (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0)) (var 1)

/-- Rational `M × N` matrix selecting the rows indexed by the digits of `w` in base `b`
from a `b × N` rational matrix `B`. -/
def rowSelectRect (B b M N w : PTm n) : PTm n :=
  table rowSelectBody M N (pairT B (pairT b w))

/-- Square `r × r` row-selection minor of a `b × r` rational matrix `B`. -/
abbrev rowSelectMat (B b r w : PTm n) : PTm n :=
  rowSelectRect B b r r w

ipra_subst rowSelectRect [subst_table, subst_pairT]

theorem rowSelectRect_at (B b M N w i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rowSelectRect B b M N w) i j ≐ cell B (digit b w i) j := by
  refine (table_lookup rowSelectBody M N (pairT B (pairT b w)) i j hi hj).eqTrans ?_
  simp only [rowSelectBody, inst3, subst_cell, subst_digit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  exact cell_congr (fst_pair _ _)
    (digit_congr (snd_pair _ _).fstE (snd_pair _ _).sndE (.eqRefl i)) (.eqRefl j)

theorem rowSelectMat_at (B b r w i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rowSelectMat B b r w) i j ≐ cell B (digit b w i) j :=
  rowSelectRect_at B b r r w i j hi hj

theorem integralRect_rowSelectRect (p B b M N w : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hB : Γ ⊢[PRAAx] integralRect p B b N) :
    Γ ⊢[PRAAx] integralRect p (rowSelectRect B b M N w) M N := by
  refine integralRect_intro p (rowSelectRect B b M N w) M N ?_
  let p₂ := Syn.shift (Syn.shift p)
  let B₂ := Syn.shift (Syn.shift B)
  let b₂ := Syn.shift (Syn.shift b)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let w₂ := Syn.shift (Syn.shift w)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hB₂ : Δ ⊢[PRAAx] integralRect p₂ B₂ b₂ N₂ := by
    simpa only [Δ, p₂, B₂, b₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hB.shift.shift.wk.wk
  have hb₂ : Δ ⊢[PRAAx] le one b₂ := by
    simpa only [Δ, b₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, subst_one,
      Syn.shift] using hb.shift.shift.wk.wk
  have hdig : Δ ⊢[PRAAx] lt (digit b₂ w₂ (var 1)) b₂ := digit_lt_of_one_le b₂ w₂ (var 1) hb₂
  have hCell := integralRect_at hB₂ hdig Prf.hyp0
  have hEq : Δ ⊢[PRAAx] _ := rowSelectRect_at B₂ b₂ M₂ N₂ w₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hRes := integral_congr (.eqRefl p₂) hEq.eqSymm hCell
  simpa only [Δ, p₂, B₂, b₂, M₂, N₂, w₂, Syn.shift, subst_rowSelectRect] using hRes

theorem integralRect_rowSelectMat (p B b r w : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hB : Γ ⊢[PRAAx] integralRect p B b r) :
    Γ ⊢[PRAAx] integralRect p (rowSelectMat B b r w) r r :=
  integralRect_rowSelectRect p B b r r w hb hB

theorem rowSelectRect_congr_matEq {B₁ B₂ b M N w : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hEq : Γ ⊢[PRAAx] matEq B₁ B₂ b N) :
    Γ ⊢[PRAAx] matEq (rowSelectRect B₁ b M N w) (rowSelectRect B₂ b M N w) M N := by
  refine matEq_intro _ _ _ _ ?_
  let B₁' := Syn.shift (Syn.shift B₁)
  let B₂' := Syn.shift (Syn.shift B₂)
  let b₂ := Syn.shift (Syn.shift b)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let w₂ := Syn.shift (Syn.shift w)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hEq₂ : Δ ⊢[PRAAx] matEq B₁' B₂' b₂ N₂ := by
    simpa only [Δ, B₁', B₂', b₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
      Syn.shift] using hEq.shift.shift.wk.wk
  have hb₂ : Δ ⊢[PRAAx] le one b₂ := by
    simpa only [Δ, b₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, subst_one,
      Syn.shift] using hb.shift.shift.wk.wk
  have hdig : Δ ⊢[PRAAx] lt (digit b₂ w₂ (var 1)) b₂ := digit_lt_of_one_le b₂ w₂ (var 1) hb₂
  have hc := matEq_at hEq₂ hdig Prf.hyp0
  have hl : Δ ⊢[PRAAx] _ := rationalEq_of_eq (rowSelectRect_at B₁' b₂ M₂ N₂ w₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
  have hr : Δ ⊢[PRAAx] _ := rationalEq_of_eq (rowSelectRect_at B₂' b₂ M₂ N₂ w₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
  have hRes := rationalEq_trans hl (rationalEq_trans hc hr)
  simpa only [Δ, B₁', B₂', b₂, M₂, N₂, w₂, Syn.shift, subst_rowSelectRect] using hRes

theorem matMul_rowSelectRect_left (B C b M K N w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] matEq (rowSelectRect (matMul B C b K N) b M N w)
      (matMul (rowSelectRect B b M K w) C M K N) M N := by
  refine matEq_intro _ _ _ _ ?_
  let B₂ := Syn.shift (Syn.shift B)
  let C₂ := Syn.shift (Syn.shift C)
  let b₂ := Syn.shift (Syn.shift b)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let N₂ := Syn.shift (Syn.shift N)
  let w₂ := Syn.shift (Syn.shift w)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hb₂ : Δ ⊢[PRAAx] le one b₂ := by
    simpa only [Δ, b₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, subst_one,
      Syn.shift] using hb.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := Prf.hyp0
  let row := digit b₂ w₂ (var 1)
  have hrow : Δ ⊢[PRAAx] lt row b₂ := digit_lt_of_one_le b₂ w₂ (var 1) hb₂
  have hLHS : Δ ⊢[PRAAx]
      embed (cell (rowSelectRect (matMul B₂ C₂ b₂ K₂ N₂) b₂ M₂ N₂ w₂) (var 1) (var 0)) ≐
      scalarDot (matrix B₂ b₂ K₂) (matrix C₂ K₂ N₂) K₂ row (var 0) :=
    (embed_congr (rowSelectRect_at (matMul B₂ C₂ b₂ K₂ N₂) b₂ M₂ N₂ w₂ (var 1) (var 0) hi hj)).eqTrans
      (matMul_cell_embedding B₂ C₂ b₂ K₂ N₂ row (var 0) hrow hj)
  have hRHS : Δ ⊢[PRAAx]
      embed (cell (matMul (rowSelectRect B₂ b₂ M₂ K₂ w₂) C₂ M₂ K₂ N₂) (var 1) (var 0)) ≐
      scalarDot (matrix (rowSelectRect B₂ b₂ M₂ K₂ w₂) M₂ K₂) (matrix C₂ K₂ N₂) K₂ (var 1) (var 0) :=
    matMul_cell_embedding (rowSelectRect B₂ b₂ M₂ K₂ w₂) C₂ M₂ K₂ N₂ (var 1) (var 0) hi hj
  have hDot : Δ ⊢[PRAAx]
      scalarDot (matrix (rowSelectRect B₂ b₂ M₂ K₂ w₂) M₂ K₂) (matrix C₂ K₂ N₂) K₂ (var 1) (var 0) ≐
      scalarDot (matrix B₂ b₂ K₂) (matrix C₂ K₂ N₂) K₂ row (var 0) := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody K₂
      (scalarData (matrix (rowSelectRect B₂ b₂ M₂ K₂ w₂) M₂ K₂) (matrix C₂ K₂ N₂) (var 1) (var 0))
      (scalarData (matrix B₂ b₂ K₂) (matrix C₂ K₂ N₂) row (var 0)) ?_
    refine .allI (.impI ?_)
    let Δ' := lt (var 0) (Syn.shift K₂) :: Δ.map Fm.shift
    let B₃ := Syn.shift B₂
    let C₃ := Syn.shift C₂
    let b₃ := Syn.shift b₂
    let M₃ := Syn.shift M₂
    let K₃ := Syn.shift K₂
    let w₃ := Syn.shift w₂
    let i₃ : PTm (n + 1 + 1 + 1) := var 2
    let j₃ : PTm (n + 1 + 1 + 1) := var 1
    let k₃ : PTm (n + 1 + 1 + 1) := var 0
    have hk : Δ' ⊢[PRAAx] lt k₃ K₃ := Prf.hyp0
    have hi' : Δ' ⊢[PRAAx] lt i₃ M₃ := by
      simpa only [M₃, i₃, Fm.shift, subst_lt, Syn.shift, Syn.subst_var,
        Fin.succ_one_eq_two] using hi.shift.wk
    have hrow' : Δ' ⊢[PRAAx] lt (digit b₃ w₃ i₃) b₃ := by
      simpa only [b₃, w₃, i₃, row, Fm.shift, subst_lt, subst_digit, Syn.shift, Syn.subst_var,
        Fin.succ_one_eq_two] using hrow.shift.wk
    have hCellEq : Δ' ⊢[PRAAx]
        cell (matrix (rowSelectRect B₃ b₃ M₃ K₃ w₃) M₃ K₃) i₃ k₃ ≐
        cell (matrix B₃ b₃ K₃) (digit b₃ w₃ i₃) k₃ :=
      (matrix_lookup (rowSelectRect B₃ b₃ M₃ K₃ w₃) M₃ K₃ i₃ k₃ hi' hk).eqTrans
        ((embed_congr (rowSelectRect_at B₃ b₃ M₃ K₃ w₃ i₃ k₃ hi' hk)).eqTrans
          (matrix_lookup B₃ b₃ K₃ (digit b₃ w₃ i₃) k₃ hrow' hk).eqSymm)
    have hB1 := scalar_body_at (Γ := Δ') (matrix (rowSelectRect B₃ b₃ M₃ K₃ w₃) M₃ K₃)
      (matrix C₃ K₃ (Syn.shift N₂)) i₃ j₃ k₃
    have hB2 := scalar_body_at (Γ := Δ') (matrix B₃ b₃ K₃)
      (matrix C₃ K₃ (Syn.shift N₂)) (digit b₃ w₃ i₃) j₃ k₃
    have hRes := hB1.eqTrans ((qmul_congr hCellEq (.eqRefl _)).eqTrans hB2.eqSymm)
    simpa only [Δ', B₃, C₃, b₃, M₃, K₃, w₃, i₃, j₃, k₃, row, Syn.shift, subst_scalarData,
      subst_matrix, subst_rowSelectRect, subst_digit, Syn.subst_var,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using hRes
  have hEmb := hLHS.eqTrans (hDot.eqSymm.eqTrans hRHS.eqSymm)
  have hRes := (embed_eq_iff _ _).iffMp hEmb
  simpa only [Δ, B₂, C₂, b₂, M₂, K₂, N₂, w₂, Syn.shift, subst_rowSelectRect, subst_matMul] using hRes

/-! ### Cauchy–Binet embedding and valuation floor for rational rectangular products -/

theorem scalarDet_selectedColumns_eq (A b r w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarDet (selectedColumns (matrix A r b) b r w) r ≐
      embed (determinant (colSelectMat A b r w) r) := by
  have hCells : Γ ⊢[PRAAx]
      scalarCellsEqual (selectedColumns (matrix A r b) b r w) (matrix (colSelectMat A b r w) r r) r := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] with [hb' := hb]
      using [subst_selectedColumns, subst_matrix, subst_colSelectMat, subst_cell, subst_valueEqual]
    let A₂ := Syn.shift (Syn.shift A)
    let b₂ := Syn.shift (Syn.shift b)
    let r₂ := Syn.shift (Syn.shift r)
    let w₂ := Syn.shift (Syn.shift w)
    have hdig : _ ⊢[PRAAx] lt (digit b₂ w₂ (var 0)) b₂ := digit_lt_of_one_le b₂ w₂ (var 0) hb'
    have hCode : _ ⊢[PRAAx]
        cell (selectedColumns (matrix A₂ r₂ b₂) b₂ r₂ w₂) (var 1) (var 0) ≐
        cell (matrix (colSelectMat A₂ b₂ r₂ w₂) r₂ r₂) (var 1) (var 0) :=
      (selected_columns_lookup (matrix A₂ r₂ b₂) b₂ r₂ w₂ (var 1) (var 0) hi hj).eqTrans
        ((matrix_lookup A₂ r₂ b₂ (var 1) (digit b₂ w₂ (var 0)) hi hdig).eqTrans
          ((embed_congr (colSelectMat_at A₂ b₂ r₂ w₂ (var 1) (var 0) hi hj).eqSymm).eqTrans
            (matrix_lookup (colSelectMat A₂ b₂ r₂ w₂) r₂ r₂ (var 1) (var 0) hi hj).eqSymm))
    exact value_equal_of_code hCode
  exact (scalar_det_congr _ _ r hCells).eqTrans (determinant_embedding (colSelectMat A b r w) r).eqSymm

theorem scalarDet_rowMinor_eq (B b r w : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarDet (rowMinor (matrix B b r) (digitRows b r w) r) r ≐
      embed (determinant (rowSelectMat B b r w) r) := by
  have hCells : Γ ⊢[PRAAx]
      scalarCellsEqual (rowMinor (matrix B b r) (digitRows b r w) r)
        (matrix (rowSelectMat B b r w) r r) r := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj] with [hb' := hb]
      using [subst_rowMinor, subst_matrix, subst_digitRows, subst_rowSelectRect, subst_cell, subst_valueEqual]
    let B₂ := Syn.shift (Syn.shift B)
    let b₂ := Syn.shift (Syn.shift b)
    let r₂ := Syn.shift (Syn.shift r)
    let w₂ := Syn.shift (Syn.shift w)
    let Δcell := lt (var 0) (Syn.shift (Syn.shift r)) ::
      lt (var 1) (Syn.shift (Syn.shift r)) :: Γ.map (Fm.shift ∘ Fm.shift)
    have hdig : Δcell ⊢[PRAAx] lt (digit b₂ w₂ (var 1)) b₂ := digit_lt_of_one_le b₂ w₂ (var 1) hb'
    have h1 := row_minor_at (matrix B₂ b₂ r₂) (digitRows b₂ r₂ w₂) hi hj
    have h2 : Δcell ⊢[PRAAx]
        GaussianTranslatedNonconstant.recode (cell (matrix B₂ b₂ r₂) (entry (digitRows b₂ r₂ w₂) (var 1)) (var 0)) ≐
        GaussianTranslatedNonconstant.recode (embed (cell B₂ (digit b₂ w₂ (var 1)) (var 0))) :=
      GaussianTranslatedNonconstant.recode_congr
        ((cell_congr (.eqRefl _) (digit_rows_at b₂ w₂ hi) (.eqRefl _)).eqTrans
          (matrix_lookup B₂ b₂ r₂ (digit b₂ w₂ (var 1)) (var 0) hdig hj))
    have h3 : Δcell ⊢[PRAAx] _ :=
      GaussianTranslatedNonconstant.recode_eq _ (embed_canonical (cell B₂ (digit b₂ w₂ (var 1)) (var 0)))
    have h4 := embed_congr (rowSelectMat_at B₂ b₂ r₂ w₂ (var 1) (var 0) hi hj).eqSymm
    have h5 := (matrix_lookup (rowSelectMat B₂ b₂ r₂ w₂) r₂ r₂ (var 1) (var 0) hi hj).eqSymm
    exact value_equal_of_code (h1.eqTrans (h2.eqTrans (h3.eqTrans (h4.eqTrans h5))))
  exact (scalar_det_congr _ _ r hCells).eqTrans (determinant_embedding (rowSelectMat B b r w) r).eqSymm

theorem scalarDet_rectangularProduct_eq (A B b r : PTm n) :
    Γ ⊢[PRAAx] scalarDet (rectangularProduct (matrix A r b) (matrix B b r) b r) r ≐
      embed (determinant (matMul A B r b r) r) := by
  have hCells : Γ ⊢[PRAAx]
      scalarCellsEqual (rectangularProduct (matrix A r b) (matrix B b r) b r)
        (matrix (matMul A B r b r) r r) r := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi, hj]
      using [subst_rectangularProduct, subst_matrix, subst_matMul, subst_cell, subst_valueEqual]
    let A₂ := Syn.shift (Syn.shift A)
    let B₂ := Syn.shift (Syn.shift B)
    let b₂ := Syn.shift (Syn.shift b)
    let r₂ := Syn.shift (Syn.shift r)
    have hCode : _ ⊢[PRAAx]
        cell (rectangularProduct (matrix A₂ r₂ b₂) (matrix B₂ b₂ r₂) b₂ r₂) (var 1) (var 0) ≐
        cell (matrix (matMul A₂ B₂ r₂ b₂ r₂) r₂ r₂) (var 1) (var 0) :=
      (rectangular_product_lookup (matrix A₂ r₂ b₂) (matrix B₂ b₂ r₂) b₂ r₂ (var 1) (var 0) hi hj).eqTrans
        ((matMul_cell_embedding A₂ B₂ r₂ b₂ r₂ (var 1) (var 0) hi hj).eqSymm.eqTrans
          (matrix_lookup (matMul A₂ B₂ r₂ b₂ r₂) r₂ r₂ (var 1) (var 0) hi hj).eqSymm)
    exact value_equal_of_code hCode
  exact (scalar_det_congr _ _ r hCells).eqTrans (determinant_embedding (matMul A B r b r) r).eqSymm

theorem determinant_matMul_cauchy_binet_real (A B b r : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul A B r b r) r)
      (RationalFiniteSum.sum (realBody groupedBody) (pw b r)
        (orderedData (matrix A r b) (matrix B b r) b r)) := by
  let gLHS := embed (determinant (matMul A B r b r) r)
  let gRHS := groupedSum (matrix A r b) (matrix B b r) b r
  have hgEq : Γ ⊢[PRAAx] gLHS ≐ gRHS :=
    (scalarDet_rectangularProduct_eq A B b r).eqSymm.eqTrans
      (rectangular_cauchy_binet_all (matrix A r b) (matrix B b r) b r)
  have hfLHS : Γ ⊢[PRAAx] fstT gLHS ≐ RationalArithmetic.recode (determinant (matMul A B r b r) r) :=
    fst_pair _ _
  have hfRHS : Γ ⊢[PRAAx] fstT gRHS ≐ RationalFiniteSum.sum (realBody groupedBody) (pw b r)
      (orderedData (matrix A r b) (matrix B b r) b r) :=
    real_sum groupedBody (pw b r) (orderedData (matrix A r b) (matrix B b r) b r)
  have hRecEq := rationalEq_of_eq (hfLHS.eqSymm.eqTrans ((congrFst hgEq).eqTrans hfRHS))
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode _)) hRecEq

/-- Rectangular Cauchy–Binet valuation floor: if `A` (`r × b`) is `p`-integral and every
increasing `r × r` row-selection minor of `B` (`b × r`) has `p`-adic valuation at least `k`,
then `det (A · B)` has `p`-adic valuation at least `k`. -/
theorem atLeast_det_matMul_of_rowMinors (p A B b r : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A r b)
    (hMinors : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pw b r)) ⟶
      increasingWordBit (Syn.shift b) (Syn.shift r) (var 0) ≐ one ⟶
      atLeast (Syn.shift p) ⟨Syn.shift k.pos, Syn.shift k.neg⟩
        (determinant (rowSelectMat (Syn.shift B) (Syn.shift b) (Syn.shift r) (var 0)) (Syn.shift r)))) :
    Γ ⊢[PRAAx] atLeast p k (determinant (matMul A B r b r) r) := by
  refine .orE (zero_or_succ b) ?_ ?_
  · let Δb := (b ≐ zero) :: Γ
    have hb0 : Δb ⊢[PRAAx] b ≐ zero := Prf.hyp0
    refine .orE (zero_or_succ r) ?_ ?_
    · let Δ0 := (r ≐ zero) :: Δb
      have hr0 : Δ0 ⊢[PRAAx] r ≐ zero := Prf.hyp0
      have hpwEq : Δ0 ⊢[PRAAx] pw b r ≐ one :=
        (pw_congr hb0.wk hr0).eqTrans (pw_zero zero)
      have hpwLt : Δ0 ⊢[PRAAx] lt zero (pw b r) :=
        lt_congr (.eqRefl zero) hpwEq.eqSymm (lt_succ_self zero)
      have hIncRows : Δ0 ⊢[PRAAx] increasingRows (digitRows b r zero) r := by
        refine .allI (.impI ?_)
        have hr0' : (lt (var 0) (Syn.shift r) :: Δ0.map Fm.shift) ⊢[PRAAx] Syn.shift r ≐ zero := by
          simpa only [Fm.shift, Fm.subst_eq, PTm.subst_zero, Syn.shift] using hr0.shift.wk
        exact .botE _ (lt_zero_absurd _ (lt_congr (.eqRefl _) hr0' Prf.hyp0))
      have hInc1 : Δ0 ⊢[PRAAx] increasingWordBit b r zero ≐ one :=
        (increasing_word_bit_reflection b r zero).iffMpr hIncRows
      have hInst : Δ0 ⊢[PRAAx] lt zero (pw b r) ⟶
          increasingWordBit b r zero ≐ one ⟶
          atLeast p k (determinant (rowSelectMat B b r zero) r) := by
        have hAll := (hMinors.wk.wk : Δ0 ⊢[PRAAx] _).allE (zero : PTm n)
        simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_atLeast, subst_determinant,
          rowSelectMat, subst_rowSelectRect, subst_increasingWordBit, subst_pw, subst_one, ZT.subst,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using hAll
      have hMinor0 := Prf.impE (Prf.impE hInst hpwLt) hInc1
      have hD1 := rationalEq_trans
        (rationalEq_of_eq (determinant_congr (.eqRefl _) hr0))
        (determinant_zero_eq_one (matMul A B r b r))
      have hD2 := rationalEq_trans
        (rationalEq_of_eq (determinant_congr (.eqRefl _) hr0))
        (determinant_zero_eq_one (rowSelectMat B b r zero))
      exact floor_of_equal p _ _ k hp.wk.wk (rationalEq_trans hD1 (rationalEq_symm hD2)) hMinor0
    · let Δs := (r ≐ succ (pred r)) :: Δb
      have hpw0 : Δs ⊢[PRAAx] pw b r ≐ zero :=
        (pw_congr hb0.wk Prf.hyp0).eqTrans ((pw_succ zero (pred r)).eqTrans (mul_zero _))
      have hSum0 : Δs ⊢[PRAAx] RationalFiniteSum.sum (realBody groupedBody) (pw b r)
          (orderedData (matrix A r b) (matrix B b r) b r) ≐ scalarZero :=
        (sum_congr (realBody groupedBody) hpw0 (.eqRefl _)).eqTrans
          (rational_sum_zero (realBody groupedBody) _)
      have hDet0 := rationalEq_trans (determinant_matMul_cauchy_binet_real A B b r) (rationalEq_of_eq hSum0)
      exact atLeast_of_rationalEq_zero p _ k hDet0
  · let Δ1 := (b ≐ succ (pred b)) :: Γ
    have hb : Δ1 ⊢[PRAAx] le one b :=
      le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred b))
    refine floor_of_equal p _ _ k hp.wk (determinant_matMul_cauchy_binet_real A B b r) ?_
    refine sum_floor (realBody groupedBody) p (pw b r)
      (orderedData (matrix A r b) (matrix B b r) b r) k hp.wk (.allI (.impI ?_))
    let p₁ := Syn.shift p
    let A₁ := Syn.shift A
    let B₁ := Syn.shift B
    let b₁ := Syn.shift b
    let r₁ := Syn.shift r
    let k₁ : ZT (n + 1) := ⟨Syn.shift k.pos, Syn.shift k.neg⟩
    let s : PTm (n + 1) := var 0
    let Δ := lt s (Syn.shift (pw b r)) :: Δ1.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, Δ1, p₁, Fm.shift, subst_prime, Syn.shift] using hp.wk.shift.wk
    have hb₁ : Δ ⊢[PRAAx] le one b₁ := by
      simpa only [Δ, b₁, Fm.shift, subst_le, subst_one, Syn.shift] using hb.shift.wk
    have hA₁ : Δ ⊢[PRAAx] integralRect p₁ A₁ r₁ b₁ := by
      simpa only [Δ, Δ1, p₁, A₁, r₁, b₁, Fm.shift, subst_integralRect, Syn.shift] using hA.wk.shift.wk
    have hTermEq : Δ ⊢[PRAAx] inst2 (realBody groupedBody) s
        (orderedData (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁) ≐
        fstT (inst2 groupedBody s (orderedData (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁)) := by
      simp only [realBody, inst2, subst_fstT]
      exact .eqRefl _
    have hShiftedData : orderedData (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁ =
        Syn.shift (orderedData (matrix A r b) (matrix B b r) b r) := by
      simp only [Syn.shift, subst_orderedData, subst_matrix, A₁, B₁, b₁, r₁]
    rw [← hShiftedData]
    refine .orE (increasing_rows_bit_cases (digitRows b₁ r₁ s) r₁) ?_ ?_
    · have hSkip : ((increasingWordBit b₁ r₁ s ≐ zero) :: Δ) ⊢[PRAAx] _ :=
        grouped_body_skipped (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁ s Prf.hyp0
      have hZero := (hTermEq.wk.eqTrans ((congrFst hSkip).eqTrans real_zero))
      exact atLeast_of_rationalEq_zero p₁ _ k₁ (rationalEq_of_eq hZero)
    · let Δone := (increasingWordBit b₁ r₁ s ≐ one) :: Δ
      have hKept : Δone ⊢[PRAAx] _ :=
        grouped_body_kept (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁ s Prf.hyp0
      have hCol : Δone ⊢[PRAAx] _ :=
        scalarDet_selectedColumns_eq A₁ b₁ r₁ s hb₁.wk
      have hRow : Δone ⊢[PRAAx] _ :=
        scalarDet_rowMinor_eq B₁ b₁ r₁ s hb₁.wk
      let dCol := determinant (colSelectMat A₁ b₁ r₁ s) r₁
      let dRow := determinant (rowSelectMat B₁ b₁ r₁ s) r₁
      have hMul : Δone ⊢[PRAAx] inst2 groupedBody s
          (orderedData (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁) ≐
          embed (multiply dCol dRow) :=
        hKept.eqTrans ((qmul_congr hCol hRow).eqTrans (embed_multiply dCol dRow).eqSymm)
      have hFst : Δone ⊢[PRAAx] inst2 (realBody groupedBody) s
          (orderedData (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁) ≐
          RationalArithmetic.recode (multiply dCol dRow) :=
        hTermEq.wk.eqTrans ((congrFst hMul).eqTrans (fst_pair _ _))
      have hRatEq : Δone ⊢[PRAAx]
          rationalEq (inst2 (realBody groupedBody) s
            (orderedData (matrix A₁ r₁ b₁) (matrix B₁ b₁ r₁) b₁ r₁)) (multiply dCol dRow) :=
        rationalEq_trans (rationalEq_of_eq hFst) (rationalEq_recode _)
      have hColInt : Δone ⊢[PRAAx] integral p₁ dCol :=
        determinant_integral p₁ (colSelectMat A₁ b₁ r₁ s) r₁ hp₁.wk
          (integralMatrix_of_integralRect (integralRect_colSelectMat p₁ A₁ b₁ r₁ s hb₁.wk hA₁.wk))
      have hColAt := atLeast_zero_of_integral hp₁.wk hColInt
      have hLtPw : ((increasingWordBit b₁ r₁ s ≐ one) :: Δ) ⊢[PRAAx] lt s (Syn.shift (pw b r)) :=
        Prf.hyp1
      have hMinAll : ((increasingWordBit b₁ r₁ s ≐ one) :: Δ) ⊢[PRAAx]
          lt s (Syn.shift (pw b r)) ⟶
          increasingWordBit b₁ r₁ s ≐ one ⟶
          atLeast p₁ k₁ dRow :=
        (all_shift_var0 hMinors.wk).wk.wk
      have hRowAt : ((increasingWordBit b₁ r₁ s ≐ one) :: Δ) ⊢[PRAAx] atLeast p₁ k₁ dRow :=
        Prf.impE (Prf.impE hMinAll hLtPw) Prf.hyp0
      have hProdAt := atLeast_multiply hp₁.wk hColAt hRowAt
      have hZeroAdd : ((increasingWordBit b₁ r₁ s ≐ one) :: Δ) ⊢[PRAAx]
          k₁.eq (ZT.ofNat zero + k₁) := by
        refine ZT.derive ?_
        simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add]
      exact floor_of_equal p₁ _ _ k₁ hp₁.wk hRatEq (atLeast_congr_bound hZeroAdd hProdAt)

/-! ### Bounded least sharp minor search (`firstSharpMinor`) -/

/-- Boolean indicator `1` iff `a ≤ b`. -/
def isLeBit (a b : PTm n) : PTm n :=
  isLt a (succ b)

/-- Boolean indicator `1` iff `nonzero x`. -/
def isNzBit (x : PTm n) : PTm n :=
  isLt zero (zabs (numeratorOf x))

ipra_subst isLeBit [subst_isLt, ConciseIPRA.PTm.subst_succ]
ipra_subst isNzBit [subst_isLt, ConciseIPRA.PTm.subst_zero, subst_zabs, subst_numeratorOf]

theorem isLeBit_cases (a b : PTm n) : Γ ⊢[PRAAx] (isLeBit a b ≐ zero) ⋎ (isLeBit a b ≐ one) :=
  isLt_cases a (succ b)

theorem isLeBit_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] isLeBit a b ≐ one :=
  isLt_of_lt (Order.lt_succ_of_le h)

theorem isLeBit_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] isLeBit a b ≐ zero :=
  isLt_of_le h

theorem le_of_isLeBit_one {a b : PTm n} (h : Γ ⊢[PRAAx] isLeBit a b ≐ one) : Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  have hz := isLeBit_of_lt (Γ := lt b a :: Γ) Prf.hyp0
  exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ (h.wk.eqSymm.eqTrans hz))

theorem lt_of_isLeBit_zero {a b : PTm n} (h : Γ ⊢[PRAAx] isLeBit a b ≐ zero) : Γ ⊢[PRAAx] lt b a := by
  refine .orE (lt_or_le b a) Prf.hyp0 ?_
  have ho := isLeBit_of_le (Γ := le a b :: Γ) Prf.hyp0
  exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ (ho.eqSymm.eqTrans h.wk))

theorem isNzBit_cases (x : PTm n) : Γ ⊢[PRAAx] (isNzBit x ≐ zero) ⋎ (isNzBit x ≐ one) :=
  isLt_cases zero (zabs (numeratorOf x))

theorem isNzBit_of_nonzero {x : PTm n} (h : Γ ⊢[PRAAx] nonzero x) : Γ ⊢[PRAAx] isNzBit x ≐ one :=
  isLt_of_lt (lt_of_lt_of_le (lt_succ_self zero) h)

theorem nonzero_of_isNzBit_one {x : PTm n} (h : Γ ⊢[PRAAx] isNzBit x ≐ one) : Γ ⊢[PRAAx] nonzero x := by
  refine .orE (lt_or_le zero (zabs (numeratorOf x))) ?_ ?_
  · exact Common.one_le_of_pos (zero_or_succ _ |>.orE (.botE _ (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 Prf.hyp1))) Prf.hyp0)
  · have h0 := isLt_of_le (Γ := le (zabs (numeratorOf x)) zero :: Γ) Prf.hyp0
    exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ (h.wk.eqSymm.eqTrans h0))

theorem neg_nonzero_of_isNzBit_zero {x : PTm n} (h : Γ ⊢[PRAAx] isNzBit x ≐ zero) :
    Γ ⊢[PRAAx] neg (nonzero x) :=
  .impI (Foundations.BoundedReflection.one_ne_zero _ ((isNzBit_of_nonzero Prf.hyp0).eqSymm.eqTrans h.wk))

private def minorGoodBit (p B b r v s : PTm n) : PTm n :=
  increasingWordBit b r s *
    (isNzBit (determinant (rowSelectMat B b r s) r) *
      isLeBit (natVal p (determinant (rowSelectMat B b r s) r)) v)

private theorem subst_minorGoodBit {l : ℕ} (σ : Fin n → PTm l) (p B b r v s : PTm n) :
    Syn.subst σ (minorGoodBit p B b r v s) =
      minorGoodBit (Syn.subst σ p) (Syn.subst σ B) (Syn.subst σ b)
        (Syn.subst σ r) (Syn.subst σ v) (Syn.subst σ s) := by
  simp only [minorGoodBit, PTm.subst_mul, subst_increasingWordBit, subst_isNzBit,
    subst_isLeBit, subst_natVal, subst_determinant, subst_rowSelectRect]

private def minorGoodBody : PTm 2 :=
  minorGoodBit (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

/-- Constructive least increasing word `w < pw b r` whose row minor in `B` (`b × r`) has
nonzero determinant with `p`-adic valuation at most `v` (returning `pw b r` if none exists). -/
def firstSharpMinor (p B b r v : PTm n) : PTm n :=
  first minorGoodBody (pw b r) (pairT p (pairT B (pairT b (pairT r v))))

ipra_subst firstSharpMinor [Search.mu, subst_ap2, subst_pw, subst_pairT]

private theorem minorGoodBody_at (p B b r v s : PTm n) :
    Γ ⊢[PRAAx] inst2 minorGoodBody s (pairT p (pairT B (pairT b (pairT r v)))) ≐
      minorGoodBit p B b r v s := by
  simp only [minorGoodBody, inst2, subst_minorGoodBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (minorGoodBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair _ _, (snd_pair _ _).fstE, (snd_pair _ _).sndE.fstE,
      (snd_pair _ _).sndE.sndE.fstE, (snd_pair _ _).sndE.sndE.sndE, .eqRefl s]
    using [subst_minorGoodBit]

private theorem bit_mul_cases {a b : PTm n}
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] ((a * b) ≐ zero) ⋎ ((a * b) ≐ one) := by
  refine .orE ha ?_ ?_
  · exact .orI₁ ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))
  · refine .orE hb.wk ?_ ?_
    · exact .orI₁ ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))
    · exact .orI₂ ((congrMul Prf.hyp1 Prf.hyp0).eqTrans (one_mul one))

private theorem bit_mul_eq_one {a b : PTm n}
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one))
    (hab : Γ ⊢[PRAAx] a * b ≐ one) :
    Γ ⊢[PRAAx] (a ≐ one) ⋏ (b ≐ one) := by
  refine .orE ha ?_ ?_
  · have h0 := ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)).eqSymm.eqTrans hab.wk
    exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ h0.eqSymm)
  · refine .orE hb.wk ?_ ?_
    · have h0 : ((b ≐ zero) :: (a ≐ one) :: Γ) ⊢[PRAAx] zero ≐ one :=
        ((congrMul (.eqRefl a) Prf.hyp0).eqTrans (mul_zero a)).eqSymm.eqTrans hab.wk.wk
      exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ h0.eqSymm)
    · exact .andI Prf.hyp1 Prf.hyp0

private theorem bit_mul_eq_zero_right {a b : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ one) (hab : Γ ⊢[PRAAx] a * b ≐ zero) :
    Γ ⊢[PRAAx] b ≐ zero :=
  ((one_mul b).eqSymm.eqTrans (congrMul ha.eqSymm (.eqRefl b))).eqTrans hab

private theorem bit_mul_eq_zero_cases {a b : PTm n}
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hab : Γ ⊢[PRAAx] a * b ≐ zero) :
    Γ ⊢[PRAAx] (a ≐ zero) ⋎ (b ≐ zero) :=
  .orE ha (.orI₁ Prf.hyp0) (.orI₂ (bit_mul_eq_zero_right Prf.hyp0 hab.wk))

private theorem minorGoodBody_cases (p B b r v s : PTm n) :
    Γ ⊢[PRAAx] (inst2 minorGoodBody s (pairT p (pairT B (pairT b (pairT r v)))) ≐ zero) ⋎
      (inst2 minorGoodBody s (pairT p (pairT B (pairT b (pairT r v)))) ≐ one) := by
  have heq := minorGoodBody_at (Γ := Γ) p B b r v s
  have hc : Γ ⊢[PRAAx] _ := bit_mul_cases (increasing_rows_bit_cases (digitRows b r s) r)
    (bit_mul_cases (isNzBit_cases (determinant (rowSelectMat B b r s) r))
      (isLeBit_cases (natVal p (determinant (rowSelectMat B b r s) r)) v))
  exact .orE hc (.orI₁ (heq.wk.eqTrans Prf.hyp0)) (.orI₂ (heq.wk.eqTrans Prf.hyp0))

/-- Constructive bounded extraction of a sharp nonzero row minor: if `det(A · B) ≠ 0` and
`v_p(det(A · B)) ≤ v` for `p`-integral `A` (`r × b`) and `B` (`b × r`), then
`w := firstSharpMinor p B b r v` is strictly increasing below `pw b r` with
`det(rowSelectMat B b r w) ≠ 0` and `natVal p (det(rowSelectMat B b r w)) ≤ v`. -/
theorem exists_rowMinor_val_le (p A B b r v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A r b)
    (hB : Γ ⊢[PRAAx] integralRect p B b r)
    (hNz : Γ ⊢[PRAAx] nonzero (determinant (matMul A B r b r) r))
    (hLe : Γ ⊢[PRAAx] zle (value p (determinant (matMul A B r b r) r)) (ZT.ofNat v)) :
    let w := firstSharpMinor p B b r v
    let M := rowSelectMat B b r w
    Γ ⊢[PRAAx] lt w (pw b r) ⋏ increasingWordBit b r w ≐ one ⋏
      nonzero (determinant M r) ⋏ le (natVal p (determinant M r)) v ⋏
      zle (value p (determinant M r)) (ZT.ofNat v) := by
  intro w M
  let x := pairT p (pairT B (pairT b (pairT r v)))
  have hwLe : Γ ⊢[PRAAx] le w (pw b r) := first_le minorGoodBody (pw b r) x
  have hwLt : Γ ⊢[PRAAx] lt w (pw b r) := by
    refine .orE (lt_or_eq_of_le hwLe) Prf.hyp0 ?_
    let Δeq := (w ≐ pw b r) :: Γ
    have hweq : Δeq ⊢[PRAAx] w ≐ pw b r := Prf.hyp0
    have hMinors : Δeq ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pw b r)) ⟶
        increasingWordBit (Syn.shift b) (Syn.shift r) (var 0) ≐ one ⟶
        atLeast (Syn.shift p) ⟨Syn.shift (ZT.ofNat (succ v)).pos, Syn.shift (ZT.ofNat (succ v)).neg⟩
          (determinant (rowSelectMat (Syn.shift B) (Syn.shift b) (Syn.shift r) (var 0)) (Syn.shift r))) := by
      refine .allI (.impI (.impI ?_))
      let p₁ := Syn.shift p
      let B₁ := Syn.shift B
      let b₁ := Syn.shift b
      let r₁ := Syn.shift r
      let v₁ := Syn.shift v
      let x₁ := pairT p₁ (pairT B₁ (pairT b₁ (pairT r₁ v₁)))
      let s : PTm (n + 1) := var 0
      let Δ := (increasingWordBit b₁ r₁ s ≐ one) :: lt s (Syn.shift (pw b r)) :: Δeq.map Fm.shift
      have hwe : Δ ⊢[PRAAx] firstSharpMinor p₁ B₁ b₁ r₁ v₁ ≐ pw b₁ r₁ := by
        simpa only [Δ, Δeq, p₁, B₁, b₁, r₁, v₁, w, Fm.shift, Fm.subst_eq, Syn.shift,
          subst_firstSharpMinor, subst_pw] using (hweq.shift.wk.wk : Δ ⊢[PRAAx] _)
      have hpwEq : Syn.shift (pw b r) = pw b₁ r₁ := by simp only [b₁, r₁, Syn.shift, subst_pw]
      have hsLt0 : Δ ⊢[PRAAx] lt s (pw b₁ r₁) := by
        rw [← hpwEq]
        exact Prf.hyp1
      have hsLt : Δ ⊢[PRAAx] lt s (first minorGoodBody (pw b₁ r₁) x₁) :=
        lt_congr (.eqRefl s) hwe.eqSymm hsLt0
      have hZero : Δ ⊢[PRAAx] minorGoodBit p₁ B₁ b₁ r₁ v₁ s ≐ zero := by
        have hfb := first_before (f := minorGoodBody) (b := pw b₁ r₁) (j := s) (x := x₁)
          (minorGoodBody_cases (Γ := Δ) p₁ B₁ b₁ r₁ v₁ s) hsLt
        exact (minorGoodBody_at (Γ := Δ) p₁ B₁ b₁ r₁ v₁ s).eqSymm.eqTrans hfb
      have hProd0 := bit_mul_eq_zero_right (Prf.hyp0 : Δ ⊢[PRAAx] increasingWordBit b₁ r₁ s ≐ one) hZero
      let d := determinant (rowSelectMat B₁ b₁ r₁ s) r₁
      have hres : Δ ⊢[PRAAx] atLeast p₁ (ZT.ofNat (succ v₁)) d := by
        refine .orE (bit_mul_eq_zero_cases (isNzBit_cases d) hProd0) ?_ ?_
        · exact .impI (.botE _ (.impE (neg_nonzero_of_isNzBit_zero Prf.hyp0).wk Prf.hyp0))
        · let Δnz := (isLeBit (natVal p₁ d) v₁ ≐ zero) :: Δ
          have hLtV : Δnz ⊢[PRAAx] lt v₁ (natVal p₁ d) := lt_of_isLeBit_zero Prf.hyp0
          have hp₁ : Δnz ⊢[PRAAx] prime p₁ := by
            simpa only [Δnz, Δ, Δeq, p₁, Fm.shift, subst_prime, Syn.shift] using hp.wk.shift.wk.wk.wk
          refine .orE (zero_or_succ b₁) ?_ ?_
          · let Δb0 := (b₁ ≐ zero) :: Δnz
            refine .orE (zero_or_succ r₁) ?_ ?_
            · let Δr0 := (r₁ ≐ zero) :: Δb0
              have hr0 : Δr0 ⊢[PRAAx] r₁ ≐ zero := Prf.hyp0
              have hD0Eq : Δr0 ⊢[PRAAx] d ≐ determinant (rowSelectMat B₁ b₁ r₁ s) zero :=
                determinant_congr (.eqRefl _) hr0
              have hD0 := rationalEq_trans (rationalEq_of_eq hD0Eq)
                (determinant_zero_eq_one (rowSelectMat B₁ b₁ r₁ s))
              have hd0Nz : Δr0 ⊢[PRAAx] nonzero d :=
                nonzero_of_rationalEq (value_one p₁ hp₁.wk.wk).andE₁ hD0
              have hd0Val := (congr_value p₁ d scalarOne hp₁.wk.wk (value_one p₁ hp₁.wk.wk).andE₁ hD0).andE₂
              have hEmptyRect : Δr0 ⊢[PRAAx] integralRect p₁ (rowSelectMat B₁ b₁ r₁ s) zero zero := by
                refine integralRect_intro p₁ (rowSelectMat B₁ b₁ r₁ s) zero zero ?_
                let Δe := lt (var 0) (Syn.shift (Syn.shift zero)) ::
                  lt (var 1) (Syn.shift (Syn.shift zero)) :: Δr0.map (Fm.shift ∘ Fm.shift)
                exact .botE _ (lt_zero_absurd _ (by
                  simpa only [Δe, Syn.shift, PTm.subst_zero] using (Prf.hyp0 : Δe ⊢[PRAAx] _)))
              have hd0Int : Δr0 ⊢[PRAAx] integral p₁ d :=
                integral_congr (.eqRefl p₁) hD0Eq.eqSymm
                  (determinant_integral p₁ (rowSelectMat B₁ b₁ r₁ s) zero hp₁.wk.wk
                    (integralMatrix_of_integralRect hEmptyRect))
              have hd0Nat := natVal_eq_value p₁ d hp₁.wk.wk hd0Int hd0Nz
              have hVal0 : Δr0 ⊢[PRAAx] _ := (value_one p₁ (hp₁.wk.wk : Δr0 ⊢[PRAAx] _)).andE₂
              have hNat0 : Δr0 ⊢[PRAAx] natVal p₁ d ≐ zero :=
                eq_of_zt_ofNat (zt_eq_trans hd0Nat (zt_eq_trans hd0Val hVal0))
              have hLtZero := lt_congr (.eqRefl v₁) hNat0 hLtV.wk.wk
              exact .botE _ (lt_zero_absurd _ hLtZero)
            · have hpw0 : ((r₁ ≐ succ (pred r₁)) :: Δb0) ⊢[PRAAx] Syn.shift (pw b r) ≐ zero := by
                have hbw : ((r₁ ≐ succ (pred r₁)) :: Δb0) ⊢[PRAAx] b₁ ≐ zero :=
                  (Prf.hyp0 : Δb0 ⊢[PRAAx] b₁ ≐ zero).wk
                have hrw : ((r₁ ≐ succ (pred r₁)) :: Δb0) ⊢[PRAAx] r₁ ≐ succ (pred r₁) := Prf.hyp0
                have he := (pw_congr hbw hrw).eqTrans ((pw_succ zero (pred r₁)).eqTrans (mul_zero _))
                simpa only [b₁, r₁, Syn.shift, subst_pw] using he
              have hslt : ((r₁ ≐ succ (pred r₁)) :: Δb0) ⊢[PRAAx] lt s (Syn.shift (pw b r)) :=
                (Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk.wk
              exact .botE _ (lt_zero_absurd _ (lt_congr (.eqRefl _) hpw0 hslt))
          · let Δb1 := (b₁ ≐ succ (pred b₁)) :: Δnz
            have hb₁ : Δb1 ⊢[PRAAx] le one b₁ :=
              le_congr (.eqRefl one) (Prf.hyp0 : Δb1 ⊢[PRAAx] _).eqSymm (Common.one_le_succ (pred b₁))
            have hB₁ : Δb1 ⊢[PRAAx] integralRect p₁ B₁ b₁ r₁ := by
              simpa only [Δb1, Δnz, Δ, Δeq, p₁, B₁, b₁, r₁, Fm.shift, subst_integralRect,
                Syn.shift] using hB.wk.shift.wk.wk.wk.wk
            have hdInt := determinant_integral p₁ (rowSelectMat B₁ b₁ r₁ s) r₁ hp₁.wk
              (integralMatrix_of_integralRect (integralRect_rowSelectMat p₁ B₁ b₁ r₁ s hb₁ hB₁))
            refine .impI ?_
            have hNatVal := natVal_eq_value p₁ d hp₁.wk.wk hdInt.wk Prf.hyp0
            have hSuccLe : (nonzero d :: Δb1) ⊢[PRAAx] le (succ v₁) (natVal p₁ d) := hLtV.wk.wk
            exact zle_congr (zt_eq_refl _) hNatVal (zle_ofNat_le hSuccLe)
      simpa only [Δ, Δeq, p₁, B₁, b₁, r₁, v₁, d, ZT.ofNat, Syn.shift, PTm.subst_succ,
        PTm.subst_zero] using hres
    have hBig := atLeast_det_matMul_of_rowMinors p A B b r (ZT.ofNat (succ v)) hp.wk hA.wk hMinors
    have hValGE := Prf.impE hBig hNz.wk
    have hBad : Δeq ⊢[PRAAx] zle (ZT.ofNat (succ v)) (ZT.ofNat v) := zle_trans hValGE hLe.wk
    exact .botE _ (lt_irrefl v _ (le_of_zle_ofNat hBad))
  have hOne : Γ ⊢[PRAAx] inst2 minorGoodBody w x ≐ one :=
    first_found (f := minorGoodBody) (minorGoodBody_cases p B b r v w) hwLt
  have hGood : Γ ⊢[PRAAx] minorGoodBit p B b r v w ≐ one :=
    (minorGoodBody_at p B b r v w).eqSymm.eqTrans hOne
  have hBits := bit_mul_eq_one (increasing_rows_bit_cases (digitRows b r w) r)
    (bit_mul_cases (isNzBit_cases _) (isLeBit_cases _ _)) hGood
  have hBits2 := bit_mul_eq_one (isNzBit_cases _) (isLeBit_cases _ _) hBits.andE₂
  have hDetNz : Γ ⊢[PRAAx] nonzero (determinant M r) := nonzero_of_isNzBit_one hBits2.andE₁
  have hNatLe : Γ ⊢[PRAAx] le (natVal p (determinant M r)) v := le_of_isLeBit_one hBits2.andE₂
  have hValLe : Γ ⊢[PRAAx] zle (value p (determinant M r)) (ZT.ofNat v) := by
    refine .orE (zero_or_succ b) ?_ ?_
    · have hb0 : (b ≐ zero) :: Γ ⊢[PRAAx] b ≐ zero := Prf.hyp0
      refine .orE (zero_or_succ r) ?_ ?_
      · have hr0 : (r ≐ zero) :: (b ≐ zero) :: Γ ⊢[PRAAx] r ≐ zero := Prf.hyp0
        have hD0 := rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hr0))
          (determinant_zero_eq_one M)
        have hV0 := (congr_value p (determinant M r) scalarOne hp.wk.wk (value_one p hp.wk.wk).andE₁ hD0).andE₂
        exact zle_congr (zt_eq_symm (zt_eq_trans hV0 (value_one p hp.wk.wk).andE₂))
          (zt_eq_refl _) (zle_ofNat_le (zero_le v))
      · have hpw0 : (r ≐ succ (pred r)) :: (b ≐ zero) :: Γ ⊢[PRAAx] pw b r ≐ zero :=
          (pw_congr hb0.wk Prf.hyp0).eqTrans ((pw_succ zero (pred r)).eqTrans (mul_zero _))
        exact .botE _ (lt_zero_absurd _ (lt_congr (.eqRefl _) hpw0 hwLt.wk.wk))
    · have hb1 : (b ≐ succ (pred b)) :: Γ ⊢[PRAAx] le one b :=
        le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred b))
      have hMInt := determinant_integral p M r hp.wk
        (integralMatrix_of_integralRect (integralRect_rowSelectMat p B b r w hb1 hB.wk))
      have hvEq := natVal_eq_value p (determinant M r) hp.wk hMInt hDetNz.wk
      exact zle_congr hvEq (zt_eq_refl _) (zle_ofNat_le hNatLe.wk)
  exact .andI hwLt (.andI hBits.andE₁ (.andI hDetNz (.andI hNatLe hValLe)))

/-! ### Single-row diagonal scaling helper (`singleRowDiagMat`) -/

private def singleRowDiagBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) (condVal (isEq (var 0) (sndT (var 2))) (fstT (var 2)) scalarOne)
    scalarZero

/-- `r × r` diagonal rational matrix with `s` at position `(idx, idx)` and `scalarOne` elsewhere
on the diagonal. -/
def singleRowDiagMat (s idx r : PTm n) : PTm n :=
  table singleRowDiagBody r r (pairT s idx)

ipra_subst singleRowDiagMat [subst_table, subst_pairT]

theorem singleRowDiagMat_at (s idx r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (singleRowDiagMat s idx r) i j ≐
      condVal (isEq i j) (condVal (isEq i idx) s scalarOne) scalarZero := by
  refine (table_lookup singleRowDiagBody r r (pairT s idx) i j hi hj).eqTrans ?_
  simp only [singleRowDiagBody, inst3, subst_condVal, subst_isEq, subst_fstT, subst_sndT,
    subst_scalarOne, subst_scalarZero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact condVal_congr (.eqRefl _) (condVal_congr (isEq_congr (.eqRefl i) (snd_pair _ _))
    (fst_pair _ _) (.eqRefl _)) (.eqRefl _)

theorem singleRowDiagMat_diag_idx (s idx r : PTm n) (hidx : Γ ⊢[PRAAx] lt idx r) :
    Γ ⊢[PRAAx] cell (singleRowDiagMat s idx r) idx idx ≐ s :=
  (singleRowDiagMat_at s idx r idx idx hidx hidx).eqTrans
    ((condVal_one (isEq_self idx)).eqTrans (condVal_one (isEq_self idx)))

theorem singleRowDiagMat_diag_other (s idx r i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hne : Γ ⊢[PRAAx] neg (i ≐ idx)) :
    Γ ⊢[PRAAx] cell (singleRowDiagMat s idx r) i i ≐ scalarOne :=
  (singleRowDiagMat_at s idx r i i hi hi).eqTrans
    ((condVal_one (isEq_self i)).eqTrans (condVal_zero (isEq_of_ne hne)))

theorem singleRowDiagMat_off_diag (s idx r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (singleRowDiagMat s idx r) i j ≐ scalarZero :=
  (singleRowDiagMat_at s idx r i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))

theorem integralRect_singleRowDiagMat (p s idx r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] integral p s) :
    Γ ⊢[PRAAx] integralRect p (singleRowDiagMat s idx r) r r := by
  refine integralRect_intro p (singleRowDiagMat s idx r) r r ?_
  let p₂ := Syn.shift (Syn.shift p)
  let s₂ := Syn.shift (Syn.shift s)
  let idx₂ := Syn.shift (Syn.shift idx)
  let r₂ := Syn.shift (Syn.shift r)
  let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hs₂ : Δ ⊢[PRAAx] integral p₂ s₂ := by
    simpa only [Δ, p₂, s₂, Fm.shift, List.map_map, Function.comp_apply, subst_integral,
      Syn.shift] using hs.shift.shift.wk.wk
  have hCell : Δ ⊢[PRAAx] _ := singleRowDiagMat_at s₂ idx₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hint : Δ ⊢[PRAAx] integral p₂ (cell (singleRowDiagMat s₂ idx₂ r₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · have h1 := hCell.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))
      refine .orE (eq_or_ne (var 1) idx₂) ?_ ?_
      · have h2 := h1.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))
        exact integral_congr (.eqRefl p₂) h2.eqSymm hs₂.wk.wk
      · have h2 := h1.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))
        exact integral_congr (.eqRefl p₂) h2.eqSymm (integral_one p₂ hp₂.wk.wk)
    · have h1 := hCell.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0))
      exact integral_congr (.eqRefl p₂) h1.eqSymm (integral_zero p₂ hp₂.wk)
  simpa only [Δ, p₂, s₂, idx₂, r₂, Syn.shift, subst_singleRowDiagMat] using hint

theorem determinant_singleRowDiagMat (p s idx r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hidx : Γ ⊢[PRAAx] lt idx r) (hs : Γ ⊢[PRAAx] nonzero s) :
    Γ ⊢[PRAAx] nonzero (determinant (singleRowDiagMat s idx r) r) ⋏
      ZT.eq (value p (determinant (singleRowDiagMat s idx r) r)) (value p s) := by
  let D := singleRowDiagMat s idx r
  have hdiag : Γ ⊢[PRAAx] isDiagMat D r := by
    refine isDiagMat_intro D r ?_
    let s₂ := Syn.shift (Syn.shift s)
    let idx₂ := Syn.shift (Syn.shift idx)
    let r₂ := Syn.shift (Syn.shift r)
    let Δoff := neg (var 1 ≐ var 0) :: lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hEq : Δoff ⊢[PRAAx] _ := singleRowDiagMat_off_diag s₂ idx₂ r₂ (var 1) (var 0)
      (Prf.hyp1 : (lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] _).wk
      (Prf.hyp0 : (lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] _).wk Prf.hyp0
    simpa only [Δoff, D, s₂, idx₂, r₂, Syn.shift, subst_singleRowDiagMat] using rationalEq_of_eq hEq
  have hnzDiag : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶ nonzero (cell (Syn.shift D) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p
    let s₁ := Syn.shift s
    let idx₁ := Syn.shift idx
    let r₁ := Syn.shift r
    let Δ := lt (var 0) r₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hs₁ : Δ ⊢[PRAAx] nonzero s₁ := by
      simpa only [Δ, s₁, Fm.shift, subst_nonzero, Syn.shift] using hs.shift.wk
    have hRes : Δ ⊢[PRAAx] nonzero (cell (singleRowDiagMat s₁ idx₁ r₁) (var 0) (var 0)) := by
      refine .orE (eq_or_ne (var 0) idx₁) ?_ ?_
      · let Δe := (var 0 ≐ idx₁) :: Δ
        have hEq : Δe ⊢[PRAAx] _ :=
          (singleRowDiagMat_at s₁ idx₁ r₁ (var 0) (var 0) (Prf.hyp0 : Δ ⊢[PRAAx] _).wk
            (Prf.hyp0 : Δ ⊢[PRAAx] _).wk).eqTrans
            ((condVal_one (isEq_self (var 0))).eqTrans
              (condVal_one (tVal := s₁) (fVal := scalarOne) (isEq_of_eq Prf.hyp0)))
        exact nonzero_congr hEq.eqSymm hs₁.wk
      · have hEq : (neg (var 0 ≐ idx₁) :: Δ) ⊢[PRAAx] _ :=
          singleRowDiagMat_diag_other s₁ idx₁ r₁ (var 0) (Prf.hyp0 : Δ ⊢[PRAAx] _).wk Prf.hyp0
        exact nonzero_congr hEq.eqSymm (value_one p₁ hp₁.wk).andE₁
    simpa only [Δ, D, s₁, idx₁, r₁, Syn.shift, subst_singleRowDiagMat] using hRes
  have hDetVal := determinant_diag_val p D r hp hdiag hnzDiag
  let p₁ := Syn.shift p
  let D₁ := Syn.shift D
  let idx₁ := Syn.shift idx
  let r₁ := Syn.shift r
  let s₁ := Syn.shift s
  let invFm : Fm PTm (n + 1) := le (var 0) r₁ ⟶
    ((le (var 0) idx₁ ⟶ ZT.eq (diagValSum p₁ D₁ (var 0)) (ZT.ofNat zero)) ⋏
     (lt idx₁ (var 0) ⟶ ZT.eq (diagValSum p₁ D₁ (var 0)) (value p₁ s₁)))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    ipra_qfind (by trivial) [invFm, p₁, D₁, idx₁, r₁, s₁, Fm.subst_imp, Fm.subst_and, subst_le,
      subst_lt, ZT.subst_eq, subst_diagValSum, ZT.subst_ofNat, subst_value, subst_up_shift,
      PTm.subst_zero]
    · refine .impI (.andI (.impI ?_) (.impI (.botE _ (lt_zero_absurd _ Prf.hyp0))))
      let Δ0 := le zero idx :: le zero r :: Γ
      change Δ0 ⊢[PRAAx] ZT.eq (diagValSum p D zero) (ZT.ofNat zero)
      refine ZT.derive ?_
      rw [toZ_diagValSum_zero, ZT.toZ_ofNat]
      simp only [Q.mk_zero, map_zero]
    · refine .impI ?_
      let Δ := le (succ (var 0)) r₁ :: invFm :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
      have hs₁ : Δ ⊢[PRAAx] nonzero s₁ := by
        simpa only [Δ, s₁, Fm.shift, subst_nonzero, Syn.shift] using hs.shift.wk.wk
      have hltR : Δ ⊢[PRAAx] lt (var 0) r₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx]
          (le (var 0) idx₁ ⟶ ZT.eq (diagValSum p₁ D₁ (var 0)) (ZT.ofNat zero)) ⋏
          (lt idx₁ (var 0) ⟶ ZT.eq (diagValSum p₁ D₁ (var 0)) (value p₁ s₁)) :=
        Prf.impE Prf.hyp1 (le_of_lt hltR)
      have hih0 := Prf.andE₁ hih
      have hih1 := Prf.andE₂ hih
      refine .andI (.impI ?_) (.impI ?_)
      · let Δa := le (succ (var 0)) idx₁ :: Δ
        have hltIdx : Δa ⊢[PRAAx] lt (var 0) idx₁ := Prf.hyp0
        have hne : Δa ⊢[PRAAx] neg (var 0 ≐ idx₁) :=
          .impI (lt_irrefl _ _ (lt_congr Prf.hyp0 (.eqRefl _) hltIdx.wk))
        have hcell := singleRowDiagMat_diag_other s₁ idx₁ r₁ (var 0) hltR.wk hne
        have hcell' : Δa ⊢[PRAAx] cell D₁ (var 0) (var 0) ≐ scalarOne := by
          simpa only [Δa, D₁, D, s₁, idx₁, r₁, Syn.shift, subst_singleRowDiagMat] using hcell
        have hv1 := congr_value p₁ (cell D₁ (var 0) (var 0)) scalarOne hp₁.wk
          (value_one p₁ hp₁.wk).andE₁ (rationalEq_of_eq hcell')
        have hPrev := Prf.impE hih0.wk (le_of_lt hltIdx)
        refine ZT.derive ?_
        rw [toZ_diagValSum_succ, ZT.toZ_eq hPrev, ZT.toZ_eq hv1.andE₂,
          ZT.toZ_eq (value_one p₁ hp₁.wk).andE₂]
        simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]
      · let Δb := lt idx₁ (succ (var 0)) :: Δ
        have hleIdx : Δb ⊢[PRAAx] le idx₁ (var 0) := Order.le_of_lt_succ Prf.hyp0
        refine .orE (lt_or_eq_of_le hleIdx) ?_ ?_
        · let Δb1 := lt idx₁ (var 0) :: Δb
          have hne : Δb1 ⊢[PRAAx] neg (var 0 ≐ idx₁) :=
            .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0 Prf.hyp1))
          have hcell := singleRowDiagMat_diag_other s₁ idx₁ r₁ (var 0) hltR.wk.wk hne
          have hcell' : Δb1 ⊢[PRAAx] cell D₁ (var 0) (var 0) ≐ scalarOne := by
            simpa only [Δb1, Δb, D₁, D, s₁, idx₁, r₁, Syn.shift, subst_singleRowDiagMat] using hcell
          have hv1 := congr_value p₁ (cell D₁ (var 0) (var 0)) scalarOne hp₁.wk.wk
            (value_one p₁ hp₁.wk.wk).andE₁ (rationalEq_of_eq hcell')
          have hPrev : Δb1 ⊢[PRAAx] _ := Prf.impE (hih1.wk.wk : Δb1 ⊢[PRAAx] _) Prf.hyp0
          refine ZT.derive ?_
          rw [toZ_diagValSum_succ, ZT.toZ_eq hPrev, ZT.toZ_eq hv1.andE₂,
            ZT.toZ_eq (value_one p₁ hp₁.wk.wk).andE₂]
          simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]; rfl
        · let Δb2 := (idx₁ ≐ var 0) :: Δb
          have heq : Δb2 ⊢[PRAAx] var 0 ≐ idx₁ := Prf.hyp0.eqSymm
          have hcell := (singleRowDiagMat_at s₁ idx₁ r₁ (var 0) (var 0) hltR.wk.wk hltR.wk.wk).eqTrans
            ((condVal_one (isEq_self (var 0))).eqTrans (condVal_one (tVal := s₁) (fVal := scalarOne) (isEq_of_eq heq)))
          have hcell' : Δb2 ⊢[PRAAx] cell D₁ (var 0) (var 0) ≐ s₁ := by
            simpa only [Δb2, Δb, D₁, D, s₁, idx₁, r₁, Syn.shift, subst_singleRowDiagMat] using hcell
          have hvs := congr_value p₁ (cell D₁ (var 0) (var 0)) s₁ hp₁.wk.wk hs₁.wk.wk
            (rationalEq_of_eq hcell')
          have hPrev := Prf.impE hih0.wk.wk (le_of_eq_ipra heq)
          refine ZT.derive ?_
          rw [toZ_diagValSum_succ, ZT.toZ_eq hPrev, ZT.toZ_eq hvs.andE₂]
          simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add]; rfl
  have hInst := hall.allE r
  have hImp : Γ ⊢[PRAAx] le r r ⟶
      (le r idx ⟶ ZT.eq (diagValSum p D r) (ZT.ofNat zero)) ⋏
      (lt idx r ⟶ ZT.eq (diagValSum p D r) (value p s)) := by
    simpa only [invFm, p₁, D₁, idx₁, r₁, s₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_lt,
      ZT.subst_eq, subst_diagValSum, ZT.subst_ofNat, subst_value, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using hInst
  have hSumEq := Prf.impE (Prf.andE₂ (Prf.impE hImp (le_refl r))) hidx
  exact .andI hDetVal.andE₁ (zt_eq_trans hDetVal.andE₂ hSumEq)

theorem matMul_singleRowDiagMat_left_at (s idx r B i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (singleRowDiagMat s idx r) B r r r) i j)
      (condVal (isEq i idx) (multiply s (cell B i j)) (cell B i j)) := by
  let D := singleRowDiagMat s idx r
  let v := embed (condVal (isEq i idx) (multiply s (cell B i j)) (cell B i j))
  have hLHS : Γ ⊢[PRAAx] embed (cell (matMul D B r r r) i j) ≐
      scalarDot (matrix D r r) (matrix B r r) r i j :=
    matMul_cell_embedding D B r r r i j hi hj
  have hDot : Γ ⊢[PRAAx] scalarDot (matrix D r r) (matrix B r r) r i j ≐ v := by
    unfold scalarDot
    refine qsum_single_term scalarBody r i (scalarData (matrix D r r) (matrix B r r) i j) v
      hi (embed_canonical _) ?_ ?_
    · have hb := scalar_body_at (Γ := Γ) (matrix D r r) (matrix B r r) i j i
      have hDi := (matrix_lookup D r r i i hi hi).eqTrans
        (embed_congr ((singleRowDiagMat_at s idx r i i hi hi).eqTrans (condVal_one (isEq_self i))))
      have hBij := matrix_lookup B r r i j hi hj
      have hMul := (qmul_congr hDi hBij).eqTrans (embed_multiply _ (cell B i j)).eqSymm
      have hCond : Γ ⊢[PRAAx]
          embed (multiply (condVal (isEq i idx) s scalarOne) (cell B i j)) ≐ v := by
        refine .orE (eq_or_ne i idx) ?_ ?_
        · have hL := embed_congr (multiply_congr (condVal_one (Γ := (i ≐ idx) :: Γ) (tVal := s) (fVal := scalarOne) (isEq_of_eq Prf.hyp0)) (.eqRefl (cell B i j)))
          have hR := embed_congr (condVal_one (Γ := (i ≐ idx) :: Γ) (isEq_of_eq Prf.hyp0) (tVal := multiply s (cell B i j)) (fVal := cell B i j))
          exact hL.eqTrans hR.eqSymm
        · have hL := embed_congr (multiply_congr (condVal_zero (Γ := neg (i ≐ idx) :: Γ) (tVal := s) (fVal := scalarOne) (isEq_of_ne Prf.hyp0)) (.eqRefl (cell B i j)))
          have h1 : (neg (i ≐ idx) :: Γ) ⊢[PRAAx] _ := RationalGaussianEmbedding.embed_equal _ _
            (rationalEq_trans (rationalEq_of_eq ((multiply_commutative scalarOne (cell B i j)).eqTrans
              (multiply_one_right (cell B i j)))) (rationalEq_recode (cell B i j)))
          have hR := embed_congr (condVal_zero (Γ := neg (i ≐ idx) :: Γ) (isEq_of_ne Prf.hyp0) (tVal := multiply s (cell B i j)) (fVal := cell B i j))
          exact hL.eqTrans (h1.eqTrans hR.eqSymm)
      exact hb.eqTrans (hMul.eqTrans hCond)
    · refine .allI (.impI (.impI ?_))
      let Δ := neg (var 0 ≐ Syn.shift i) :: lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
      let s₁ := Syn.shift s
      let idx₁ := Syn.shift idx
      let r₁ := Syn.shift r
      let D₁ := singleRowDiagMat s₁ idx₁ r₁
      let B₁ := Syn.shift B
      let i₁ := Syn.shift i
      let j₁ := Syn.shift j
      have hi₁ : Δ ⊢[PRAAx] lt i₁ r₁ := by
        simpa only [Δ, i₁, r₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
      have hk : Δ ⊢[PRAAx] lt (var 0) r₁ := Prf.hyp1
      have hne : Δ ⊢[PRAAx] neg (i₁ ≐ var 0) :=
        .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] _).wk Prf.hyp0.eqSymm)
      have hDik := (matrix_lookup D₁ r₁ r₁ i₁ (var 0) hi₁ hk).eqTrans
        ((embed_congr (singleRowDiagMat_off_diag s₁ idx₁ r₁ i₁ (var 0) hi₁ hk hne)).eqTrans embed_zero)
      have hb := scalar_body_at (Γ := Δ) (matrix D₁ r₁ r₁) (matrix B₁ r₁ r₁) i₁ j₁ (var 0)
      have hZero := hb.eqTrans ((qmul_congr hDik (.eqRefl _)).eqTrans (qmul_zero_left _))
      simpa only [Δ, D, D₁, s₁, idx₁, r₁, B₁, i₁, j₁, Syn.shift, subst_scalarData, subst_matrix,
        subst_singleRowDiagMat] using hZero
  exact (embed_eq_iff _ _).iffMp (hLHS.eqTrans hDot)

/-- If every entry of row `idx < r` of a `p`-integral `r × r` matrix `M` has `p`-adic valuation
at least `e`, then `det M` has `p`-adic valuation at least `e`. -/
theorem atLeast_det_of_row_atLeast (p M idx r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] integralRect p M r r) (hidx : Γ ⊢[PRAAx] lt idx r)
    (hrow : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      atLeast (Syn.shift p) (ZT.ofNat (Syn.shift e))
        (cell (Syn.shift M) (Syn.shift idx) (var 0)))) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat e) (determinant M r) := by
  let Dinv := singleRowDiagMat (pInvPow p e) idx r
  let Dpos := singleRowDiagMat (pPow p e) idx r
  let M' := matMul Dinv M r r r
  have hM'Int : Γ ⊢[PRAAx] integralRect p M' r r := by
    refine integralRect_intro p M' r r ?_
    let p₂ := Syn.shift (Syn.shift p)
    let M₂ := Syn.shift (Syn.shift M)
    let idx₂ := Syn.shift (Syn.shift idx)
    let r₂ := Syn.shift (Syn.shift r)
    let e₂ := Syn.shift (Syn.shift e)
    let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hM₂ : Δ ⊢[PRAAx] integralRect p₂ M₂ r₂ r₂ := by
      simpa only [Δ, p₂, M₂, r₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, Syn.shift] using hM.shift.shift.wk.wk
    have hCellWF : Δ ⊢[PRAAx] RationalNormalForm.wellFormed (cell (matMul (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) M₂ r₂ r₂ r₂) (var 1) (var 0)) :=
      wellFormed_congr (matMul_cell _ M₂ r₂ r₂ r₂ (var 1) (var 0) (Prf.hyp1 : Δ ⊢[PRAAx] _) (Prf.hyp0 : Δ ⊢[PRAAx] _))
        (RationalFiniteSum.sum_well_formed _ _ _)
    have hCellEq : Δ ⊢[PRAAx] _ :=
      matMul_singleRowDiagMat_left_at (pInvPow p₂ e₂) idx₂ r₂ M₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hint : Δ ⊢[PRAAx] integral p₂ (cell (matMul (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) M₂ r₂ r₂ r₂) (var 1) (var 0)) := by
      refine .orE (eq_or_ne (var 1) idx₂) ?_ ?_
      · have hcond := rationalEq_of_eq (condVal_one (Γ := (var 1 ≐ idx₂) :: Δ) (isEq_of_eq Prf.hyp0)
          (tVal := multiply (pInvPow p₂ e₂) (cell M₂ (var 1) (var 0))) (fVal := cell M₂ (var 1) (var 0)))
        have hRowAt : ((var 1 ≐ idx₂) :: Δ) ⊢[PRAAx]
            atLeast p₂ (ZT.ofNat e₂) (cell M₂ idx₂ (var 0)) := by
          have hAll' : ((var 1 ≐ idx₂) :: Δ) ⊢[PRAAx]
              lt (var 0) r₂ ⟶ atLeast p₂ (ZT.ofNat e₂) (cell M₂ idx₂ (var 0)) := by
            simpa only [Δ, p₂, M₂, idx₂, r₂, e₂, Fm.subst_imp, subst_lt, subst_atLeast, subst_cell,
              ZT.subst_ofNat, Syn.subst_shift, Syn.subst_var, Syn.subst_subst, Syn.shift,
              Fin.cons_zero, Fin.cons_succ] using (all_shift2_var0 hrow).wk.wk.wk
          exact Prf.impE hAll' (Prf.hyp0 : Δ ⊢[PRAAx] _).wk
        have hRowAt' : ((var 1 ≐ idx₂) :: Δ) ⊢[PRAAx]
            atLeast p₂ (ZT.ofNat e₂) (cell M₂ (var 1) (var 0)) :=
          floor_of_equal p₂ _ _ (ZT.ofNat e₂) hp₂.wk
            (rationalEq_of_eq (cell_congr (.eqRefl M₂) Prf.hyp0 (.eqRefl (var 0)))) hRowAt
        have hMulInt := integral_mul_pInvPow_of_atLeast p₂ e₂ (cell M₂ (var 1) (var 0)) hp₂.wk hRowAt'
        exact integral_of_equal p₂ _ _ hp₂.wk hCellWF.wk (rationalEq_trans hCellEq.wk hcond) hMulInt
      · have hcond := rationalEq_of_eq (condVal_zero (Γ := neg (var 1 ≐ idx₂) :: Δ) (isEq_of_ne Prf.hyp0)
          (tVal := multiply (pInvPow p₂ e₂) (cell M₂ (var 1) (var 0))) (fVal := cell M₂ (var 1) (var 0)))
        have hCInt : (neg (var 1 ≐ idx₂) :: Δ) ⊢[PRAAx] _ :=
          integralRect_at hM₂.wk (Prf.hyp1 : Δ ⊢[PRAAx] _).wk (Prf.hyp0 : Δ ⊢[PRAAx] _).wk
        exact integral_of_equal p₂ _ _ hp₂.wk hCellWF.wk (rationalEq_trans hCellEq.wk hcond) hCInt
    simpa only [Δ, M', Dinv, p₂, M₂, idx₂, r₂, e₂, Syn.shift, subst_matMul,
      subst_singleRowDiagMat, subst_pInvPow] using hint
  have hFac : Γ ⊢[PRAAx] matEq M (matMul Dpos M' r r r) r r := by
    have hAssoc : Γ ⊢[PRAAx] matEq (matMul Dpos M' r r r)
        (matMul (matMul Dpos Dinv r r r) M r r r) r r :=
      matEq_symm (matMul_assoc Dpos Dinv M r r r r)
    have hProdId : Γ ⊢[PRAAx] matEq (matMul Dpos Dinv r r r) (identityMat r) r r := by
      refine matEq_intro _ _ _ _ ?_
      let p₂ := Syn.shift (Syn.shift p)
      let idx₂ := Syn.shift (Syn.shift idx)
      let r₂ := Syn.shift (Syn.shift r)
      let e₂ := Syn.shift (Syn.shift e)
      let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
        simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.shift.wk.wk
      have h1 : Δ ⊢[PRAAx] _ :=
        matMul_singleRowDiagMat_left_at (pPow p₂ e₂) idx₂ r₂ (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂)
          (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have hId : Δ ⊢[PRAAx] _ := identityMat_at r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have hCellEq : Δ ⊢[PRAAx]
          rationalEq (cell (matMul (singleRowDiagMat (pPow p₂ e₂) idx₂ r₂)
            (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) r₂ r₂ r₂) (var 1) (var 0))
            (cell (identityMat r₂) (var 1) (var 0)) := by
        refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
        · let Δe := (var 1 ≐ var 0) :: Δ
          have hRId : Δe ⊢[PRAAx] _ := rationalEq_of_eq (hId.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0)))
          refine .orE (eq_or_ne (var 1) idx₂) ?_ ?_
          · let Δei := (var 1 ≐ idx₂) :: Δe
            have hD1 : Δei ⊢[PRAAx] _ :=
              singleRowDiagMat_at (pInvPow p₂ e₂) idx₂ r₂ (var 1) (var 0)
                (Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk (Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk
            have hD2 : Δei ⊢[PRAAx] _ :=
              hD1.eqTrans ((condVal_one (isEq_of_eq (Prf.hyp0 : Δe ⊢[PRAAx] _).wk)).eqTrans
                (condVal_one (isEq_of_eq Prf.hyp0)))
            have hC1 : Δei ⊢[PRAAx] _ := rationalEq_of_eq (condVal_one (Γ := Δei)
              (isEq_of_eq Prf.hyp0) (tVal := multiply (pPow p₂ e₂) (cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
              (fVal := cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
            have hMul1 := rationalEq_multiply_congr (rationalEq_refl (pPow p₂ e₂)) (rationalEq_of_eq hD2)
            have hCancel : Δei ⊢[PRAAx] _ :=
              rationalEq_of_eq (RationalLocalModuleLength.pPow_mul_pInvPow p₂ e₂ hp₂.wk.wk)
            exact rationalEq_trans h1.wk.wk (rationalEq_trans hC1 (rationalEq_trans hMul1 (rationalEq_trans hCancel (rationalEq_symm hRId.wk))))
          · let Δen := neg (var 1 ≐ idx₂) :: Δe
            have hD1 : Δen ⊢[PRAAx] _ :=
              singleRowDiagMat_at (pInvPow p₂ e₂) idx₂ r₂ (var 1) (var 0)
                (Prf.hyp1 : Δ ⊢[PRAAx] _).wk.wk (Prf.hyp0 : Δ ⊢[PRAAx] _).wk.wk
            have hD2 : Δen ⊢[PRAAx] _ :=
              hD1.eqTrans ((condVal_one (isEq_of_eq (Prf.hyp0 : Δe ⊢[PRAAx] _).wk)).eqTrans
                (condVal_zero (isEq_of_ne Prf.hyp0)))
            have hC0 : Δen ⊢[PRAAx] _ := rationalEq_of_eq (condVal_zero (Γ := Δen)
              (isEq_of_ne Prf.hyp0) (tVal := multiply (pPow p₂ e₂) (cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
              (fVal := cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
            exact rationalEq_trans h1.wk.wk (rationalEq_trans hC0 (rationalEq_trans (rationalEq_of_eq hD2) (rationalEq_symm hRId.wk)))
        · let Δne := neg (var 1 ≐ var 0) :: Δ
          have hRId : Δne ⊢[PRAAx] _ := rationalEq_of_eq (hId.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0)))
          have hOff : Δne ⊢[PRAAx] _ :=
            rationalEq_of_eq (singleRowDiagMat_off_diag (pInvPow p₂ e₂) idx₂ r₂ (var 1) (var 0)
              (Prf.hyp1 : Δ ⊢[PRAAx] _).wk (Prf.hyp0 : Δ ⊢[PRAAx] _).wk Prf.hyp0)
          refine .orE (eq_or_ne (var 1) idx₂) ?_ ?_
          · let Δni := (var 1 ≐ idx₂) :: Δne
            have hC1 : Δni ⊢[PRAAx] _ := rationalEq_of_eq (condVal_one (Γ := Δni)
              (isEq_of_eq Prf.hyp0) (tVal := multiply (pPow p₂ e₂) (cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
              (fVal := cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
            have hMul0 : Δni ⊢[PRAAx] _ := rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (pPow p₂ e₂)) hOff.wk)
              (rationalEq_of_eq (RationalDivision.multiply_zero_right (pPow p₂ e₂)))
            exact rationalEq_trans h1.wk.wk (rationalEq_trans hC1 (rationalEq_trans hMul0 (rationalEq_symm hRId.wk)))
          · let Δnn := neg (var 1 ≐ idx₂) :: Δne
            have hC0 : Δnn ⊢[PRAAx] _ := rationalEq_of_eq (condVal_zero (Γ := Δnn)
              (isEq_of_ne Prf.hyp0) (tVal := multiply (pPow p₂ e₂) (cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
              (fVal := cell (singleRowDiagMat (pInvPow p₂ e₂) idx₂ r₂) (var 1) (var 0)))
            exact rationalEq_trans h1.wk.wk (rationalEq_trans hC0 (rationalEq_trans hOff.wk (rationalEq_symm hRId.wk)))
      simpa only [Δ, Dpos, Dinv, p₂, idx₂, r₂, e₂, Syn.shift, subst_matMul,
        subst_singleRowDiagMat, subst_pPow, subst_pInvPow, subst_identityMat] using hCellEq
    exact matEq_symm (matEq_trans hAssoc (matEq_trans (matMul_congr_left M r r r hProdId) (matMul_id_left M r r)))
  refine .impI ?_
  let Δnz := nonzero (determinant M r) :: Γ
  have hMNz : Δnz ⊢[PRAAx] nonzero (determinant M r) := Prf.hyp0
  have hSplit := det_val_split_mul hp.wk hFac.wk hMNz
  have hM'Nonneg : Δnz ⊢[PRAAx] _ :=
    integral_nonnegative p M' r hp.wk (integralMatrix_of_integralRect hM'Int.wk)
  have hDpos : Δnz ⊢[PRAAx] _ :=
    determinant_singleRowDiagMat p (pPow p e) idx r hp.wk hidx.wk (pPow_props p e (hp.wk : Δnz ⊢[PRAAx] _)).andE₂.andE₁
  have hvEq : (nonzero (determinant M r) :: Γ) ⊢[PRAAx]
      ZT.eq (value p (determinant M r)) (ZT.ofNat e + value p (determinant M' r)) :=
    zt_eq_trans hSplit.andE₂.andE₂
      (ZT.derive (by
        have e1 := ZT.toZ_eq hDpos.andE₂
        have e2 := ZT.toZ_eq (pPow_props p e (hp.wk : Δnz ⊢[PRAAx] _)).andE₂.andE₂
        simp only [ZT.toZ_add]
        rw [e1, e2]))
  have hAdd0 : (nonzero (determinant M r) :: Γ) ⊢[PRAAx] ZT.eq (ZT.ofNat e + ZT.ofNat zero) (ZT.ofNat e) :=
    ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero])
  exact zle_congr hAdd0 (zt_eq_symm hvEq) (zle_add (zle_refl (ZT.ofNat e)) hM'Nonneg)

/-! ## Section 1: Sharp Maximal Minors (`SharpMinors.lean` in iPRA) -/

/-- Stacked `(k + r) × r` matrix `(A; p^e I_r)` used for sharp maximal minors modulo `p^e`. -/
def augMat (p A k r e : PTm n) : PTm n :=
  vcatMat A (scaleMat (pPow p e) (identityMat r) r r) k r r

/-- Right kernel lattice `ker(A^T)` modulo `p^e` on `ℤ_(p)^r / p^e ℤ_(p)^r`, represented as
`kerLattice p (identityMat r) (transpose A k r) r k e`. -/
def rightKerLattice (p A k r e : PTm n) : PTm n :=
  kerLattice p (identityMat r) (transpose A k r) r k e

/-- Increasing word index `< pw (k + r) r` of the first maximal minor of `augMat p A k r e` whose
`p`-adic valuation realizes `modLen p (rightKerLattice p A k r e) r e`. -/
def sharpMinorWord (p A k r e : PTm n) : PTm n :=
  firstSharpMinor p (augMat p A k r e) (k + r) r (modLen p (rightKerLattice p A k r e) r e)

/-- The `r × r` maximal minor matrix of `augMat p A k r e` selected by `sharpMinorWord`. -/
def sharpMinorMat (p A k r e : PTm n) : PTm n :=
  rowSelectMat (augMat p A k r e) (k + r) r (sharpMinorWord p A k r e)

ipra_subst augMat [subst_vcatMat, subst_scaleMat, subst_pPow, subst_identityMat]
ipra_subst rightKerLattice [subst_kerLattice, subst_identityMat, subst_transpose]
ipra_subst sharpMinorWord [subst_firstSharpMinor, subst_augMat, PTm.subst_add, subst_modLen, subst_rightKerLattice]
ipra_subst sharpMinorMat [subst_rowSelectRect, subst_augMat, PTm.subst_add, subst_sharpMinorWord]

theorem integralRect_augMat (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) :
    Γ ⊢[PRAAx] integralRect p (augMat p A k r e) (k + r) r :=
  integralRect_vcatMat p A (scaleMat (pPow p e) (identityMat r) r r) k r r hA
    (integralRect_scaleMat p (pPow p e) (identityMat r) r r hp (pPow_props p e hp).andE₁
      (integralRect_identityMat p r hp))

/-- Every nonzero maximal minor of `(A; p^e I_r)` has `p`-adic valuation at least
`modLen p (rightKerLattice p A k r e) r e`. -/
theorem sharpMinor_upper_bound (p A k r e w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hNz : Γ ⊢[PRAAx] nonzero (determinant (rowSelectMat (augMat p A k r e) (k + r) r w) r)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (modLen p (rightKerLattice p A k r e) r e))
        (value p (determinant (rowSelectMat (augMat p A k r e) (k + r) r w) r)) ⋏
      le (modLen p (rightKerLattice p A k r e) r e)
        (natVal p (determinant (rowSelectMat (augMat p A k r e) (k + r) r w) r)) := by
  let V := augMat p A k r e
  let K := rightKerLattice p A k r e
  let M := rowSelectMat V (k + r) r w
  refine .orE (zero_or_succ r) ?_ ?_
  · let Δ0 := (r ≐ zero) :: Γ
    have hr0 : Δ0 ⊢[PRAAx] r ≐ zero := Prf.hyp0
    have hK : Δ0 ⊢[PRAAx] isModLattice p K r e := isModLattice_kerLattice p (identityMat r)
      (transpose A k r) r k e hp.wk (isModLattice_id p r e hp.wk) (integralRect_transpose p A k r hA.wk)
    have hAdd0 : Δ0 ⊢[PRAAx] modLen p K r e + natVal p (determinant K r) ≐ zero :=
      (modLen_add_det_val p K r e hp.wk hK).eqTrans
        ((congrMul hr0 (.eqRefl e)).eqTrans (zero_mul e))
    have hLen0 : Δ0 ⊢[PRAAx] modLen p K r e ≐ zero :=
      le_antisymm (le_congr (.eqRefl _) hAdd0 (le_add_right _ _)) (zero_le _)
    have hD0 := rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl M) hr0))
      (determinant_zero_eq_one M)
    have hv1 := (value_one p (hp.wk : Δ0 ⊢[PRAAx] prime p)).andE₁
    have hV0 := congr_value p (determinant M r) scalarOne hp.wk hv1 hD0
    have hZeroEq : Δ0 ⊢[PRAAx] ZT.eq (ZT.ofNat (modLen p K r e)) (value p (determinant M r)) :=
      zt_eq_trans (zt_eq_ofNat_of_eq hLen0)
        (zt_eq_trans (zt_eq_symm (value_one p hp.wk).andE₂) (zt_eq_symm hV0.andE₂))
    exact .andI (zle_congr (zt_eq_symm hZeroEq) (zt_eq_refl _) (zle_refl _))
      (le_congr hLen0.eqSymm (.eqRefl _) (zero_le (natVal p (determinant M r))))
  · have hb : (r ≐ succ (pred r)) :: Γ ⊢[PRAAx] le one (k + r) :=
      le_trans (le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred r)))
        (ipra_le_add_left r k)
    let Δ := (r ≐ succ (pred r)) :: Γ
    let L := spanModLattice p A k r e
    let Rspan := rowBasisSpan p V (k + r) r
    let Rw := rowSelectMat Rspan (k + r) r w
    have hkr : Δ ⊢[PRAAx] le r (k + r) := ipra_le_add_left r k
    have hSpanEq := rowBasis_span_eq p V (k + r) r hp.wk hkr
    have hRwInt : Δ ⊢[PRAAx] integralRect p Rw r r :=
      integralRect_rowSelectMat p Rspan (k + r) r w hb
        (rowBasisSpan_integral p V (k + r) r hp.wk hkr)
    have hMFac : Δ ⊢[PRAAx] matEq M (matMul Rw L r r r) r r :=
      matEq_trans (rowSelectRect_congr_matEq hb hSpanEq)
        (matMul_rowSelectRect_left Rspan L (k + r) r r r w hb)
    have hSplit := det_val_split_mul hp.wk hMFac hNz.wk
    have hRNonneg := integral_nonnegative p Rw r hp.wk (integralMatrix_of_integralRect hRwInt)
    have hDual : Δ ⊢[PRAAx] _ := kerLattice_transpose_eq_dual_span p A k r e hp.wk hA.wk
    have hZLe : Δ ⊢[PRAAx] zle (ZT.ofNat (modLen p K r e)) (value p (determinant M r)) := by
      refine zle_congr (zt_eq_ofNat_of_eq (.eqRefl _)) (zt_eq_symm hSplit.andE₂.andE₂) ?_
      refine zle_congr (ZT.derive (by
        have eK := ZT.toZ_eq hDual.andE₂.andE₂.andE₂
        simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add] at eK ⊢
        exact eK.symm)) (zt_eq_refl _) (zle_add hRNonneg (zle_refl _))
    have hMInt : Δ ⊢[PRAAx] integralRect p M r r :=
      integralRect_rowSelectMat p V (k + r) r w hb (integralRect_augMat p A k r e hp.wk hA.wk)
    have hDInt := determinant_integral p M r hp.wk (integralMatrix_of_integralRect hMInt)
    have hNat := natVal_eq_value p (determinant M r) hp.wk hDInt hNz.wk
    exact .andI hZLe (le_of_zle_ofNat (zle_congr (zt_eq_refl _) (zt_eq_symm hNat) hZLe))

/-- Constructive sharp minor attainment: `sharpMinorWord` and `sharpMinorMat` yield a strictly
increasing row selection of `(A; p^e I_r)` with nonzero determinant whose `p`-adic valuation
equals `modLen p (rightKerLattice p A k r e) r e`. -/
theorem sharpMinor_attains (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) :
    let K := rightKerLattice p A k r e
    let w := sharpMinorWord p A k r e
    let M := sharpMinorMat p A k r e
    Γ ⊢[PRAAx] lt w (pw (k + r) r) ⋏ increasingWordBit (k + r) r w ≐ one ⋏
      nonzero (determinant M r) ⋏ natVal p (determinant M r) ≐ modLen p K r e ⋏
      ZT.eq (value p (determinant M r)) (ZT.ofNat (modLen p K r e)) := by
  intro K w M
  let V := augMat p A k r e
  let C := rowBasisCoord p V (k + r) r
  let L := spanModLattice p A k r e
  have hkr : Γ ⊢[PRAAx] le r (k + r) := ipra_le_add_left r k
  have hCInt : Γ ⊢[PRAAx] integralRect p C r (k + r) := rowBasisCoord_integral p V (k + r) r hp hkr
  have hVInt : Γ ⊢[PRAAx] integralRect p V (k + r) r := integralRect_augMat p A k r e hp hA
  have hL := isModLattice_spanModLattice p A k r e hp hA
  have hDual := kerLattice_transpose_eq_dual_span p A k r e hp hA
  have hLNz : Γ ⊢[PRAAx] nonzero (determinant L r) := hL.andE₂.andE₁
  have hLVal : Γ ⊢[PRAAx] zle (value p (determinant L r)) (ZT.ofNat (modLen p K r e)) :=
    zle_congr hDual.andE₂.andE₂.andE₂ (zt_eq_refl _) (zle_refl (ZT.ofNat (modLen p K r e)))
  have hExt := exists_rowMinor_val_le p C V (k + r) r (modLen p K r e) hp hCInt hVInt hLNz hLVal
  have hUpper := sharpMinor_upper_bound p A k r e w hp hA hExt.andE₂.andE₂.andE₁
  have hNatEq : Γ ⊢[PRAAx] natVal p (determinant M r) ≐ modLen p K r e :=
    le_antisymm hExt.andE₂.andE₂.andE₂.andE₁ hUpper.andE₂
  have hValEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant M r)) (ZT.ofNat (modLen p K r e)) :=
    zle_antisymm hExt.andE₂.andE₂.andE₂.andE₂ hUpper.andE₁
  exact .andI hExt.andE₁ (.andI hExt.andE₂.andE₁ (.andI hExt.andE₂.andE₂.andE₁ (.andI hNatEq hValEq)))

/-- Complete iPRA sharp-minor theorem (`SharpMinors.isLeast_length_matrixKernel`):
`modLen p (rightKerLattice p A k r e) r e` is both attained by `sharpMinorMat p A k r e` and a
lower bound on the `p`-adic valuation of every nonzero maximal minor of `(A; p^e I_r)`. -/
theorem sharpMinor_isLeast (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) :
    let K := rightKerLattice p A k r e
    let M := sharpMinorMat p A k r e
    Γ ⊢[PRAAx]
      (lt (sharpMinorWord p A k r e) (pw (k + r) r) ⋏
        increasingWordBit (k + r) r (sharpMinorWord p A k r e) ≐ one ⋏
        nonzero (determinant M r) ⋏
        natVal p (determinant M r) ≐ modLen p K r e ⋏
        ZT.eq (value p (determinant M r)) (ZT.ofNat (modLen p K r e))) ⋏
      .all (nonzero (determinant (rowSelectMat (Syn.shift (augMat p A k r e))
          (Syn.shift (k + r)) (Syn.shift r) (var 0)) (Syn.shift r)) ⟶
        zle (ZT.ofNat (Syn.shift (modLen p K r e)))
          (value (Syn.shift p) (determinant (rowSelectMat (Syn.shift (augMat p A k r e))
            (Syn.shift (k + r)) (Syn.shift r) (var 0)) (Syn.shift r)))) := by
  intro K M
  refine .andI (sharpMinor_attains p A k r e hp hA) (.allI (.impI ?_))
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let k₁ := Syn.shift k
  let r₁ := Syn.shift r
  let e₁ := Syn.shift e
  let Δ := nonzero (determinant (rowSelectMat (Syn.shift (augMat p A k r e))
    (Syn.shift (k + r)) (Syn.shift r) (var 0)) (Syn.shift r)) :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hA₁ : Δ ⊢[PRAAx] integralRect p₁ A₁ k₁ r₁ := by
    simpa only [Δ, p₁, A₁, k₁, r₁, Fm.shift, subst_integralRect, Syn.shift] using hA.shift.wk
  have hNz₁ : Δ ⊢[PRAAx] nonzero (determinant (rowSelectMat (augMat p₁ A₁ k₁ r₁ e₁) (k₁ + r₁) r₁ (var 0)) r₁) := by
    simpa only [Δ, p₁, A₁, k₁, r₁, e₁, Syn.shift, subst_augMat, PTm.subst_add] using Prf.hyp0
  have hBnd := (sharpMinor_upper_bound p₁ A₁ k₁ r₁ e₁ (var 0) hp₁ hA₁ hNz₁).andE₁
  simpa only [Δ, K, p₁, A₁, k₁, r₁, e₁, Syn.shift, subst_augMat, subst_modLen,
    subst_rightKerLattice, PTm.subst_add] using hBnd

/-! ## Section 2: Relation-Matrix Extraction and Block Fitting Bounds (`BlockFittingBound.lean` in iPRA) -/

/-- Exponent weakening: a `p^e₁`-module lattice (`p^{e₁} L⁻¹` integral) is also a `p^e₂`-module
lattice whenever `e₁ ≤ e₂`. -/
theorem isModLattice_weaken_exp (p B r e₁ e₂ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e₁) (hle : Γ ⊢[PRAAx] le e₁ e₂) :
    Γ ⊢[PRAAx] isModLattice p B r e₂ := by
  let s := multiply (pInvPow p e₁) (pPow p e₂)
  have hpp2 := pPow_props p e₂ hp
  have hAt : Γ ⊢[PRAAx] atLeast p (ZT.ofNat e₁) (pPow p e₂) :=
    .impI (zle_congr (zt_eq_refl _)
      (zt_eq_symm (hpp2.wk : nonzero (pPow p e₂) :: Γ ⊢[PRAAx] _).andE₂.andE₂)
      (zle_ofNat_le hle.wk))
  have hsInt : Γ ⊢[PRAAx] integral p s :=
    integral_mul_pInvPow_of_atLeast p e₁ (pPow p e₂) hp hAt
  have hScal : Γ ⊢[PRAAx] rationalEq (multiply s (pPow p e₁)) (pPow p e₂) := by
    have h1 : Γ ⊢[PRAAx] _ := rationalEq_of_eq (multiply_commutative (pInvPow p e₁) (pPow p e₂))
    have h2 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr h1 (rationalEq_refl (pPow p e₁))
    have h3 : Γ ⊢[PRAAx] _ := rationalEq_of_eq (multiply_associative (pPow p e₂) (pInvPow p e₁) (pPow p e₁))
    have h4 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_refl (pPow p e₂))
      (rationalEq_of_eq (RationalLocalModuleLength.pInvPow_mul_pPow p e₁ hp))
    have h5 : Γ ⊢[PRAAx] _ := rationalEq_trans (rationalEq_of_eq (multiply_one_right (pPow p e₂)))
      (rationalEq_recode (pPow p e₂))
    exact rationalEq_trans h2 (rationalEq_trans h3 (rationalEq_trans h4 h5))
  have hMatEq : Γ ⊢[PRAAx] matEq
      (scaleMat (pPow p e₂) (localSmithInv p B r) r r)
      (scaleMat s (scaleMat (pPow p e₁) (localSmithInv p B r) r r) r r) r r := by
    have hA : Γ ⊢[PRAAx] _ := scaleMat_scaleMat s (pPow p e₁) (localSmithInv p B r) r r
    have hB' : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq hScal (matEq_refl (localSmithInv p B r) r r)
    exact matEq_symm (matEq_trans hA hB')
  have hInvInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e₂) (localSmithInv p B r) r r) r r :=
    integralRect_congr_matEq p _ _ r r hp (wellFormedRect_scaleMat _ _ r r) hMatEq
      (integralRect_scaleMat p s (scaleMat (pPow p e₁) (localSmithInv p B r) r r) r r hp hsInt
        hB.andE₂.andE₂)
  exact .andI hB.andE₁ (.andI hB.andE₂.andE₁ hInvInt)

/-- Increasing precision `e₁ ≤ e₂` shrinks the dual span lattice:
`spanModLattice p A k r e₂ ⊆ spanModLattice p A k r e₁`. -/
theorem spanModLattice_sub_of_le (p A k r e₁ e₂ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) (hle : Γ ⊢[PRAAx] le e₁ e₂) :
    Γ ⊢[PRAAx] subModLattice p (spanModLattice p A k r e₂) (spanModLattice p A k r e₁) r := by
  let L₁ := spanModLattice p A k r e₁
  have hL₁ : Γ ⊢[PRAAx] isModLattice p L₁ r e₁ := isModLattice_spanModLattice p A k r e₁ hp hA
  have hL₁e₂ : Γ ⊢[PRAAx] isModLattice p L₁ r e₂ := isModLattice_weaken_exp p L₁ r e₁ e₂ hp hL₁ hle
  let R1 := subMat (rowBasisSpan p (vcatMat A (scaleMat (pPow p e₁) (identityMat r) r r) k r r) (k + r) r)
    zero zero k r
  have hCont := spanModLattice_contains_rows p A k r e₁ hp
  have hInv := localSmithInv_mul_right p L₁ r hp hL₁.andE₁ hL₁.andE₂.andE₁
  have hEq : Γ ⊢[PRAAx] matEq (matMul A (localSmithInv p L₁ r) k r r) R1 k r :=
    matEq_trans (matMul_congr_left (localSmithInv p L₁ r) k r r hCont.andE₂)
      (matEq_trans (matMul_assoc R1 L₁ (localSmithInv p L₁ r) k r r r)
        (matEq_trans (matMul_congr_right R1 k r r hInv) (matMul_id_right R1 k r)))
  have hAR1 : Γ ⊢[PRAAx] integralRect p (matMul A (localSmithInv p L₁ r) k r r) k r :=
    integralRect_congr_matEq p _ R1 k r hp (wellFormedRect_matMul A (localSmithInv p L₁ r) k r r)
      hEq hCont.andE₁
  exact spanModLattice_universal p A L₁ k r e₂ hp hL₁e₂ hAR1

/-- Precision monotonicity for right-kernel length:
`e₁ ≤ e₂` implies `modLen p (rightKerLattice p A k r e₁) r e₁ ≤ modLen p (rightKerLattice p A k r e₂) r e₂`. -/
theorem rightKerLattice_modLen_mono (p A k r e₁ e₂ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) (hle : Γ ⊢[PRAAx] le e₁ e₂) :
    Γ ⊢[PRAAx] le (modLen p (rightKerLattice p A k r e₁) r e₁)
      (modLen p (rightKerLattice p A k r e₂) r e₂) := by
  let L₁ := spanModLattice p A k r e₁
  let L₂ := spanModLattice p A k r e₂
  have hL₁ := isModLattice_spanModLattice p A k r e₁ hp hA
  have hL₂ := isModLattice_spanModLattice p A k r e₂ hp hA
  have hD1 := kerLattice_transpose_eq_dual_span p A k r e₁ hp hA
  have hD2 := kerLattice_transpose_eq_dual_span p A k r e₂ hp hA
  have hValLe := det_val_le_of_subModLattice hp (spanModLattice_sub_of_le p A k r e₁ e₂ hp hA hle)
    hL₂.andE₁ hL₁.andE₁ hL₂.andE₂.andE₁ hL₁.andE₂.andE₁
  exact le_congr hD1.andE₂.andE₂.andE₁.eqSymm hD2.andE₂.andE₂.andE₁.eqSymm hValLe.andE₂

/-- Left `r × k` block of `rowBasisCoord` on `augMat p A k r e`: explicit `p`-integral
row-combination coefficient matrix extracting `spanCombMat p A k r e` from the rows of `A`. -/
def spanCombCoord (p A k r e : PTm n) : PTm n :=
  subMat (rowBasisCoord p (augMat p A k r e) (k + r) r) zero zero r k

/-- Square `r × r` matrix `spanCombCoord p A k r e * A` in the `p`-integral row span of `A`
congruent to `spanModLattice p A k r e` modulo `p^e`. -/
def spanCombMat (p A k r e : PTm n) : PTm n :=
  matMul (spanCombCoord p A k r e) A r k r

ipra_subst spanCombCoord [subst_subMat, subst_rowBasisCoord, subst_augMat, PTm.subst_add, PTm.subst_zero]
ipra_subst spanCombMat [subst_matMul, subst_spanCombCoord]

theorem integralRect_spanCombCoord (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (spanCombCoord p A k r e) r k := by
  have hC := rowBasisCoord_integral p (augMat p A k r e) (k + r) r hp (ipra_le_add_left r k)
  exact integralRect_subMat p (rowBasisCoord p (augMat p A k r e) (k + r) r) zero zero r k r (k + r)
    (le_of_eq_ipra (zero_add r))
    (le_congr (zero_add k).eqSymm (.eqRefl (k + r)) (ipra_le_add_right k r)) hC

theorem integralRect_spanCombMat (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) :
    Γ ⊢[PRAAx] integralRect p (spanCombMat p A k r e) r r :=
  integralRect_matMul p (spanCombCoord p A k r e) A r k r hp
    (integralRect_spanCombCoord p A k r e hp) hA

/-- `spanCombMat p A k r e` agrees with `spanModLattice p A k r e` modulo `p^e`. -/
theorem spanCombMat_congr_spanModLattice (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] peDivRect p e (matSub (spanCombMat p A k r e) (spanModLattice p A k r e) r r) r r := by
  let V := augMat p A k r e
  let C := rowBasisCoord p V (k + r) r
  let C₁ := spanCombCoord p A k r e
  let C₂ := subMat C zero k r r
  let M := spanCombMat p A k r e
  let L := spanModLattice p A k r e
  let P := scaleMat (pPow p e) (identityMat r) r r
  let E := scaleMat (pPow p e) C₂ r r
  have hC : Γ ⊢[PRAAx] integralRect p C r (k + r) :=
    rowBasisCoord_integral p V (k + r) r hp (ipra_le_add_left r k)
  have hC₂Int : Γ ⊢[PRAAx] integralRect p C₂ r r :=
    integralRect_subMat p C zero k r r r (k + r)
      (le_of_eq_ipra (zero_add r)) (le_refl (k + r)) hC
  have hCEq : Γ ⊢[PRAAx] matEq C (hcatMat C₁ C₂ r k r) r (k + r) :=
    matEq_hcat_subMat C r k r
  have hEeq : Γ ⊢[PRAAx] matEq (matMul C₂ P r r r) E r r :=
    matEq_trans (scaleMat_mul_left (pPow p e) C₂ (identityMat r) r r r)
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_right C₂ r r))
  have hLEq : Γ ⊢[PRAAx] matEq L (matAdd M E r r) r r := by
    have h1 : Γ ⊢[PRAAx] matEq L (matMul (hcatMat C₁ C₂ r k r) V r (k + r) r) r r :=
      matMul_congr_left V r (k + r) r hCEq
    have h2 : Γ ⊢[PRAAx] matEq (matMul (hcatMat C₁ C₂ r k r) V r (k + r) r)
        (matAdd (matMul C₁ A r k r) (matMul C₂ P r r r) r r) r r :=
      matMul_hcat_vcat C₁ C₂ A P r k r r
    have h3 : Γ ⊢[PRAAx] matEq (matAdd (matMul C₁ A r k r) (matMul C₂ P r r r) r r)
        (matAdd M E r r) r r :=
      matAdd_congr_matEq (matEq_refl M r r) hEeq
    exact matEq_trans h1 (matEq_trans h2 h3)
  have hAddZero : Γ ⊢[PRAAx] matEq (matAdd E (matSub M L r r) r r) (zeroMat r r) r r := by
    have hLL : Γ ⊢[PRAAx] matEq (matAdd L (matNeg L r r) r r) (zeroMat r r) r r :=
      matAdd_neg_cancel L r r
    have hSwap : Γ ⊢[PRAAx] matEq (matAdd (matAdd M E r r) (matNeg L r r) r r)
        (matAdd E (matSub M L r r) r r) r r :=
      matEq_trans (matAdd_congr_matEq (matAdd_comm M E r r) (matEq_refl (matNeg L r r) r r))
        (matAdd_assoc E M (matNeg L r r) r r)
    exact matEq_trans (matEq_symm hSwap)
      (matEq_trans (matAdd_congr_matEq (matEq_symm hLEq) (matEq_refl (matNeg L r r) r r)) hLL)
  have hSubEq : Γ ⊢[PRAAx] matEq (matSub M L r r) (matNeg E r r) r r := by
    have p1 : Γ ⊢[PRAAx] matEq (matSub M L r r) (matAdd (zeroMat r r) (matSub M L r r) r r) r r :=
      matEq_symm (matAdd_zero_left (matSub M L r r) r r)
    have p2 : Γ ⊢[PRAAx] matEq (matAdd (zeroMat r r) (matSub M L r r) r r)
        (matAdd (matAdd (matNeg E r r) E r r) (matSub M L r r) r r) r r :=
      matAdd_congr_matEq (matEq_trans (matEq_symm (matAdd_neg_cancel E r r)) (matAdd_comm E (matNeg E r r) r r))
        (matEq_refl (matSub M L r r) r r)
    have p3 : Γ ⊢[PRAAx] matEq (matAdd (matAdd (matNeg E r r) E r r) (matSub M L r r) r r)
        (matAdd (matNeg E r r) (matAdd E (matSub M L r r) r r) r r) r r :=
      matAdd_assoc (matNeg E r r) E (matSub M L r r) r r
    have p4 : Γ ⊢[PRAAx] matEq (matAdd (matNeg E r r) (matAdd E (matSub M L r r) r r) r r)
        (matNeg E r r) r r :=
      matEq_trans (matAdd_congr_matEq (matEq_refl (matNeg E r r) r r) hAddZero)
        (matAdd_zero_right (matNeg E r r) r r)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  exact peDivRect_congr_matEq hp hSubEq
    (RationalLocalModuleLength.peDivRect_matNeg hp (peDivRect_scale_pPow hp hC₂Int))

/-- When `modLen p (rightKerLattice p A k r e) r e < e`, the row-combination matrix
`spanCombMat p A k r e` generates a `p^e`-module lattice of the same length and realizes the exact
determinant valuation `modLen p (rightKerLattice p A k r e) r e`. -/
theorem spanCombMat_det_val_eq_of_lt (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hlt : Γ ⊢[PRAAx] lt (modLen p (rightKerLattice p A k r e) r e) e) :
    let K := rightKerLattice p A k r e
    let M := spanCombMat p A k r e
    Γ ⊢[PRAAx] isModLattice p M r e ⋏
      modLen p M r e ≐ modLen p (spanModLattice p A k r e) r e ⋏
      nonzero (determinant M r) ⋏
      natVal p (determinant M r) ≐ modLen p K r e ⋏
      ZT.eq (value p (determinant M r)) (ZT.ofNat (modLen p K r e)) := by
  intro K M
  let L := spanModLattice p A k r e
  have hL := isModLattice_spanModLattice p A k r e hp hA
  have hMInt := integralRect_spanCombMat p A k r e hp hA
  have hCongr := spanCombMat_congr_spanModLattice p A k r e hp
  have hDual := kerLattice_transpose_eq_dual_span p A k r e hp hA
  have hprec : Γ ⊢[PRAAx] lt (natVal p (determinant L r)) e :=
    lt_congr hDual.andE₂.andE₂.andE₁ (.eqRefl e) hlt
  have hPE := peDivRect_modLen_eq p e M L r hp hL hMInt hCongr hprec
  have hAddM := modLen_add_det_val p M r e hp hPE.andE₁
  have hAddL := modLen_add_det_val p L r e hp hL
  have hSumEq : Γ ⊢[PRAAx]
      modLen p L r e + natVal p (determinant M r) ≐ modLen p L r e + natVal p (determinant L r) :=
    ((congrAdd hPE.andE₂ (.eqRefl (natVal p (determinant M r)))).eqSymm.eqTrans hAddM).eqTrans hAddL.eqSymm
  have hDetM_L : Γ ⊢[PRAAx] natVal p (determinant M r) ≐ natVal p (determinant L r) :=
    le_antisymm
      (le_of_add_le_add_left (le_of_eq_ipra hSumEq))
      (le_of_add_le_add_left (le_of_eq_ipra hSumEq.eqSymm))
  have hDetM_K : Γ ⊢[PRAAx] natVal p (determinant M r) ≐ modLen p K r e :=
    hDetM_L.eqTrans hDual.andE₂.andE₂.andE₁.eqSymm
  have hMDInt := determinant_integral p M r hp (integralMatrix_of_integralRect hMInt)
  have hValM_K : Γ ⊢[PRAAx] ZT.eq (value p (determinant M r)) (ZT.ofNat (modLen p K r e)) :=
    zt_eq_trans (zt_eq_symm (natVal_eq_value p (determinant M r) hp hMDInt hPE.andE₁.andE₂.andE₁))
      (zt_eq_ofNat_of_eq hDetM_K)
  exact .andI hPE.andE₁ (.andI hPE.andE₂ (.andI hPE.andE₁.andE₂.andE₁ (.andI hDetM_K hValM_K)))

/-- When `modLen p (rightKerLattice p A k r e) r e < e`, every selected row index in
`sharpMinorWord p A k r e` lies strictly in the top block `0 ..< k` (none come from `p^e I_r`). -/
theorem sharpMinor_pure_rows_of_lt (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hlt : Γ ⊢[PRAAx] lt (modLen p (rightKerLattice p A k r e) r e) e) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      lt (digit (Syn.shift (k + r)) (Syn.shift (sharpMinorWord p A k r e)) (var 0)) (Syn.shift k)) := by
  refine .allI (.impI ?_)
  let p₁ := Syn.shift p
  let A₁ := Syn.shift A
  let k₁ := Syn.shift k
  let r₁ := Syn.shift r
  let e₁ := Syn.shift e
  let w₁ := sharpMinorWord p₁ A₁ k₁ r₁ e₁
  let M₁ := sharpMinorMat p₁ A₁ k₁ r₁ e₁
  let K₁ := rightKerLattice p₁ A₁ k₁ r₁ e₁
  let i : PTm (n + 1) := var 0
  let Δ := lt i (Syn.shift r) :: Γ.map Fm.shift
  have hltR : Δ ⊢[PRAAx] lt i r₁ := Prf.hyp0
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hA₁ : Δ ⊢[PRAAx] integralRect p₁ A₁ k₁ r₁ := by
    simpa only [Δ, p₁, A₁, k₁, r₁, Fm.shift, subst_integralRect, Syn.shift] using hA.shift.wk
  have hltLen : Δ ⊢[PRAAx] lt (modLen p₁ K₁ r₁ e₁) e₁ := by
    simpa only [Δ, K₁, p₁, A₁, k₁, r₁, e₁, Fm.shift, subst_lt, subst_modLen,
      subst_rightKerLattice, Syn.shift] using hlt.shift.wk
  refine .orE (lt_or_le (digit (k₁ + r₁) w₁ i) k₁) ?_ ?_
  · simpa only [Δ, p₁, A₁, k₁, r₁, e₁, w₁, i, Syn.shift, PTm.subst_add, subst_sharpMinorWord] using
      (Prf.hyp0 : (lt (digit (k₁ + r₁) w₁ i) k₁ :: Δ) ⊢[PRAAx] _)
  · let Δle := le k₁ (digit (k₁ + r₁) w₁ i) :: Δ
    have hOneR : Δle ⊢[PRAAx] le one r₁ := by
      refine .orE (zero_or_succ r₁) ?_ ?_
      · exact .botE _ (lt_zero_absurd _ (lt_congr (.eqRefl i) Prf.hyp0 hltR.wk.wk))
      · exact le_congr (.eqRefl one) Prf.hyp0.eqSymm (Common.one_le_succ (pred r₁))
    have hOneKR : Δle ⊢[PRAAx] le one (k₁ + r₁) := le_trans hOneR (ipra_le_add_left r₁ k₁)
    have hM₁Int : Δle ⊢[PRAAx] integralRect p₁ M₁ r₁ r₁ :=
      integralRect_rowSelectMat p₁ (augMat p₁ A₁ k₁ r₁ e₁) (k₁ + r₁) r₁ w₁ hOneKR
        (integralRect_augMat p₁ A₁ k₁ r₁ e₁ hp₁.wk hA₁.wk)
    have hRowAt : Δle ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₁) ⟶
        atLeast (Syn.shift p₁) (ZT.ofNat (Syn.shift e₁))
          (cell (Syn.shift M₁) (Syn.shift i) (var 0))) := by
      refine .allI (.impI ?_)
      let p₂ := Syn.shift p₁
      let A₂ := Syn.shift A₁
      let k₂ := Syn.shift k₁
      let r₂ := Syn.shift r₁
      let e₂ := Syn.shift e₁
      let w₂ := sharpMinorWord p₂ A₂ k₂ r₂ e₂
      let M₂ := sharpMinorMat p₂ A₂ k₂ r₂ e₂
      let i₂ := Syn.shift i
      let j : PTm (n + 1 + 1) := var 0
      let Δj := lt j (Syn.shift r₁) :: Δle.map Fm.shift
      have hp₂ : Δj ⊢[PRAAx] prime p₂ := by
        simpa only [Δj, p₂, Fm.shift, subst_prime, Syn.shift] using hp₁.wk.shift.wk
      have hir₂ : Δj ⊢[PRAAx] lt i₂ r₂ := by
        simpa only [Δj, i₂, r₂, Fm.shift, subst_lt, Syn.shift] using hltR.wk.shift.wk
      have hjr₂ : Δj ⊢[PRAAx] lt j r₂ := Prf.hyp0
      have hk₂d : Δj ⊢[PRAAx] le k₂ (digit (k₂ + r₂) w₂ i₂) := by
        simpa only [Δj, k₂, r₂, w₂, w₁, i₂, p₂, A₂, e₂, Fm.shift, subst_le, subst_digit,
          PTm.subst_add, subst_sharpMinorWord, Syn.shift] using (Prf.hyp0 : Δle ⊢[PRAAx] _).shift.wk
      have hOneKR₂ : Δj ⊢[PRAAx] le one (k₂ + r₂) := by
        simpa only [Δj, k₂, r₂, Fm.shift, subst_le, subst_one, PTm.subst_add, Syn.shift] using
          hOneKR.shift.wk
      have hdLt : Δj ⊢[PRAAx] lt (digit (k₂ + r₂) w₂ i₂) (k₂ + r₂) :=
        digit_lt_of_one_le (k₂ + r₂) w₂ i₂ hOneKR₂
      have hSubIdx : Δj ⊢[PRAAx] lt (monus (digit (k₂ + r₂) w₂ i₂) k₂) r₂ := by
        have heq := eq_add_of_le hk₂d
        have hlt1 := lt_congr heq (.eqRefl (k₂ + r₂)) hdLt
        have hle1 : Δj ⊢[PRAAx] le (k₂ + succ (monus (digit (k₂ + r₂) w₂ i₂) k₂)) (k₂ + r₂) :=
          le_congr (add_succ k₂ _).eqSymm (.eqRefl (k₂ + r₂)) hlt1
        exact le_of_add_le_add_left hle1
      have hRS := rowSelectMat_at (augMat p₂ A₂ k₂ r₂ e₂) (k₂ + r₂) r₂ w₂ i₂ j hir₂ hjr₂
      have hBot := vcatMat_bot A₂ (scaleMat (pPow p₂ e₂) (identityMat r₂) r₂ r₂) k₂ r₂ r₂
        (digit (k₂ + r₂) w₂ i₂) j hk₂d hdLt hjr₂
      have hSc := scaleMat_at (pPow p₂ e₂) (identityMat r₂) r₂ r₂
        (monus (digit (k₂ + r₂) w₂ i₂) k₂) j hSubIdx hjr₂
      have hCellEq : Δj ⊢[PRAAx] rationalEq (cell M₂ i₂ j)
          (multiply (pPow p₂ e₂) (cell (identityMat r₂) (monus (digit (k₂ + r₂) w₂ i₂) k₂) j)) :=
        rationalEq_of_eq (hRS.eqTrans (hBot.eqTrans hSc))
      have hIdInt : Δj ⊢[PRAAx] integral p₂ (cell (identityMat r₂) (monus (digit (k₂ + r₂) w₂ i₂) k₂) j) :=
        integralRect_at (integralRect_identityMat p₂ r₂ hp₂) hSubIdx hjr₂
      have hPAt : Δj ⊢[PRAAx] atLeast p₂ (ZT.ofNat e₂) (pPow p₂ e₂) :=
        .impI (zle_congr (zt_eq_refl _)
          (zt_eq_symm (pPow_props p₂ e₂ (hp₂.wk : nonzero (pPow p₂ e₂) :: Δj ⊢[PRAAx] _)).andE₂.andE₂)
          (zle_refl _))
      have hIdAt := atLeast_zero_of_integral hp₂ hIdInt
      have hMulAt := atLeast_multiply hp₂ hPAt hIdAt
      have hAdd0 : Δj ⊢[PRAAx] ZT.eq (ZT.ofNat e₂ + ZT.ofNat zero) (ZT.ofNat e₂) :=
        ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero])
      have hRes := floor_of_equal p₂ _ _ (ZT.ofNat e₂) hp₂ hCellEq
        (atLeast_congr_bound (zt_eq_symm hAdd0) hMulAt)
      simpa only [Δj, M₂, M₁, p₂, A₂, k₂, r₂, e₂, i₂, Syn.shift, subst_sharpMinorMat] using hRes
    have hDetAt := atLeast_det_of_row_atLeast p₁ M₁ i r₁ e₁ hp₁.wk hM₁Int hltR.wk hRowAt
    have hAtt : Δle ⊢[PRAAx] _ := sharpMinor_attains p₁ A₁ k₁ r₁ e₁ hp₁.wk hA₁.wk
    have hZLe : Δle ⊢[PRAAx] zle (ZT.ofNat e₁) (ZT.ofNat (modLen p₁ K₁ r₁ e₁)) :=
      zle_congr (zt_eq_refl _) hAtt.andE₂.andE₂.andE₂.andE₂ (Prf.impE hDetAt hAtt.andE₂.andE₂.andE₁)
    have hELe := le_of_zle_ofNat hZLe
    exact .botE _ (lt_irrefl e₁ _ (lt_of_le_of_lt hELe hltLen.wk))

/-- Stabilization of right-kernel module length (`BlockFittingBound.lean` divisible reduction):
once `modLen p (rightKerLattice p A k r e) r e < e`, increasing precision to any `e' ≥ e` leaves
`modLen` unchanged. -/
theorem rightKerLattice_stabilizes_of_lt (p A k r e e' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hlt : Γ ⊢[PRAAx] lt (modLen p (rightKerLattice p A k r e) r e) e)
    (hle : Γ ⊢[PRAAx] le e e') :
    Γ ⊢[PRAAx] modLen p (rightKerLattice p A k r e') r e' ≐
      modLen p (rightKerLattice p A k r e) r e := by
  have hLe1 := rightKerLattice_modLen_mono p A k r e e' hp hA hle
  let C₁ := spanCombCoord p A k r e
  let M := spanCombMat p A k r e
  let L' := spanModLattice p A k r e'
  let R1' := subMat (rowBasisSpan p (vcatMat A (scaleMat (pPow p e') (identityMat r) r r) k r r) (k + r) r)
    zero zero k r
  have hSpan := spanCombMat_det_val_eq_of_lt p A k r e hp hA hlt
  have hM := hSpan.andE₁
  have hMNz := hSpan.andE₂.andE₂.andE₁
  have hMVal := hSpan.andE₂.andE₂.andE₂.andE₁
  have hCont' := spanModLattice_contains_rows p A k r e' hp
  have hC₁Int := integralRect_spanCombCoord p A k r e hp
  let F := matMul C₁ R1' r k r
  have hFInt : Γ ⊢[PRAAx] integralRect p F r r := integralRect_matMul p C₁ R1' r k r hp hC₁Int hCont'.andE₁
  have hMFac : Γ ⊢[PRAAx] matEq M (matMul F L' r r r) r r :=
    matEq_trans (matMul_congr_right C₁ r k r hCont'.andE₂) (matEq_symm (matMul_assoc C₁ R1' L' r k r r))
  have hL' := isModLattice_spanModLattice p A k r e' hp hA
  have hSub := subModLattice_of_factor hp hL'.andE₁ hL'.andE₂.andE₁ hFInt hMFac
  have hValLe := det_val_le_of_subModLattice hp hSub hM.andE₁ hL'.andE₁ hMNz hL'.andE₂.andE₁
  have hDual' := kerLattice_transpose_eq_dual_span p A k r e' hp hA
  have hLe2 : Γ ⊢[PRAAx] le (modLen p (rightKerLattice p A k r e') r e')
      (modLen p (rightKerLattice p A k r e) r e) :=
    le_congr hDual'.andE₂.andE₂.andE₁.eqSymm hMVal hValLe.andE₂
  exact le_antisymm hLe2 hLe1

/-- Constructive linear-combination Block Fitting Bound (`New.Selmer.exists_rows_addVal_det_le`):
if `modLen p (rightKerLattice p A k r e) r e ≤ b` and `b < e`, then `C := spanCombCoord p A k r e`
is `p`-integral (`r × k`) and `M := spanCombMat p A k r e = C · A` (`r × r`) is `p`-integral
with nonzero determinant and `v_p(det M) ≤ b`. -/
theorem blockFitting_comb_bound (p A k r e b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hb : Γ ⊢[PRAAx] le (modLen p (rightKerLattice p A k r e) r e) b)
    (hbe : Γ ⊢[PRAAx] lt b e) :
    let C := spanCombCoord p A k r e
    let M := spanCombMat p A k r e
    Γ ⊢[PRAAx] integralRect p C r k ⋏ integralRect p M r r ⋏ nonzero (determinant M r) ⋏
      le (natVal p (determinant M r)) b ⋏ zle (value p (determinant M r)) (ZT.ofNat b) := by
  intro C M
  have hSpan := spanCombMat_det_val_eq_of_lt p A k r e hp hA (lt_of_le_of_lt hb hbe)
  have hCInt := integralRect_spanCombCoord p A k r e hp
  have hMInt := integralRect_spanCombMat p A k r e hp hA
  have hNz := hSpan.andE₂.andE₂.andE₁
  have hNatLe : Γ ⊢[PRAAx] le (natVal p (determinant M r)) b :=
    le_congr hSpan.andE₂.andE₂.andE₂.andE₁.eqSymm (.eqRefl b) hb
  have hZLe : Γ ⊢[PRAAx] zle (value p (determinant M r)) (ZT.ofNat b) :=
    zle_congr (zt_eq_symm hSpan.andE₂.andE₂.andE₂.andE₂) (zt_eq_refl _) (zle_ofNat_le hb)
  exact .andI hCInt (.andI hMInt (.andI hNz (.andI hNatLe hZLe)))

/-- Divisible/canonical-precision form (`e = succ b`) of the Block Fitting Bound
(`New.Selmer.exists_rows_addVal_det_le_of_divisible` in finite iPRA precision):
if `modLen p (rightKerLattice p A k r (succ b)) r (succ b) ≤ b`, then `spanCombMat` at precision
`succ b` satisfies the full `b` valuation bound. -/
theorem blockFitting_comb_bound_of_succ (p A k r b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hb : Γ ⊢[PRAAx] le (modLen p (rightKerLattice p A k r (succ b)) r (succ b)) b) :
    let C := spanCombCoord p A k r (succ b)
    let M := spanCombMat p A k r (succ b)
    Γ ⊢[PRAAx] integralRect p C r k ⋏ integralRect p M r r ⋏ nonzero (determinant M r) ⋏
      le (natVal p (determinant M r)) b ⋏ zle (value p (determinant M r)) (ZT.ofNat b) :=
  blockFitting_comb_bound p A k r (succ b) b hp hA hb (lt_succ_self b)

/-- Pure row-minor Block Fitting Bound: under the hypotheses of `blockFitting_comb_bound`, the
explicitly searchable `w := firstSharpMinor p A k r b` selects an `r × r` maximal row minor
`M := rowSelectMat A k r w` directly from `A` with nonzero determinant and `v_p(det M) ≤ b`. -/
theorem blockFitting_rowMinor_bound (p A k r e b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r)
    (hb : Γ ⊢[PRAAx] le (modLen p (rightKerLattice p A k r e) r e) b)
    (hbe : Γ ⊢[PRAAx] lt b e) :
    let w := firstSharpMinor p A k r b
    let M := rowSelectMat A k r w
    Γ ⊢[PRAAx] lt w (pw k r) ⋏ increasingWordBit k r w ≐ one ⋏
      nonzero (determinant M r) ⋏ le (natVal p (determinant M r)) b ⋏
      zle (value p (determinant M r)) (ZT.ofNat b) := by
  have hComb := blockFitting_comb_bound p A k r e b hp hA hb hbe
  exact exists_rowMinor_val_le p (spanCombCoord p A k r e) A k r b hp hComb.andE₁ hA
    hComb.andE₂.andE₂.andE₁ hComb.andE₂.andE₂.andE₂.andE₂

/-! ## Section 3: Axiom Audit -/

#print axioms atLeast_det_matMul_of_rowMinors
#print axioms exists_rowMinor_val_le
#print axioms atLeast_det_of_row_atLeast
#print axioms sharpMinor_upper_bound
#print axioms sharpMinor_attains
#print axioms sharpMinor_isLeast
#print axioms isModLattice_weaken_exp
#print axioms spanModLattice_sub_of_le
#print axioms rightKerLattice_modLen_mono
#print axioms spanCombMat_congr_spanModLattice
#print axioms spanCombMat_det_val_eq_of_lt
#print axioms sharpMinor_pure_rows_of_lt
#print axioms rightKerLattice_stabilizes_of_lt
#print axioms blockFitting_comb_bound
#print axioms blockFitting_comb_bound_of_succ
#print axioms blockFitting_rowMinor_bound

end LeanProofs.IPRA.Analysis.RationalLocalSharpMinors

