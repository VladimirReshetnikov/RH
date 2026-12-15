import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLattice

/-!
# Rectangular Transpose, Coordinate-Change Invariance, Dominance, and Filtered Optimal Carry

General `p`-local rational matrix, lattice cost, coordinate-invariance, and optimal carry
theorems outside `GRH/`:

- **Section 1 (Rectangular transpose laws, clearing congruence, and quadratic form floor)**:
  `qmul_embed_comm`, `wellFormedRect_transpose`, `integralRect_transpose`,
  `transpose_congr_matEq`, `transpose_transpose`, `transpose_matMul`,
  `clearCost_congr_matEq`, `clearCost_transpose`, and
  `determinant_quadForm_ge_two_rowLatticeVal` (`2 * μ_p(T) ≤ v_p(det(Tᵀ G T))`).
- **Section 2 (Coordinate-change invariance and single-block dominance)**:
  `ratSmithInv_det_val`, `rowLatticeVal_congr_matEq`, `filteredRowCost_congr_matEq`,
  `rowLatticeVal_mul_right`, `filteredRowCost_mul_right_inv`, `auxClearCost_mul_right_inv`,
  `filteredCost_metric_change_invariance`, `filteredCost_metric_change_invariance_auto`,
  `auxClearCost_le_mul_of_scaled_integral`, `single_block_dominance`, and
  `single_block_dominance_sub`.
- **Section 3 (Filtered optimal carry and monotonicity)**:
  `optCarryMat`, `optCarryCost`, `filteredCarryMat`, `filteredCarryCost`,
  `filteredStackGain`, `optCarryMat_integral`, `optCarryMat_det_val`, `optCarryMat_clears`,
  `optCarryCost_optimal`, `filteredCarryCost_le_optCarryCost`,
  `filtered_stack_transform_integral`, `filtered_stack_det_floor`, `filtered_stack_gram_floor`,
  `filteredStackGain_monotone`, and `filteredStackGain_vcat_ge_top`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalOptimalCarry

open_ipra
open LeanProofs.IPRA (two one)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteSum (sum_congr_bounded)
open GaussianRationalMatrixFiniteSums (scalarDot scalarData scalarBody scalar_body_at
  subst_scalarData)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (scalarOne embed embed_eq_iff embed_congr embed_multiply)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantGramMatrix (determinant_transpose gramMatrix gram_matrix_floor)
open RationalDeterminantPrimeFloor (integral_nonnegative two_sided_floor)
open RationalDeterminantPrimeIntegral (integral integralMatrix)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq
  rationalEq_multiply_congr)
open RationalMatrixAlgebra (wellFormedRect wellFormedRect_intro wellFormedRect_at
  wellFormedRect_matMul subst_wellFormedRect wellFormed_congr integralRect integralRect_intro
  integralRect_at integralRect_congr_matEq integralRect_matMul integralRect_identityMat
  integralMatrix_of_integralRect subst_integralRect integral_congr matEq matEq_intro matEq_at
  matEq_refl matEq_symm matEq_trans subst_matEq matMul matMul_congr_left matMul_congr_right
  matMul_assoc matMul_id_left matMul_id_right matMul_cell_embedding subst_matMul identityMat
  determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalBlockMatrices (subMat hcatMat vcatMat integralRect_hcatMat)
open RationalPrimeValuation (nonzero value subst_value ratio subst_ratio congr_value
  value_multiply)
open RationalPrimeValuationOrder (value_one zle_refl zle_trans zle_congr zle_add zle_neg
  zle_antisymm nonzero_of_rationalEq)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_mul_left
  scaleMat_mul_right integralRect_scaleMat wellFormedRect_scaleMat ratSmithInv
  subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left)
open RationalLocalClearing (clearCost subst_clearCost colClearMat subst_colClearMat
  colClearMat_integral colClearMat_det_val colClearMat_clears colClearMat_optimal
  rowClearMat rowClearMat_integral rowClearMat_det_val rowClearMat_clears
  clearCost_le_det_val_of_left_integral)
open RationalLocalLattice (rowBasisCoord rowBasisSpan rowBasis rowLatticeVal hasFullColRank
  rowBasisCoord_integral rowBasisSpan_integral rowBasis_span_eq rowBasis_det_val
  fullColRank_of_witness rowLatticeVal_le_of_integral_comb auxClearCost filteredRowCost
  subst_filteredRowCost filteredRowBasisCoord filteredRowBasis subst_filteredRowBasis
  filteredRowBasisCoord_integral filteredRowBasis_eq_coord_T filteredRowBasis_clears_aux
  filteredRowBasis_det_val filteredRowBasis_universal_factor
  filteredRowCost_le_of_filtered_rows filteredRowCost_antitone stackColTransform
  determinant_scaleMat_ratio_val determinant_blockDiag_scale_id_val
  integralMatrix_product_of_matMul matMul_hcat_right matMul_hcat_blockDiag
  matMul_rowEmbedTop_vcat rowEmbedTop rowEmbedTop_integral)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem zt_two_mul_add (u : ZT n) : Γ ⊢[PRAAx] (ZT.ofNat two * u).eq (u + u) := by
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_add, two, one, Q.mk_succ, Q.mk_zero,
    map_add, map_one, map_zero]
  ring

private theorem zt_zle_two_mul {u v : ZT n} (h : Γ ⊢[PRAAx] zle u v) :
    Γ ⊢[PRAAx] zle (ZT.ofNat two * u) (ZT.ofNat two * v) :=
  zle_congr (zt_eq_symm (zt_two_mul_add u)) (zt_eq_symm (zt_two_mul_add v)) (zle_add h h)

private theorem natEq_of_ofNat_eq {a b : PTm n}
    (h : Γ ⊢[PRAAx] (ZT.ofNat a).eq (ZT.ofNat b)) : Γ ⊢[PRAAx] a ≐ b := by
  have h1 : Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b) :=
    zle_congr (zt_eq_refl (ZT.ofNat a)) h (zle_refl (ZT.ofNat a))
  have h2 : Γ ⊢[PRAAx] zle (ZT.ofNat b) (ZT.ofNat a) :=
    zle_congr (zt_eq_refl (ZT.ofNat b)) (zt_eq_symm h) (zle_refl (ZT.ofNat b))
  have l1 : Γ ⊢[PRAAx] le a b :=
    le_congr (LeanProofs.IPRA.add_zero a) (LeanProofs.IPRA.add_zero b) h1
  have l2 : Γ ⊢[PRAAx] le b a :=
    le_congr (LeanProofs.IPRA.add_zero b) (LeanProofs.IPRA.add_zero a) h2
  exact LeanProofs.IPRA.le_antisymm l1 l2

private theorem scaleMat_congr_matEq {s : PTm n} {A B M N : PTm n}
    (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq (scaleMat s A M N) (scaleMat s B M N) M N := by
  refine matEq_intro (scaleMat s A M N) (scaleMat s B M N) M N ?_
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M₂ N₂ := by
    simpa only [Δ, A₂, B₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using h.shift.shift.wk.wk
  have hL : Δ ⊢[PRAAx] cell (scaleMat s₂ A₂ M₂ N₂) (var 1) (var 0) ≐
      multiply s₂ (cell A₂ (var 1) (var 0)) :=
    scaleMat_at s₂ A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (scaleMat s₂ B₂ M₂ N₂) (var 1) (var 0) ≐
      multiply s₂ (cell B₂ (var 1) (var 0)) :=
    scaleMat_at s₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hc := matEq_at h₂ Prf.hyp1 Prf.hyp0
  have hmul : Δ ⊢[PRAAx] rationalEq (multiply s₂ (cell A₂ (var 1) (var 0)))
      (multiply s₂ (cell B₂ (var 1) (var 0))) :=
    rationalEq_multiply_congr (rationalEq_refl s₂) hc
  have hres := rationalEq_trans (rationalEq_of_eq hL)
    (rationalEq_trans hmul (rationalEq_of_eq hR.eqSymm))
  simpa only [Δ, s₂, A₂, B₂, M₂, N₂, Syn.shift, subst_scaleMat, subst_cell,
    Syn.subst_var] using hres

private theorem det_val_mul_right {p A B m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul A B m m m) m) ⋏
      ZT.eq (value p (determinant (matMul A B m m m) m))
        (value p (determinant A m) + value p (determinant B m)) := by
  have hdetEq := determinant_matMul (Γ := Γ) A B m
  have hmul := value_multiply p (determinant A m) (determinant B m) hp hA hB
  have hc := congr_value p (determinant (matMul A B m m m) m)
    (multiply (determinant A m) (determinant B m)) hp hmul.andE₁ hdetEq
  refine .andI hc.andE₁ (ZT.derive ?_)
  have e1 := ZT.toZ_eq hc.andE₂
  have e2 := ZT.toZ_eq hmul.andE₂
  simp only [ZT.toZ_add] at e2 ⊢
  exact e1.trans e2

private theorem det_val_of_matEq {p A B m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hAB : Γ ⊢[PRAAx] matEq A B m m)
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏
      ZT.eq (value p (determinant A m)) (value p (determinant B m)) :=
  congr_value p (determinant A m) (determinant B m) hp hB (determinant_congr_matEq A B m hAB)

private theorem det_val_split_mul {p P A B m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hEq : Γ ⊢[PRAAx] matEq P (matMul A B m m m) m m)
    (hP : Γ ⊢[PRAAx] nonzero (determinant P m)) :
    Γ ⊢[PRAAx] (nonzero (determinant A m) ⋏ nonzero (determinant B m)) ⋏
      ZT.eq (value p (determinant P m))
        (value p (determinant A m) + value p (determinant B m)) := by
  have hReq := rationalEq_trans (determinant_congr_matEq P (matMul A B m m m) m hEq)
    (determinant_matMul A B m)
  have hmulNz : Γ ⊢[PRAAx] nonzero (multiply (determinant A m) (determinant B m)) :=
    nonzero_of_rationalEq hP (rationalEq_symm hReq)
  have hAB : Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ nonzero (determinant B m) :=
    (nonzero_multiply_iff (determinant A m) (determinant B m)).iffMp hmulNz
  have hmul := value_multiply p (determinant A m) (determinant B m) hp hAB.andE₁ hAB.andE₂
  have hc := congr_value p (determinant P m) (multiply (determinant A m) (determinant B m))
    hp hmul.andE₁ hReq
  refine .andI hAB (ZT.derive ?_)
  have e1 := ZT.toZ_eq hc.andE₂
  have e2 := ZT.toZ_eq hmul.andE₂
  simp only [ZT.toZ_add] at e2 ⊢
  exact e1.trans e2

/-! ## Section 1: Rectangular transpose laws, clearing congruence, and quadratic form floor -/

/-- Embedded scalar multiplication is commutative. -/
theorem qmul_embed_comm (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (embed a) (embed b) ≐ qmul (embed b) (embed a) :=
  (embed_multiply a b).eqSymm.eqTrans
    ((embed_congr (multiply_commutative a b)).eqTrans (embed_multiply b a))

/-- Transposing a well-formed `M × N` matrix yields a well-formed `N × M` matrix. -/
theorem wellFormedRect_transpose (A M N : PTm n)
    (hA : Γ ⊢[PRAAx] wellFormedRect A M N) :
    Γ ⊢[PRAAx] wellFormedRect (transpose A M N) N M := by
  refine wellFormedRect_intro (transpose A M N) N M ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] wellFormedRect A₂ M₂ N₂ := by
    simpa only [Δ, A₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_wellFormedRect, Syn.shift] using hA.shift.shift.wk.wk
  have hcell : Δ ⊢[PRAAx] cell (transpose A₂ M₂ N₂) (var 1) (var 0) ≐ cell A₂ (var 0) (var 1) :=
    transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hw := wellFormedRect_at hA₂ Prf.hyp0 Prf.hyp1
  simpa only [Δ, A₂, M₂, N₂, Syn.shift, subst_transpose, subst_cell, Syn.subst_var] using
    wellFormed_congr hcell hw

/-- Transposing a `p`-integral `M × N` matrix yields a `p`-integral `N × M` matrix. -/
theorem integralRect_transpose (p A M N : PTm n)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p (transpose A M N) N M := by
  refine integralRect_intro p (transpose A M N) N M ?_
  let p₂ := Syn.shift (Syn.shift p)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M₂ N₂ := by
    simpa only [Δ, p₂, A₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hcell : Δ ⊢[PRAAx] cell (transpose A₂ M₂ N₂) (var 1) (var 0) ≐ cell A₂ (var 0) (var 1) :=
    transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hi := integralRect_at hA₂ Prf.hyp0 Prf.hyp1
  simpa only [Δ, p₂, A₂, M₂, N₂, Syn.shift, subst_transpose, subst_cell, Syn.subst_var] using
    integral_congr (.eqRefl p₂) hcell.eqSymm hi

/-- Rectangular matrix equality is preserved by `transpose`. -/
theorem transpose_congr_matEq {A B M N : PTm n} (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq (transpose A M N) (transpose B M N) N M := by
  refine matEq_intro (transpose A M N) (transpose B M N) N M ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M₂ N₂ := by
    simpa only [Δ, A₂, B₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using h.shift.shift.wk.wk
  have hL : Δ ⊢[PRAAx] cell (transpose A₂ M₂ N₂) (var 1) (var 0) ≐ cell A₂ (var 0) (var 1) :=
    transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (transpose B₂ M₂ N₂) (var 1) (var 0) ≐ cell B₂ (var 0) (var 1) :=
    transpose_lookup B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hres := rationalEq_trans (rationalEq_of_eq hL)
    (rationalEq_trans (matEq_at h₂ Prf.hyp0 Prf.hyp1) (rationalEq_of_eq hR.eqSymm))
  simpa only [Δ, A₂, B₂, M₂, N₂, Syn.shift, subst_transpose, subst_cell, Syn.subst_var] using hres

/-- Double transpose recovers the original rectangular matrix entries. -/
theorem transpose_transpose (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (transpose A M N) N M) A M N := by
  refine matEq_intro (transpose (transpose A M N) N M) A M N ?_
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] cell (transpose (transpose A₂ M₂ N₂) N₂ M₂) (var 1) (var 0) ≐
      cell (transpose A₂ M₂ N₂) (var 0) (var 1) :=
    transpose_lookup (transpose A₂ M₂ N₂) N₂ M₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have h2 : Δ ⊢[PRAAx] cell (transpose A₂ M₂ N₂) (var 0) (var 1) ≐ cell A₂ (var 1) (var 0) :=
    transpose_lookup A₂ M₂ N₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1
  simpa only [Δ, A₂, M₂, N₂, Syn.shift, subst_transpose, subst_cell, Syn.subst_var] using
    rationalEq_of_eq (h1.eqTrans h2)

/-- Rectangular transpose reverses matrix multiplication: `(A · B)ᵀ = Bᵀ · Aᵀ`. -/
theorem transpose_matMul (A B M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (matMul A B M K N) M N)
      (matMul (transpose B K N) (transpose A M K) N K M) N M := by
  refine matEq_intro (transpose (matMul A B M K N) M N)
    (matMul (transpose B K N) (transpose A M K) N K M) N M ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let K₂ := Syn.shift (Syn.shift K)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt (var 1) N₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) M₂ := Prf.hyp0
  have hL1 : Δ ⊢[PRAAx] embed (cell (transpose (matMul A₂ B₂ M₂ K₂ N₂) M₂ N₂) (var 1) (var 0)) ≐
      embed (cell (matMul A₂ B₂ M₂ K₂ N₂) (var 0) (var 1)) :=
    embed_congr (transpose_lookup (matMul A₂ B₂ M₂ K₂ N₂) M₂ N₂ (var 1) (var 0) hi hj)
  have hL2 : Δ ⊢[PRAAx] embed (cell (matMul A₂ B₂ M₂ K₂ N₂) (var 0) (var 1)) ≐
      scalarDot (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) K₂ (var 0) (var 1) :=
    matMul_cell_embedding (Γ := Δ) A₂ B₂ M₂ K₂ N₂ (var 0) (var 1) hj hi
  have hR1 : Δ ⊢[PRAAx] embed (cell (matMul (transpose B₂ K₂ N₂) (transpose A₂ M₂ K₂) N₂ K₂ M₂)
      (var 1) (var 0)) ≐
      scalarDot (matrix (transpose B₂ K₂ N₂) N₂ K₂) (matrix (transpose A₂ M₂ K₂) K₂ M₂) K₂
        (var 1) (var 0) :=
    matMul_cell_embedding (Γ := Δ) (transpose B₂ K₂ N₂) (transpose A₂ M₂ K₂)
      N₂ K₂ M₂ (var 1) (var 0) hi hj
  have hDot : Δ ⊢[PRAAx] scalarDot (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) K₂ (var 0) (var 1) ≐
      scalarDot (matrix (transpose B₂ K₂ N₂) N₂ K₂) (matrix (transpose A₂ M₂ K₂) K₂ M₂) K₂
        (var 1) (var 0) := by
    change Δ ⊢[PRAAx]
      GaussianRationalFiniteSum.sum scalarBody K₂
        (scalarData (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) (var 0) (var 1)) ≐
      GaussianRationalFiniteSum.sum scalarBody K₂
        (scalarData (matrix (transpose B₂ K₂ N₂) N₂ K₂)
          (matrix (transpose A₂ M₂ K₂) K₂ M₂) (var 1) (var 0))
    refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody K₂
      (scalarData (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) (var 0) (var 1))
      (scalarData (matrix (transpose B₂ K₂ N₂) N₂ K₂)
        (matrix (transpose A₂ M₂ K₂) K₂ M₂) (var 1) (var 0)) ?_
    refine .allI (.impI ?_)
    let A₃ := Syn.shift A₂
    let B₃ := Syn.shift B₂
    let M₃ := Syn.shift M₂
    let K₃ := Syn.shift K₂
    let N₃ := Syn.shift N₂
    let Δ' := lt (var 0) K₃ :: Δ.map Fm.shift
    have fz : Fin.succ (0 : Fin (n + 1 + 1)) = (1 : Fin (n + 1 + 1 + 1)) := rfl
    have fo : Fin.succ (1 : Fin (n + 1 + 1)) = (2 : Fin (n + 1 + 1 + 1)) := rfl
    have hk : Δ' ⊢[PRAAx] lt (var 0) K₃ := Prf.hyp0
    have hi₃ : Δ' ⊢[PRAAx] lt (var 2) N₃ := by
      simpa only [Δ', N₃, Fm.shift, subst_lt, Syn.subst_var, fo, Syn.shift] using hi.shift.wk
    have hj₃ : Δ' ⊢[PRAAx] lt (var 1) M₃ := by
      simpa only [Δ', M₃, Fm.shift, subst_lt, Syn.subst_var, fz, Syn.shift] using hj.shift.wk
    have hbL : Δ' ⊢[PRAAx] inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) (var 0) (var 1))) ≐
        qmul (embed (cell A₃ (var 1) (var 0))) (embed (cell B₃ (var 0) (var 2))) := by
      have ha : Δ' ⊢[PRAAx] inst2 scalarBody (var 0)
          (scalarData (matrix A₃ M₃ K₃) (matrix B₃ K₃ N₃) (var 1) (var 2)) ≐
          qmul (cell (matrix A₃ M₃ K₃) (var 1) (var 0))
            (cell (matrix B₃ K₃ N₃) (var 0) (var 2)) :=
        scalar_body_at (matrix A₃ M₃ K₃) (matrix B₃ K₃ N₃) (var 1) (var 2) (var 0)
      have ha' : Δ' ⊢[PRAAx] inst2 scalarBody (var 0)
          (Syn.shift (scalarData (matrix A₂ M₂ K₂) (matrix B₂ K₂ N₂) (var 0) (var 1))) ≐
          qmul (cell (matrix A₃ M₃ K₃) (var 1) (var 0))
            (cell (matrix B₃ K₃ N₃) (var 0) (var 2)) := by
        simpa only [A₃, B₃, M₃, K₃, N₃, Syn.shift, subst_scalarData, subst_matrix,
          Syn.subst_var, fz, fo] using ha
      have hm1 := matrix_lookup A₃ M₃ K₃ (var 1) (var 0) hj₃ hk
      have hm2 := matrix_lookup B₃ K₃ N₃ (var 0) (var 2) hk hi₃
      exact ha'.eqTrans (GaussianRationalSyntheticDivision.qmul_congr hm1 hm2)
    have hbR : Δ' ⊢[PRAAx] inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (transpose B₂ K₂ N₂) N₂ K₂)
          (matrix (transpose A₂ M₂ K₂) K₂ M₂) (var 1) (var 0))) ≐
        qmul (embed (cell B₃ (var 0) (var 2))) (embed (cell A₃ (var 1) (var 0))) := by
      have ha : Δ' ⊢[PRAAx] inst2 scalarBody (var 0)
          (scalarData (matrix (transpose B₃ K₃ N₃) N₃ K₃)
            (matrix (transpose A₃ M₃ K₃) K₃ M₃) (var 2) (var 1)) ≐
          qmul (cell (matrix (transpose B₃ K₃ N₃) N₃ K₃) (var 2) (var 0))
            (cell (matrix (transpose A₃ M₃ K₃) K₃ M₃) (var 0) (var 1)) :=
        scalar_body_at (matrix (transpose B₃ K₃ N₃) N₃ K₃)
          (matrix (transpose A₃ M₃ K₃) K₃ M₃) (var 2) (var 1) (var 0)
      have ha' : Δ' ⊢[PRAAx] inst2 scalarBody (var 0)
          (Syn.shift (scalarData (matrix (transpose B₂ K₂ N₂) N₂ K₂)
            (matrix (transpose A₂ M₂ K₂) K₂ M₂) (var 1) (var 0))) ≐
          qmul (cell (matrix (transpose B₃ K₃ N₃) N₃ K₃) (var 2) (var 0))
            (cell (matrix (transpose A₃ M₃ K₃) K₃ M₃) (var 0) (var 1)) := by
        simpa only [A₃, B₃, M₃, K₃, N₃, Syn.shift, subst_scalarData, subst_matrix,
          subst_transpose, Syn.subst_var, fz, fo] using ha
      have hm1 := (matrix_lookup (transpose B₃ K₃ N₃) N₃ K₃ (var 2) (var 0) hi₃ hk).eqTrans
        (embed_congr (transpose_lookup B₃ K₃ N₃ (var 2) (var 0) hi₃ hk))
      have hm2 := (matrix_lookup (transpose A₃ M₃ K₃) K₃ M₃ (var 0) (var 1) hk hj₃).eqTrans
        (embed_congr (transpose_lookup A₃ M₃ K₃ (var 0) (var 1) hk hj₃))
      exact ha'.eqTrans (GaussianRationalSyntheticDivision.qmul_congr hm1 hm2)
    have hcomm := qmul_embed_comm (Γ := Δ') (cell A₃ (var 1) (var 0)) (cell B₃ (var 0) (var 2))
    simpa only [Δ', K₃, Syn.shift] using hbL.eqTrans (hcomm.eqTrans hbR.eqSymm)
  have hEmbed : Δ ⊢[PRAAx]
      embed (cell (transpose (matMul A₂ B₂ M₂ K₂ N₂) M₂ N₂) (var 1) (var 0)) ≐
      embed (cell (matMul (transpose B₂ K₂ N₂) (transpose A₂ M₂ K₂) N₂ K₂ M₂) (var 1) (var 0)) :=
    hL1.eqTrans (hL2.eqTrans (hDot.eqTrans hR1.eqSymm))
  have hRat := (embed_eq_iff _ _).iffMp hEmbed
  simpa only [Δ, A₂, B₂, M₂, K₂, N₂, Syn.shift, subst_transpose, subst_matMul, subst_cell,
    Syn.subst_var] using hRat

/-- `clearCost` is invariant under rectangular matrix equality `matEq`. -/
theorem clearCost_congr_matEq (p A B M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] clearCost p A M N ≐ clearCost p B M N := by
  have leq (X Y : PTm n) (hXY : Γ ⊢[PRAAx] matEq X Y M N) :
      Γ ⊢[PRAAx] le (clearCost p X M N) (clearCost p Y M N) := by
    let K := colClearMat p Y M N
    have hKInt := colClearMat_integral p Y M N hp
    have hKVal := colClearMat_det_val p Y M N hp
    have hKClears := colClearMat_clears p Y M N hp
    have hProdEq := matMul_congr_left K M N N hXY
    have hProdInt := integralRect_congr_matEq p (matMul X K M N N) (matMul Y K M N N) M N hp
      (wellFormedRect_matMul X K M N N) hProdEq hKClears
    have hOpt := colClearMat_optimal p X K M N hp hKInt hKVal.andE₁ hProdInt
    have hz : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p X M N)) (ZT.ofNat (clearCost p Y M N)) :=
      zle_congr (zt_eq_refl _) hKVal.andE₂ hOpt
    exact le_congr (LeanProofs.IPRA.add_zero _) (LeanProofs.IPRA.add_zero _) hz
  exact LeanProofs.IPRA.le_antisymm (leq A B h) (leq B A (matEq_symm h))

/-- `clearCost` is invariant under matrix transpose. -/
theorem clearCost_transpose (p A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] clearCost p (transpose A M N) N M ≐ clearCost p A M N := by
  have half : ∀ X R C,
      Γ ⊢[PRAAx] le (clearCost p (transpose X R C) C R) (clearCost p X R C) := by
    intro X R C
    let L := rowClearMat p X R C
    have hLInt := rowClearMat_integral p X R C hp
    have hLVal := rowClearMat_det_val p X R C hp
    have hLClears := rowClearMat_clears p X R C hp
    have hLTInt := integralRect_transpose p L R R hLInt
    have hLdetEq : Γ ⊢[PRAAx] rationalEq (determinant (transpose L R R) R) (determinant L R) :=
      determinant_transpose L R
    have hLTVal := congr_value p (determinant (transpose L R R) R) (determinant L R) hp
      hLVal.andE₁ hLdetEq
    have hProdEq : Γ ⊢[PRAAx] matEq (matMul (transpose X R C) (transpose L R R) C R R)
        (transpose (matMul L X R R C) R C) C R :=
      matEq_symm (transpose_matMul (Γ := Γ) L X R R C)
    have hProdInt := integralRect_congr_matEq p
      (matMul (transpose X R C) (transpose L R R) C R R)
      (transpose (matMul L X R R C) R C) C R hp
      (wellFormedRect_matMul (transpose X R C) (transpose L R R) C R R)
      hProdEq (integralRect_transpose p (matMul L X R R C) R C hLClears)
    have hOpt := colClearMat_optimal p (transpose X R C) (transpose L R R) C R hp
      hLTInt hLTVal.andE₁ hProdInt
    have hz : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p (transpose X R C) C R))
        (ZT.ofNat (clearCost p X R C)) :=
      zle_congr (zt_eq_refl _) (zt_eq_trans hLTVal.andE₂ hLVal.andE₂) hOpt
    exact le_congr (LeanProofs.IPRA.add_zero _) (LeanProofs.IPRA.add_zero _) hz
  have h1 := half A M N
  have h2 := LeanProofs.IPRA.le_congr (clearCost_congr_matEq p (transpose (transpose A M N) N M) A M N
      hp (transpose_transpose A M N)) (.eqRefl _) (half (transpose A M N) N M)
  exact LeanProofs.IPRA.le_antisymm h1 h2

/-- If `G` is `M × M` `p`-integral and `Tᵀ G T` is nonsingular for `N ≤ M`, then `T` has
full `p`-local column rank and `2 * rowLatticeVal p T M N ≤ value p (det (Tᵀ G T))`. -/
theorem determinant_quadForm_ge_two_rowLatticeVal (p G T M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hG : Γ ⊢[PRAAx] integralRect p G M M)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul (transpose T M N) G N M M) T N M N) N)) :
    Γ ⊢[PRAAx] hasFullColRank p T M N ⋏
      zle (ZT.ofNat two * rowLatticeVal p T M N)
        (value p (determinant (matMul (matMul (transpose T M N) G N M M) T N M N) N)) := by
  let S := rowBasisSpan p T M N
  let R := rowBasis p T M N
  let Q := matMul (matMul (transpose T M N) G N M M) T N M N
  let K := matMul (matMul (transpose S M N) G N M M) S N M N
  have hSpan := rowBasis_span_eq p T M N hp hNM
  have hSInt := rowBasisSpan_integral p T M N hp hNM
  have hTTrans : Γ ⊢[PRAAx] matEq (transpose T M N)
      (matMul (transpose R N N) (transpose S M N) N N M) N M :=
    matEq_trans (transpose_congr_matEq hSpan) (transpose_matMul S R M N N)
  have hQ_eq : Γ ⊢[PRAAx] matEq Q (matMul (matMul (transpose R N N) K N N N) R N N N) N N := by
    have step1 : Γ ⊢[PRAAx] matEq Q
        (matMul (matMul (matMul (transpose R N N) (transpose S M N) N N M) G N M M)
          (matMul S R M N N) N M N) N N :=
      matEq_trans (matMul_congr_left T N M N (matMul_congr_left G N M M hTTrans))
        (matMul_congr_right (matMul (matMul (transpose R N N) (transpose S M N) N N M) G N M M)
          N M N hSpan)
    have step2 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose R N N) (transpose S M N) N N M) G N M M)
        (matMul (transpose R N N) (matMul (transpose S M N) G N M M) N N M) N M :=
      matMul_assoc (transpose R N N) (transpose S M N) G N N M M
    have step3 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose R N N) (matMul (transpose S M N) G N M M) N N M)
          (matMul S R M N N) N M N)
        (matMul (matMul (matMul (transpose R N N) (matMul (transpose S M N) G N M M) N N M)
          S N M N) R N N N) N N :=
      matEq_symm (matMul_assoc
        (matMul (transpose R N N) (matMul (transpose S M N) G N M M) N N M) S R N M N N)
    have step4 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose R N N) (matMul (transpose S M N) G N M M) N N M) S N M N)
        (matMul (transpose R N N) K N N N) N N :=
      matMul_assoc (transpose R N N) (matMul (transpose S M N) G N M M) S N N M N
    exact matEq_trans step1
      (matEq_trans (matMul_congr_left (matMul S R M N N) N M N step2)
        (matEq_trans step3 (matMul_congr_left R N N N step4)))
  have hSplit1 := det_val_split_mul hp hQ_eq hdet
  have hNzRK := hSplit1.andE₁.andE₁
  have hNzR := hSplit1.andE₁.andE₂
  have hSplit2 := det_val_split_mul hp (matEq_refl (matMul (transpose R N N) K N N N) N N) hNzRK
  have hNzRT := hSplit2.andE₁.andE₁
  have hNzK := hSplit2.andE₁.andE₂
  have hrank : Γ ⊢[PRAAx] hasFullColRank p T M N :=
    fullColRank_of_witness p T (rowBasisCoord p T M N) M N hp hNM
      (rowBasisCoord_integral p T M N hp hNM) hNzR
  have hRVal := (rowBasis_det_val p T M N hp hNM hrank).andE₂
  have hRTVal := congr_value p (determinant (transpose R N N) N) (determinant R N) hp hNzR
    (determinant_transpose R N)
  have hKInt : Γ ⊢[PRAAx] integralRect p K N N :=
    integralRect_matMul p (matMul (transpose S M N) G N M M) S N M N hp
      (integralRect_matMul p (transpose S M N) G N M M hp
        (integralRect_transpose p S M N hSInt) hG) hSInt
  have hKNonneg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant K N)) :=
    integral_nonnegative p K N hp (integralMatrix_of_integralRect hKInt)
  have hSumLe : Γ ⊢[PRAAx] zle (rowLatticeVal p T M N + rowLatticeVal p T M N)
      (value p (determinant Q N)) := by
    refine zle_congr ?_ ?_ (zle_add (zle_refl (rowLatticeVal p T M N + rowLatticeVal p T M N)) hKNonneg)
    · apply ZT.derive
      simp only [ZT.toZ_add, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero]
      ring
    · apply ZT.derive
      have eQ := ZT.toZ_eq hSplit1.andE₂
      have eRK := ZT.toZ_eq hSplit2.andE₂
      have eR := ZT.toZ_eq hRVal
      have eRT := ZT.toZ_eq hRTVal.andE₂
      simp only [ZT.toZ_add] at eQ eRK ⊢
      rw [eQ, eRK, eRT, eR]
      ring
  exact .andI hrank (zle_congr (zt_eq_symm (zt_two_mul_add (rowLatticeVal p T M N))) (zt_eq_refl _) hSumLe)

/-! ## Section 2: Coordinate-change invariance and single-block dominance -/

/-- Determinant valuation of the constructive `p`-local inverse `ratSmithInv p A m`. -/
theorem ratSmithInv_det_val (p A m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] nonzero (determinant (ratSmithInv p A m) m) ⋏
      ZT.eq (value p (determinant (ratSmithInv p A m) m)) (-(value p (determinant A m))) := by
  have hId := ratSmithInv_mul_right p A m hp hdet
  have hDetOne : Γ ⊢[PRAAx] rationalEq (multiply (determinant A m) (determinant (ratSmithInv p A m) m))
      scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul A (ratSmithInv p A m) m))
      (rationalEq_trans (determinant_congr_matEq _ (identityMat m) m hId) (determinant_identityMat m))
  have hOne := value_one p hp
  have hProdNz : Γ ⊢[PRAAx] nonzero (multiply (determinant A m) (determinant (ratSmithInv p A m) m)) :=
    nonzero_of_rationalEq hOne.andE₁ hDetOne
  have hInvNz : Γ ⊢[PRAAx] nonzero (determinant (ratSmithInv p A m) m) :=
    ((nonzero_multiply_iff (determinant A m) (determinant (ratSmithInv p A m) m)).iffMp hProdNz).andE₂
  have hmul := value_multiply p (determinant A m) (determinant (ratSmithInv p A m) m) hp hdet hInvNz
  have hc := congr_value p (multiply (determinant A m) (determinant (ratSmithInv p A m) m))
    scalarOne hp hOne.andE₁ hDetOne
  refine .andI hInvNz (ZT.derive ?_)
  have em := ZT.toZ_eq hmul.andE₂
  have ec := ZT.toZ_eq hc.andE₂
  have eo := ZT.toZ_eq hOne.andE₂
  have e0 : ZT.toZ Γ (ZT.ofNat zero) = 0 := by
    simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]
  simp only [ZT.toZ_neg, ZT.toZ_add, e0] at em eo ⊢
  linear_combination ec - em + eo

/-- `rowLatticeVal` and `hasFullColRank` are invariant under rectangular `matEq`. -/
theorem rowLatticeVal_congr_matEq (p T1 T2 M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (heq : Γ ⊢[PRAAx] matEq T1 T2 M N)
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M N) :
    Γ ⊢[PRAAx] hasFullColRank p T2 M N ⋏
      ZT.eq (rowLatticeVal p T1 M N) (rowLatticeVal p T2 M N) := by
  have half (A B : PTm n) (hAB : Γ ⊢[PRAAx] matEq A B M N)
      (hrankA : Γ ⊢[PRAAx] hasFullColRank p A M N) :
      Γ ⊢[PRAAx] hasFullColRank p B M N ⋏
        zle (rowLatticeVal p B M N) (rowLatticeVal p A M N) := by
    let C := rowBasisCoord p A M N
    have hCInt := rowBasisCoord_integral p A M N hp hNM
    have hADet := rowBasis_det_val p A M N hp hNM hrankA
    have hProdEq := matMul_congr_right C N M N hAB
    have hProdDet := det_val_of_matEq hp (matEq_symm hProdEq) hADet.andE₁
    have hBound := rowLatticeVal_le_of_integral_comb p B C M N hp hNM hCInt hProdDet.andE₁
    refine .andI hBound.andE₁ (zle_congr (zt_eq_refl _) ?_ hBound.andE₂)
    exact zt_eq_trans hProdDet.andE₂ hADet.andE₂
  have f12 := half T1 T2 heq hrank1
  have f21 := half T2 T1 (matEq_symm heq) f12.andE₁
  exact .andI f12.andE₁ (zle_antisymm f21.andE₂ f12.andE₂)

/-- `filteredRowCost` and `hasFullColRank` are invariant under rectangular `matEq`. -/
theorem filteredRowCost_congr_matEq (p T1 T2 Z1 Z2 M N c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hT : Γ ⊢[PRAAx] matEq T1 T2 M N) (hZ : Γ ⊢[PRAAx] matEq Z1 Z2 N c)
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M N) :
    Γ ⊢[PRAAx] hasFullColRank p T2 M N ⋏
      ZT.eq (filteredRowCost p T1 Z1 M N c) (filteredRowCost p T2 Z2 M N c) := by
  have half (A1 A2 B1 B2 : PTm n)
      (hA : Γ ⊢[PRAAx] matEq A1 A2 M N) (hB : Γ ⊢[PRAAx] matEq B1 B2 N c)
      (hrankA : Γ ⊢[PRAAx] hasFullColRank p A1 M N) :
      Γ ⊢[PRAAx] hasFullColRank p A2 M N ⋏
        zle (filteredRowCost p A2 B2 M N c) (filteredRowCost p A1 B1 M N c) := by
    let C := filteredRowBasisCoord p A1 B1 M N c
    let D := filteredRowBasis p A1 B1 M N c
    have hCInt := filteredRowBasisCoord_integral p A1 B1 M N c hp hNM
    have hDDet := filteredRowBasis_det_val p A1 B1 M N c hp hNM hrankA
    have hDeq : Γ ⊢[PRAAx] matEq D (matMul C A1 N M N) N N :=
      filteredRowBasis_eq_coord_T (Γ := Γ) p A1 B1 M N c
    have hDClears := filteredRowBasis_clears_aux p A1 B1 M N c hp
    have hCT2_eq : Γ ⊢[PRAAx] matEq (matMul C A2 N M N) D N N :=
      matEq_trans (matMul_congr_right C N M N (matEq_symm hA)) (matEq_symm hDeq)
    have hCT2Det := det_val_of_matEq hp hCT2_eq hDDet.andE₁
    have hCT2Z2_eq : Γ ⊢[PRAAx] matEq (matMul (matMul C A2 N M N) B2 N N c)
        (matMul D B1 N N c) N c :=
      matEq_trans (matMul_congr_left B2 N N c hCT2_eq) (matMul_congr_right D N N c (matEq_symm hB))
    have hCT2Z2_int := integralRect_congr_matEq p (matMul (matMul C A2 N M N) B2 N N c)
      (matMul D B1 N N c) N c hp (wellFormedRect_matMul (matMul C A2 N M N) B2 N N c)
      hCT2Z2_eq hDClears
    have hBound := filteredRowCost_le_of_filtered_rows p A2 B2 C M N c hp hNM hCInt hCT2Z2_int
      hCT2Det.andE₁
    refine .andI hBound.andE₁ (zle_congr (zt_eq_refl _) ?_ hBound.andE₂)
    exact zt_eq_trans hCT2Det.andE₂ hDDet.andE₂
  have f12 := half T1 T2 Z1 Z2 hT hZ hrank1
  have f21 := half T2 T1 Z2 Z1 (matEq_symm hT) (matEq_symm hZ) f12.andE₁
  exact .andI f12.andE₁ (zle_antisymm f21.andE₂ f12.andE₂)

/-- Right-multiplying `T` (`M × N`) by an invertible `N × N` matrix `E` shifts `rowLatticeVal`
by `value p (determinant E N)`. -/
theorem rowLatticeVal_mul_right (p T E M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E N)) :
    Γ ⊢[PRAAx] hasFullColRank p (matMul T E M N N) M N ⋏
      ZT.eq (rowLatticeVal p (matMul T E M N N) M N)
        (rowLatticeVal p T M N + value p (determinant E N)) := by
  let TE := matMul T E M N N
  let Einv := ratSmithInv p E N
  let C := rowBasisCoord p T M N
  let D := rowBasis p T M N
  have hCInt := rowBasisCoord_integral p T M N hp hNM
  have hDDet := rowBasis_det_val p T M N hp hNM hrank
  have hCTEEq : Γ ⊢[PRAAx] matEq (matMul C TE N M N) (matMul D E N N N) N N :=
    matEq_symm (matMul_assoc C T E N M N N)
  have hDEVal := det_val_mul_right hp hDDet.andE₁ hdetE
  have hCTEVal := det_val_of_matEq hp hCTEEq hDEVal.andE₁
  have hUpper := rowLatticeVal_le_of_integral_comb p TE C M N hp hNM hCInt hCTEVal.andE₁
  have hrankTE := hUpper.andE₁
  let C' := rowBasisCoord p TE M N
  let D' := rowBasis p TE M N
  have hC'Int := rowBasisCoord_integral p TE M N hp hNM
  have hD'Det := rowBasis_det_val p TE M N hp hNM hrankTE
  have hEinvVal := ratSmithInv_det_val p E N hp hdetE
  have hTEInv_eq : Γ ⊢[PRAAx] matEq (matMul TE Einv M N N) T M N :=
    matEq_trans (matMul_assoc T E Einv M N N N)
      (matEq_trans (matMul_congr_right T M N N (ratSmithInv_mul_right p E N hp hdetE))
        (matMul_id_right T M N))
  have hC'T_eq : Γ ⊢[PRAAx] matEq (matMul C' T N M N) (matMul D' Einv N N N) N N :=
    matEq_trans (matMul_congr_right C' N M N (matEq_symm hTEInv_eq))
      (matEq_symm (matMul_assoc C' TE Einv N M N N))
  have hD'InvVal := det_val_mul_right hp hD'Det.andE₁ hEinvVal.andE₁
  have hC'TVal := det_val_of_matEq hp hC'T_eq hD'InvVal.andE₁
  have hLower := rowLatticeVal_le_of_integral_comb p T C' M N hp hNM hC'Int hC'TVal.andE₁
  have h1 : Γ ⊢[PRAAx] zle (rowLatticeVal p TE M N)
      (rowLatticeVal p T M N + value p (determinant E N)) := by
    refine zle_congr (zt_eq_refl _) ?_ hUpper.andE₂
    apply ZT.derive
    have e1 := ZT.toZ_eq hCTEVal.andE₂
    have e2 := ZT.toZ_eq hDEVal.andE₂
    have e3 := ZT.toZ_eq hDDet.andE₂
    rw [ZT.toZ_add] at e2 ⊢
    rw [e1, e2, e3]
  have h2 : Γ ⊢[PRAAx] zle (rowLatticeVal p T M N + value p (determinant E N))
      (rowLatticeVal p TE M N) := by
    have h2' : Γ ⊢[PRAAx] zle (rowLatticeVal p T M N)
        (rowLatticeVal p TE M N - value p (determinant E N)) := by
      refine zle_congr (zt_eq_refl _) ?_ hLower.andE₂
      apply ZT.derive
      have e1 := ZT.toZ_eq hC'TVal.andE₂
      have e2 := ZT.toZ_eq hD'InvVal.andE₂
      have e3 := ZT.toZ_eq hD'Det.andE₂
      have e4 := ZT.toZ_eq hEinvVal.andE₂
      simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at e2 e4 ⊢
      rw [e1, e2, e3, e4]
      ring
    refine zle_congr ?_ ?_ (zle_add h2' (zle_refl (value p (determinant E N))))
    · exact zt_eq_refl _
    · apply ZT.derive; simp only [ZT.toZ_add, ZT.toZ_sub]; ring
  exact .andI hrankTE (zle_antisymm h1 h2)

/-- Under `T ↦ T · E`, `Z ↦ E⁻¹ · Z`, `filteredRowCost` shifts by `value p (determinant E N)`. -/
theorem filteredRowCost_mul_right_inv (p T E Z M N c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E N)) :
    Γ ⊢[PRAAx] hasFullColRank p (matMul T E M N N) M N ⋏
      ZT.eq (filteredRowCost p (matMul T E M N N) (matMul (ratSmithInv p E N) Z N N c) M N c)
        (filteredRowCost p T Z M N c + value p (determinant E N)) := by
  let TE := matMul T E M N N
  let Einv := ratSmithInv p E N
  let Z' := matMul Einv Z N N c
  let C := filteredRowBasisCoord p T Z M N c
  let D := filteredRowBasis p T Z M N c
  have hCInt := filteredRowBasisCoord_integral p T Z M N c hp hNM
  have hDeq : Γ ⊢[PRAAx] matEq D (matMul C T N M N) N N :=
    filteredRowBasis_eq_coord_T p T Z M N c
  have hDClears := filteredRowBasis_clears_aux p T Z M N c hp
  have hDDet := filteredRowBasis_det_val p T Z M N c hp hNM hrank
  have hCTEEq : Γ ⊢[PRAAx] matEq (matMul C TE N M N) (matMul D E N N N) N N :=
    matEq_trans (matEq_symm (matMul_assoc C T E N M N N)) (matMul_congr_left E N N N (matEq_symm hDeq))
  have hDEVal := det_val_mul_right hp hDDet.andE₁ hdetE
  have hCTEVal := det_val_of_matEq hp hCTEEq hDEVal.andE₁
  have hCTEZ'_eq : Γ ⊢[PRAAx] matEq (matMul (matMul C TE N M N) Z' N N c)
      (matMul D Z N N c) N c := by
    have h1 := matMul_congr_left Z' N N c hCTEEq
    have h2 : Γ ⊢[PRAAx] matEq (matMul (matMul D E N N N) Z' N N c)
        (matMul D (matMul E Z' N N c) N N c) N c :=
      matMul_assoc (Γ := Γ) D E Z' N N N c
    have h3 : Γ ⊢[PRAAx] matEq (matMul E Z' N N c) Z N c :=
      matEq_trans (matEq_symm (matMul_assoc E Einv Z N N N c))
        (matEq_trans (matMul_congr_left Z N N c (ratSmithInv_mul_right p E N hp hdetE))
          (matMul_id_left Z N c))
    exact matEq_trans h1 (matEq_trans h2 (matMul_congr_right D N N c h3))
  have hCTEZ'_int := integralRect_congr_matEq p (matMul (matMul C TE N M N) Z' N N c)
    (matMul D Z N N c) N c hp (wellFormedRect_matMul (matMul C TE N M N) Z' N N c)
    hCTEZ'_eq hDClears
  have hUpper := filteredRowCost_le_of_filtered_rows p TE Z' C M N c hp hNM hCInt hCTEZ'_int
    hCTEVal.andE₁
  have hrankTE := hUpper.andE₁
  let C' := filteredRowBasisCoord p TE Z' M N c
  let D' := filteredRowBasis p TE Z' M N c
  have hC'Int := filteredRowBasisCoord_integral p TE Z' M N c hp hNM
  have hD'eq : Γ ⊢[PRAAx] matEq D' (matMul C' TE N M N) N N :=
    filteredRowBasis_eq_coord_T (Γ := Γ) p TE Z' M N c
  have hD'Clears := filteredRowBasis_clears_aux p TE Z' M N c hp
  have hD'Det := filteredRowBasis_det_val p TE Z' M N c hp hNM hrankTE
  have hEinvVal := ratSmithInv_det_val p E N hp hdetE
  have hTEInv_eq : Γ ⊢[PRAAx] matEq (matMul TE Einv M N N) T M N :=
    matEq_trans (matMul_assoc T E Einv M N N N)
      (matEq_trans (matMul_congr_right T M N N (ratSmithInv_mul_right p E N hp hdetE))
        (matMul_id_right T M N))
  have hC'T_eq : Γ ⊢[PRAAx] matEq (matMul C' T N M N) (matMul D' Einv N N N) N N :=
    matEq_trans (matMul_congr_right C' N M N (matEq_symm hTEInv_eq))
      (matEq_trans (matEq_symm (matMul_assoc C' TE Einv N M N N))
        (matMul_congr_left Einv N N N (matEq_symm hD'eq)))
  have hD'InvVal := det_val_mul_right hp hD'Det.andE₁ hEinvVal.andE₁
  have hC'TVal := det_val_of_matEq hp hC'T_eq hD'InvVal.andE₁
  have hC'TZ_eq : Γ ⊢[PRAAx] matEq (matMul (matMul C' T N M N) Z N N c)
      (matMul D' Z' N N c) N c :=
    matEq_trans (matMul_congr_left Z N N c hC'T_eq) (matMul_assoc D' Einv Z N N N c)
  have hC'TZ_int := integralRect_congr_matEq p (matMul (matMul C' T N M N) Z N N c)
    (matMul D' Z' N N c) N c hp (wellFormedRect_matMul (matMul C' T N M N) Z N N c)
    hC'TZ_eq hD'Clears
  have hLower := filteredRowCost_le_of_filtered_rows p T Z C' M N c hp hNM hC'Int hC'TZ_int
    hC'TVal.andE₁
  have h1 : Γ ⊢[PRAAx] zle (filteredRowCost p TE Z' M N c)
      (filteredRowCost p T Z M N c + value p (determinant E N)) := by
    refine zle_congr (zt_eq_refl _) ?_ hUpper.andE₂
    apply ZT.derive
    have e1 := ZT.toZ_eq hCTEVal.andE₂
    have e2 := ZT.toZ_eq hDEVal.andE₂
    have e3 := ZT.toZ_eq hDDet.andE₂
    dsimp only [D, TE, Z'] at e1 e2 e3 ⊢
    simp only [ZT.toZ_add] at e2 ⊢
    rw [e1, e2, e3]
  have h2 : Γ ⊢[PRAAx] zle (filteredRowCost p T Z M N c + value p (determinant E N))
      (filteredRowCost p TE Z' M N c) := by
    have h2' : Γ ⊢[PRAAx] zle (filteredRowCost p T Z M N c)
        (filteredRowCost p TE Z' M N c - value p (determinant E N)) := by
      refine zle_congr (zt_eq_refl _) ?_ hLower.andE₂
      apply ZT.derive
      have e1 := ZT.toZ_eq hC'TVal.andE₂
      have e2 := ZT.toZ_eq hD'InvVal.andE₂
      have e3 := ZT.toZ_eq hD'Det.andE₂
      have e4 := ZT.toZ_eq hEinvVal.andE₂
      dsimp only [D', TE, Z'] at e1 e2 e3 e4 ⊢
      simp only [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_sub] at e2 e4 ⊢
      rw [e1, e2, e3, e4]
      ring
    refine zle_congr (zt_eq_refl _) ?_ (zle_add h2' (zle_refl (value p (determinant E N))))
    apply ZT.derive; simp only [ZT.toZ_add, ZT.toZ_sub]; ring
  exact .andI hrankTE (zle_antisymm h1 h2)

/-- `auxClearCost` is invariant under the coordinate change `T ↦ T · E`, `Z ↦ E⁻¹ · Z`. -/
theorem auxClearCost_mul_right_inv (p T E Z M N c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E N)) :
    Γ ⊢[PRAAx] auxClearCost p (matMul T E M N N) (matMul (ratSmithInv p E N) Z N N c) M N c ≐
      auxClearCost p T Z M N c := by
  have hRL := rowLatticeVal_mul_right p T E M N hp hNM hrank hdetE
  have hFC := filteredRowCost_mul_right_inv p T E Z M N c hp hNM hrank hdetE
  refine natEq_of_ofNat_eq (ZT.derive ?_)
  have eRL := ZT.toZ_eq hRL.andE₂
  have eFC := ZT.toZ_eq hFC.andE₂
  change ZT.toZ Γ (rowLatticeVal p (matMul T E M N N) M N +
      ZT.ofNat (auxClearCost p (matMul T E M N N) (matMul (ratSmithInv p E N) Z N N c) M N c)) =
    ZT.toZ Γ (rowLatticeVal p T M N + ZT.ofNat (auxClearCost p T Z M N c) +
      value p (determinant E N)) at eFC
  simp only [ZT.toZ_add] at eRL eFC
  linear_combination eFC - eRL

/-- Metric coordinate-change invariance (`rh_price.tex` §3.1): under `T₁ = T · E`,
`E · Z₁ = Z`, and `H₁ = Eᵀ H₀ E`, the defect gap `2 * filteredRowCost - v_p(det H)` is unchanged. -/
theorem filteredCost_metric_change_invariance (p H0 H1 T T1 Z Z1 E M N c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hH0 : Γ ⊢[PRAAx] nonzero (determinant H0 N))
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E N))
    (hT : Γ ⊢[PRAAx] matEq T1 (matMul T E M N N) M N)
    (hZ : Γ ⊢[PRAAx] matEq (matMul E Z1 N N c) Z N c)
    (hH : Γ ⊢[PRAAx] matEq H1 (matMul (matMul (transpose E N N) H0 N N N) E N N N) N N) :
    Γ ⊢[PRAAx] hasFullColRank p T1 M N ⋏ nonzero (determinant H1 N) ⋏
      ZT.eq (ZT.ofNat two * filteredRowCost p T1 Z1 M N c - value p (determinant H1 N))
        (ZT.ofNat two * filteredRowCost p T Z M N c - value p (determinant H0 N)) := by
  let Einv := ratSmithInv p E N
  have hZ1_eq : Γ ⊢[PRAAx] matEq (matMul Einv Z N N c) Z1 N c :=
    matEq_trans (matMul_congr_right Einv N N c (matEq_symm hZ))
      (matEq_trans (matEq_symm (matMul_assoc Einv E Z1 N N N c))
        (matEq_trans (matMul_congr_left Z1 N N c (ratSmithInv_mul_left p E N hp hdetE))
          (RationalMatrixAlgebra.matMul_id_left Z1 N c)))
  have hInv := filteredRowCost_mul_right_inv p T E Z M N c hp hNM hrank hdetE
  have hCong := filteredRowCost_congr_matEq p (matMul T E M N N) T1 (matMul Einv Z N N c) Z1 M N c
    hp hNM (matEq_symm hT) hZ1_eq hInv.andE₁
  have hETVal := congr_value p (determinant (transpose E N N) N) (determinant E N) hp hdetE
    (determinant_transpose E N)
  have hETH0 := det_val_mul_right hp hETVal.andE₁ hH0
  have hETH0E := det_val_mul_right hp hETH0.andE₁ hdetE
  have hH1Val := det_val_of_matEq hp hH hETH0E.andE₁
  refine .andI hCong.andE₁ (.andI hH1Val.andE₁ (ZT.derive ?_))
  have eCong := ZT.toZ_eq hCong.andE₂
  have eInv := ZT.toZ_eq hInv.andE₂
  have eH1 := ZT.toZ_eq hH1Val.andE₂
  have eETH0E := ZT.toZ_eq hETH0E.andE₂
  have eETH0 := ZT.toZ_eq hETH0.andE₂
  have eET := ZT.toZ_eq hETVal.andE₂
  have eTwo : ZT.toZ Γ (ZT.ofNat two) = 2 := by
    simp only [ZT.toZ_ofNat, two, one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    ring
  simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_add, eTwo] at eCong eInv eH1 eETH0E eETH0 eET ⊢
  linear_combination 2 * (eInv - eCong) - (eH1 + eETH0E + eETH0 + eET)

/-- Canonical automatic version of `filteredCost_metric_change_invariance` for
`T₁ = T · E`, `Z₁ = E⁻¹ · Z`, `H₁ = Eᵀ H₀ E`. -/
theorem filteredCost_metric_change_invariance_auto (p H0 T Z E M N c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (hH0 : Γ ⊢[PRAAx] nonzero (determinant H0 N))
    (hdetE : Γ ⊢[PRAAx] nonzero (determinant E N)) :
    let T1 := matMul T E M N N
    let Z1 := matMul (ratSmithInv p E N) Z N N c
    let H1 := matMul (matMul (transpose E N N) H0 N N N) E N N N
    Γ ⊢[PRAAx] hasFullColRank p T1 M N ⋏ nonzero (determinant H1 N) ⋏
      ZT.eq (ZT.ofNat two * filteredRowCost p T1 Z1 M N c - value p (determinant H1 N))
        (ZT.ofNat two * filteredRowCost p T Z M N c - value p (determinant H0 N)) := by
  intro T1 Z1 H1
  have hZ : Γ ⊢[PRAAx] matEq (matMul E Z1 N N c) Z N c :=
    matEq_trans (matEq_symm (matMul_assoc E (ratSmithInv p E N) Z N N N c))
      (matEq_trans (matMul_congr_left Z N N c (ratSmithInv_mul_right p E N hp hdetE))
        (RationalMatrixAlgebra.matMul_id_left Z N c))
  exact filteredCost_metric_change_invariance p H0 H1 T T1 Z Z1 E M N c hp hNM hrank hH0 hdetE
    (matEq_refl T1 M N) hZ (matEq_refl H1 N N)

/-- If `p^b · (T · Z)` is `p`-integral (`b ≥ 0`), then `auxClearCost p T Z M N c ≤ c * b`. -/
theorem auxClearCost_le_mul_of_scaled_integral (p T Z M N c b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le N M)
    (hTZ : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) (matMul T Z M N c) M c) M c) :
    Γ ⊢[PRAAx] le (auxClearCost p T Z M N c) (c * b) := by
  let s := ratio p b zero
  let C := rowBasisCoord p T M N
  let R := rowBasis p T M N
  let U := scaleMat s (identityMat c) c c
  have hCInt := rowBasisCoord_integral p T M N hp hNM
  have hIdInt := integralRect_identityMat p c hp
  have hSInt : Γ ⊢[PRAAx] integral p s := RationalPrimeValuationOrder.integral_ratio_zero p b hp
  have hUInt : Γ ⊢[PRAAx] integralRect p U c c := integralRect_scaleMat p s (identityMat c) c c hp hSInt hIdInt
  have hIdDet := value_one p hp
  have hIdNz := nonzero_of_rationalEq hIdDet.andE₁ (determinant_identityMat c)
  have hIdVal := congr_value p (determinant (identityMat c) c) scalarOne hp hIdDet.andE₁
    (determinant_identityMat c)
  have hUVal := determinant_scaleMat_ratio_val p (identityMat c) c b zero hp hIdNz
  have hC_sTZ_int : Γ ⊢[PRAAx] integralRect p
      (matMul C (scaleMat s (matMul T Z M N c) M c) N M c) N c :=
    integralRect_matMul p C (scaleMat s (matMul T Z M N c) M c) N M c hp hCInt hTZ
  have hProdEq : Γ ⊢[PRAAx] matEq (matMul (matMul R Z N N c) U N c c)
      (matMul C (scaleMat s (matMul T Z M N c) M c) N M c) N c := by
    have h1 : Γ ⊢[PRAAx] matEq (matMul (matMul R Z N N c) (scaleMat s (identityMat c) c c) N c c)
        (scaleMat s (matMul (matMul R Z N N c) (identityMat c) N c c) N c) N c :=
      scaleMat_mul_left s (matMul R Z N N c) (identityMat c) N c c
    have h2 : Γ ⊢[PRAAx] matEq (scaleMat s (matMul (matMul R Z N N c) (identityMat c) N c c) N c)
        (scaleMat s (matMul R Z N N c) N c) N c :=
      scaleMat_congr_matEq (matMul_id_right (matMul R Z N N c) N c)
    have h3 : Γ ⊢[PRAAx] matEq (scaleMat s (matMul R Z N N c) N c)
        (scaleMat s (matMul C (matMul T Z M N c) N M c) N c) N c :=
      scaleMat_congr_matEq (matMul_assoc C T Z N M N c)
    have h4 : Γ ⊢[PRAAx] matEq (scaleMat s (matMul C (matMul T Z M N c) N M c) N c)
        (matMul C (scaleMat s (matMul T Z M N c) M c) N M c) N c :=
      matEq_symm (scaleMat_mul_left s C (matMul T Z M N c) N M c)
    exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h4))
  have hRZ_U_int : Γ ⊢[PRAAx] integralRect p (matMul (matMul R Z N N c) U N c c) N c :=
    integralRect_congr_matEq p (matMul (matMul R Z N N c) U N c c)
      (matMul C (scaleMat s (matMul T Z M N c) M c) N M c) N c hp
      (wellFormedRect_matMul (matMul R Z N N c) U N c c) hProdEq hC_sTZ_int
  have hOpt := colClearMat_optimal p (matMul R Z N N c) U N c hp hUInt hUVal.andE₁ hRZ_U_int
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat (auxClearCost p T Z M N c)) (ZT.ofNat (c * b)) := by
    refine zle_congr (zt_eq_refl _) ?_ hOpt
    apply ZT.derive
    have eU := ZT.toZ_eq hUVal.andE₂
    have eId := ZT.toZ_eq hIdVal.andE₂
    have eOne := ZT.toZ_eq hIdDet.andE₂
    dsimp only [U, s] at eU ⊢
    rw [eU, ZT.toZ_add, ZT.toZ_mul, eId, eOne]
    simp only [ZT.ofNat, ZT.toZ, Q.mk_zero, map_zero, Q.mk_mul, map_mul, sub_zero]
    ring
  exact le_congr (LeanProofs.IPRA.add_zero _) (LeanProofs.IPRA.add_zero _) hz

/-- Single-block dominance (`rh_price.tex` §3.1, `(lm:eq:dominance)`): if `T_xi` embeds
`p`-integrally into `T_all`, `H_xi = T_xiᵀ G T_xi` is nonsingular with `p`-integral `G`,
and `p^b · (T_xi · Z)` is `p`-integral, then `T_all` has full column rank and
`2 * filteredRowCost p T_all Z M2 N c ≤ v_p(det H_xi) + 2 * (c * b)`. -/
theorem single_block_dominance (p T_xi T_all E G Z M1 M2 N c b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hN1 : Γ ⊢[PRAAx] le N M1) (hN2 : Γ ⊢[PRAAx] le N M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T_xi (matMul E T_all M1 M2 N) M1 N)
    (hG : Γ ⊢[PRAAx] integralRect p G M1 M1)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul (transpose T_xi M1 N) G N M1 M1) T_xi N M1 N) N))
    (hTZ : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) (matMul T_xi Z M1 N c) M1 c) M1 c) :
    Γ ⊢[PRAAx] hasFullColRank p T_all M2 N ⋏
      zle (ZT.ofNat two * filteredRowCost p T_all Z M2 N c)
        (value p (determinant (matMul (matMul (transpose T_xi M1 N) G N M1 M1) T_xi N M1 N) N) +
          ZT.ofNat two * ZT.ofNat (c * b)) := by
  have hQuad := determinant_quadForm_ge_two_rowLatticeVal p G T_xi M1 N hp hN1 hG hdet
  have hAnti := filteredRowCost_antitone p T_xi T_all Z E M1 M2 N c hp hN1 hN2 hE heq hQuad.andE₁
  have hAux := auxClearCost_le_mul_of_scaled_integral p T_xi Z M1 N c b hp hN1 hTZ
  have hAuxZ : Γ ⊢[PRAAx] zle (ZT.ofNat (auxClearCost p T_xi Z M1 N c)) (ZT.ofNat (c * b)) :=
    le_congr (LeanProofs.IPRA.add_zero _).eqSymm (LeanProofs.IPRA.add_zero _).eqSymm hAux
  have hTwoAux := zt_zle_two_mul hAuxZ
  have hTwoAnti := zt_zle_two_mul hAnti.andE₂
  have hSum : Γ ⊢[PRAAx] zle
      (ZT.ofNat two * filteredRowCost p T_xi Z M1 N c)
      (value p (determinant (matMul (matMul (transpose T_xi M1 N) G N M1 M1) T_xi N M1 N) N) +
        ZT.ofNat two * ZT.ofNat (c * b)) := by
    refine zle_congr ?_ (zt_eq_refl _) (zle_add hQuad.andE₂ hTwoAux)
    apply ZT.derive
    change ZT.toZ Γ (ZT.ofNat two * rowLatticeVal p T_xi M1 N +
        ZT.ofNat two * ZT.ofNat (auxClearCost p T_xi Z M1 N c)) =
      ZT.toZ Γ (ZT.ofNat two * (rowLatticeVal p T_xi M1 N +
        ZT.ofNat (auxClearCost p T_xi Z M1 N c)))
    simp only [ZT.toZ_add, ZT.toZ_mul]
    ring
  exact .andI hAnti.andE₁ (zle_trans hTwoAnti hSum)

/-- Subtracted `(lm:eq:dominance)` form with arbitrary baseline `g : ZT n`. -/
theorem single_block_dominance_sub (p T_xi T_all E G Z M1 M2 N c b : PTm n) (g : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hN1 : Γ ⊢[PRAAx] le N M1) (hN2 : Γ ⊢[PRAAx] le N M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T_xi (matMul E T_all M1 M2 N) M1 N)
    (hG : Γ ⊢[PRAAx] integralRect p G M1 M1)
    (hdet : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul (transpose T_xi M1 N) G N M1 M1) T_xi N M1 N) N))
    (hTZ : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) (matMul T_xi Z M1 N c) M1 c) M1 c) :
    Γ ⊢[PRAAx] hasFullColRank p T_all M2 N ⋏
      zle (ZT.ofNat two * filteredRowCost p T_all Z M2 N c - g)
        (value p (determinant (matMul (matMul (transpose T_xi M1 N) G N M1 M1) T_xi N M1 N) N) - g +
          ZT.ofNat two * ZT.ofNat (c * b)) := by
  have hDom := single_block_dominance p T_xi T_all E G Z M1 M2 N c b hp hN1 hN2 hE heq hG hdet hTZ
  refine .andI hDom.andE₁ (zle_congr (zt_eq_refl _) ?_ (zle_add hDom.andE₂ (zle_refl (-g))))
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg]
  ring

/-! ## Section 3: Proposition `lm:prop:joint`, optimal carry, and filtered stack gain -/

/-- Optimal `u × u` `p`-integral column carry matrix clearing `p^(-k) · A` (`M × u`). -/
def optCarryMat (p A M u : PTm n) (k : ZT n) : PTm n :=
  colClearMat p (scaleMat (ratio p k.neg k.pos) A M u) M u

theorem subst_optCarryMat {m : ℕ} (σ : Fin n → PTm m) (p A M u : PTm n) (k : ZT n) :
    Syn.subst σ (optCarryMat p A M u k) =
      optCarryMat (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ M) (Syn.subst σ u)
        (ZT.subst σ k) := by
  simp only [optCarryMat, subst_colClearMat, subst_scaleMat, subst_ratio, ZT.subst]

/-- Exact minimum carry determinant valuation `e_min(k)` for `A` at shift `k`. -/
def optCarryCost (p A M u : PTm n) (k : ZT n) : PTm n :=
  clearCost p (scaleMat (ratio p k.neg k.pos) A M u) M u

theorem subst_optCarryCost {m : ℕ} (σ : Fin n → PTm m) (p A M u : PTm n) (k : ZT n) :
    Syn.subst σ (optCarryCost p A M u k) =
      optCarryCost (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ M) (Syn.subst σ u)
        (ZT.subst σ k) := by
  simp only [optCarryCost, subst_clearCost, subst_scaleMat, subst_ratio, ZT.subst]

/-- Canonical optimal carry matrix after filtering rows by `Z` (`filteredRowBasis p T Z M (u + c) c`). -/
def filteredCarryMat (p T Y Z M u c : PTm n) (k : ZT n) : PTm n :=
  optCarryMat p (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u k

theorem subst_filteredCarryMat {m : ℕ} (σ : Fin n → PTm m) (p T Y Z M u c : PTm n) (k : ZT n) :
    Syn.subst σ (filteredCarryMat p T Y Z M u c k) =
      filteredCarryMat (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ Y) (Syn.subst σ Z)
        (Syn.subst σ M) (Syn.subst σ u) (Syn.subst σ c) (ZT.subst σ k) := by
  simp only [filteredCarryMat, subst_optCarryMat, subst_matMul, subst_filteredRowBasis,
    PTm.subst_add]

/-- Canonical minimum carry determinant valuation on the filtered lattice `D · Y`. -/
def filteredCarryCost (p T Y Z M u c : PTm n) (k : ZT n) : PTm n :=
  optCarryCost p (matMul (filteredRowBasis p T Z M (u + c) c) Y (u + c) (u + c) u) (u + c) u k

theorem subst_filteredCarryCost {m : ℕ} (σ : Fin n → PTm m) (p T Y Z M u c : PTm n) (k : ZT n) :
    Syn.subst σ (filteredCarryCost p T Y Z M u c k) =
      filteredCarryCost (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ Y) (Syn.subst σ Z)
        (Syn.subst σ M) (Syn.subst σ u) (Syn.subst σ c) (ZT.subst σ k) := by
  simp only [filteredCarryCost, subst_optCarryCost, subst_matMul, subst_filteredRowBasis,
    PTm.subst_add]

/-- Net filtered stack determinant lower bound `u * k - e_filt(k) - t_p(T, Z)`. -/
def filteredStackGain (p T Y Z M u c : PTm n) (k : ZT n) : ZT n :=
  ZT.ofNat u * k - ZT.ofNat (filteredCarryCost p T Y Z M u c k) - filteredRowCost p T Z M (u + c) c

theorem subst_filteredStackGain {m : ℕ} (σ : Fin n → PTm m) (p T Y Z M u c : PTm n) (k : ZT n) :
    (filteredStackGain p T Y Z M u c k).subst σ =
      filteredStackGain (Syn.subst σ p) (Syn.subst σ T) (Syn.subst σ Y) (Syn.subst σ Z)
        (Syn.subst σ M) (Syn.subst σ u) (Syn.subst σ c) (ZT.subst σ k) := by
  simp only [filteredStackGain, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat,
    subst_filteredCarryCost, subst_filteredRowCost, PTm.subst_add]

/-- `optCarryMat p A M u k` is `p`-integral (`u × u`). -/
theorem optCarryMat_integral (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (optCarryMat p A M u k) u u :=
  colClearMat_integral p (scaleMat (ratio p k.neg k.pos) A M u) M u hp

/-- `optCarryMat p A M u k` is nonsingular with determinant valuation `optCarryCost p A M u k`. -/
theorem optCarryMat_det_val (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (optCarryMat p A M u k) u) ⋏
      ZT.eq (value p (determinant (optCarryMat p A M u k) u))
        (ZT.ofNat (optCarryCost p A M u k)) :=
  colClearMat_det_val p (scaleMat (ratio p k.neg k.pos) A M u) M u hp

/-- `optCarryMat p A M u k` clears `p^(-k) · (A · optCarryMat p A M u k)` into `M_{M × u}(ℤ_(p))`. -/
theorem optCarryMat_clears (p A M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (ratio p k.neg k.pos) (matMul A (optCarryMat p A M u k) M u u) M u) M u := by
  let s := ratio p k.neg k.pos
  let U := optCarryMat p A M u k
  have hClears := colClearMat_clears p (scaleMat s A M u) M u hp
  have hEq : Γ ⊢[PRAAx] matEq (scaleMat s (matMul A U M u u) M u)
      (matMul (scaleMat s A M u) U M u u) M u :=
    matEq_symm (scaleMat_mul_right (Γ := Γ) s A U M u u)
  exact integralRect_congr_matEq p (scaleMat s (matMul A U M u u) M u)
    (matMul (scaleMat s A M u) U M u u) M u hp
    (wellFormedRect_scaleMat s (matMul A U M u u) M u) hEq hClears

/-- `optCarryCost p A M u k` is minimal among all `p`-integral `u × u` nonsingular matrices `U`
making `p^(-k) · (A · U)` `p`-integral. -/
theorem optCarryCost_optimal (p A U M u : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U u u)
    (hdetU : Γ ⊢[PRAAx] nonzero (determinant U u))
    (hAU : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p k.neg k.pos) (matMul A U M u u) M u) M u) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (optCarryCost p A M u k)) (value p (determinant U u)) := by
  let s := ratio p k.neg k.pos
  have hProdEq : Γ ⊢[PRAAx] matEq (matMul (scaleMat s A M u) U M u u)
      (scaleMat s (matMul A U M u u) M u) M u :=
    scaleMat_mul_right (Γ := Γ) s A U M u u
  have hProdInt := integralRect_congr_matEq p (matMul (scaleMat s A M u) U M u u)
    (scaleMat s (matMul A U M u u) M u) M u hp
    (wellFormedRect_matMul (scaleMat s A M u) U M u u) hProdEq hAU
  exact colClearMat_optimal p (scaleMat s A M u) U M u hp hU hdetU hProdInt

/-- Computing the carry on the filtered basis `D = filteredRowBasis p T Z M (u + c) c`
costs at most computing it on the full row stack `T`. -/
theorem filteredCarryCost_le_optCarryCost (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M) :
    Γ ⊢[PRAAx] le (filteredCarryCost p T Y Z M u c k)
      (optCarryCost p (matMul T Y M (u + c) u) M u k) := by
  let N := u + c
  let s := ratio p k.neg k.pos
  let C := filteredRowBasisCoord p T Z M N c
  let D := filteredRowBasis p T Z M N c
  let U0 := optCarryMat p (matMul T Y M N u) M u k
  have hCInt := filteredRowBasisCoord_integral p T Z M N c hp hNM
  have hU0Int := optCarryMat_integral p (matMul T Y M N u) M u k hp
  have hU0Val := optCarryMat_det_val p (matMul T Y M N u) M u k hp
  have hU0Clears := optCarryMat_clears p (matMul T Y M N u) M u k hp
  have hProdInt : Γ ⊢[PRAAx] integralRect p
      (matMul C (scaleMat s (matMul (matMul T Y M N u) U0 M u u) M u) N M u) N u :=
    integralRect_matMul p C (scaleMat s (matMul (matMul T Y M N u) U0 M u u) M u) N M u
      hp hCInt hU0Clears
  have hProdEq : Γ ⊢[PRAAx] matEq
      (scaleMat s (matMul (matMul D Y N N u) U0 N u u) N u)
      (matMul C (scaleMat s (matMul (matMul T Y M N u) U0 M u u) M u) N M u) N u := by
    have hD : Γ ⊢[PRAAx] matEq D (matMul C T N M N) N N :=
      filteredRowBasis_eq_coord_T (Γ := Γ) p T Z M N c
    have h1 : Γ ⊢[PRAAx] matEq (matMul (matMul D Y N N u) U0 N u u)
        (matMul C (matMul (matMul T Y M N u) U0 M u u) N M u) N u := by
      have ha : Γ ⊢[PRAAx] matEq (matMul (matMul D Y N N u) U0 N u u)
          (matMul (matMul (matMul C T N M N) Y N N u) U0 N u u) N u :=
        matMul_congr_left U0 N u u (matMul_congr_left Y N N u hD)
      have hb : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul C T N M N) Y N N u) U0 N u u)
          (matMul (matMul C (matMul T Y M N u) N M u) U0 N u u) N u :=
        matMul_congr_left U0 N u u (matMul_assoc C T Y N M N u)
      have hc : Γ ⊢[PRAAx] matEq (matMul (matMul C (matMul T Y M N u) N M u) U0 N u u)
          (matMul C (matMul (matMul T Y M N u) U0 M u u) N M u) N u :=
        matMul_assoc C (matMul T Y M N u) U0 N M u u
      exact matEq_trans ha (matEq_trans hb hc)
    exact matEq_trans (scaleMat_congr_matEq h1)
      (matEq_symm (scaleMat_mul_left s C (matMul (matMul T Y M N u) U0 M u u) N M u))
  have hCleared := integralRect_congr_matEq p
    (scaleMat s (matMul (matMul D Y N N u) U0 N u u) N u)
    (matMul C (scaleMat s (matMul (matMul T Y M N u) U0 M u u) M u) N M u) N u hp
    (wellFormedRect_scaleMat s (matMul (matMul D Y N N u) U0 N u u) N u) hProdEq hProdInt
  have hOpt := optCarryCost_optimal p (matMul D Y N N u) U0 N u k hp hU0Int hU0Val.andE₁ hCleared
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat (filteredCarryCost p T Y Z M u c k))
      (ZT.ofNat (optCarryCost p (matMul T Y M N u) M u k)) :=
    zle_congr (zt_eq_refl _) hU0Val.andE₂ hOpt
  exact le_congr (LeanProofs.IPRA.add_zero _) (LeanProofs.IPRA.add_zero _) hz

/-- Without any external `hGain` assumption, the canonical filtered stack transform
`(filteredRowBasis · [Y | Z]) · stackColTransform (filteredCarryMat)` is `p`-integral. -/
theorem filtered_stack_transform_integral (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) :
    let N := u + c
    let B := hcatMat Y Z N u c
    let D := filteredRowBasis p T Z M N c
    let U := filteredCarryMat p T Y Z M u c k
    let V := stackColTransform p U u c k
    Γ ⊢[PRAAx] integralMatrix p
      (RationalMatrixProductDeterminant.product
        (RationalMatrixProductDeterminant.product D B N) V N) N := by
  intro N B D U V
  let s := ratio p k.neg k.pos
  have hLeft : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul D Y N N u) (scaleMat s U u u) N u u) N u := by
    have hClears := optCarryMat_clears p (matMul D Y N N u) N u k hp
    have hEq : Γ ⊢[PRAAx] matEq (matMul (matMul D Y N N u) (scaleMat s U u u) N u u)
        (scaleMat s (matMul (matMul D Y N N u) U N u u) N u) N u :=
      scaleMat_mul_left (Γ := Γ) s (matMul D Y N N u) U N u u
    exact integralRect_congr_matEq p (matMul (matMul D Y N N u) (scaleMat s U u u) N u u)
      (scaleMat s (matMul (matMul D Y N N u) U N u u) N u) N u hp
      (wellFormedRect_matMul (matMul D Y N N u) (scaleMat s U u u) N u u) hEq hClears
  have hRight : Γ ⊢[PRAAx] integralRect p (matMul (matMul D Z N N c) (identityMat c) N c c) N c := by
    have hDClears := filteredRowBasis_clears_aux p T Z M N c hp
    have hEq : Γ ⊢[PRAAx] matEq (matMul (matMul D Z N N c) (identityMat c) N c c)
        (matMul D Z N N c) N c :=
      matMul_id_right (Γ := Γ) (matMul D Z N N c) N c
    exact integralRect_congr_matEq p (matMul (matMul D Z N N c) (identityMat c) N c c)
      (matMul D Z N N c) N c hp
      (wellFormedRect_matMul (matMul D Z N N c) (identityMat c) N c c) hEq hDClears
  have hHcat : Γ ⊢[PRAAx] integralRect p
      (hcatMat (matMul (matMul D Y N N u) (scaleMat s U u u) N u u)
        (matMul (matMul D Z N N c) (identityMat c) N c c) N u c) N N :=
    integralRect_hcatMat p _ _ N u c hLeft hRight
  have hDBV_eq : Γ ⊢[PRAAx] matEq (matMul (matMul D B N N N) V N N N)
      (hcatMat (matMul (matMul D Y N N u) (scaleMat s U u u) N u u)
        (matMul (matMul D Z N N c) (identityMat c) N c c) N u c) N N := by
    have h1 : Γ ⊢[PRAAx] matEq (matMul (matMul D B N N N) V N N N)
        (matMul (hcatMat (matMul D Y N N u) (matMul D Z N N c) N u c) V N N N) N N :=
      matMul_congr_left V N N N (matMul_hcat_right (Γ := Γ) D Y Z N N u c)
    have h2 : Γ ⊢[PRAAx] matEq
        (matMul (hcatMat (matMul D Y N N u) (matMul D Z N N c) N u c) V N N N)
        (hcatMat (matMul (matMul D Y N N u) (scaleMat s U u u) N u u)
          (matMul (matMul D Z N N c) (identityMat c) N c c) N u c) N N :=
      matMul_hcat_blockDiag (matMul D Y N N u) (matMul D Z N N c) (scaleMat s U u u)
        (identityMat c) N u c
    exact matEq_trans h1 h2
  have hDBV_int := integralRect_congr_matEq p (matMul (matMul D B N N N) V N N N)
    (hcatMat (matMul (matMul D Y N N u) (scaleMat s U u u) N u u)
      (matMul (matMul D Z N N c) (identityMat c) N c c) N u c) N N hp
    (wellFormedRect_matMul (matMul D B N N N) V N N N) hDBV_eq hHcat
  exact integralMatrix_product_of_matMul p D B V N hp hDBV_int

/-- Unconditional determinant floor for `B = [Y | Z]` using `filteredCarryMat`. -/
theorem filtered_stack_det_floor (p T Y Z M u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c))) :
    Γ ⊢[PRAAx] zle (filteredStackGain p T Y Z M u c k)
      (value p (determinant (hcatMat Y Z (u + c) u c) (u + c))) := by
  let N := u + c
  let B := hcatMat Y Z N u c
  let D := filteredRowBasis p T Z M N c
  let U := filteredCarryMat p T Y Z M u c k
  let V := stackColTransform p U u c k
  have hInt := filtered_stack_transform_integral p T Y Z M u c k hp
  have hDVal := filteredRowBasis_det_val p T Z M N c hp hNM hrank
  have hUVal := optCarryMat_det_val p (matMul D Y N N u) N u k hp
  have hVVal := determinant_blockDiag_scale_id_val p U u c k hp hUVal.andE₁
  have hDt : Γ ⊢[PRAAx] zle (value p (determinant D N)) (filteredRowCost p T Z M N c) :=
    zle_congr (zt_eq_symm hDVal.andE₂) (zt_eq_refl _) (zle_refl _)
  have hVe : Γ ⊢[PRAAx] zle (value p (determinant V N))
      (ZT.ofNat (filteredCarryCost p T Y Z M u c k) - ZT.ofNat u * k) := by
    refine zle_congr (zt_eq_symm hVVal.andE₂) (zt_eq_refl _) (zle_congr (zt_eq_refl _) ?_ (zle_refl _))
    apply ZT.derive
    have eU := ZT.toZ_eq hUVal.andE₂
    dsimp only [U, D, N, filteredCarryMat, filteredCarryCost] at eU ⊢
    simp only [ZT.toZ_sub, eU]
  exact two_sided_floor p D B V N (filteredRowCost p T Z M N c)
    (ZT.ofNat (filteredCarryCost p T Y Z M u c k)) (ZT.ofNat u * k) hp
    hDVal.andE₁ hB hVVal.andE₁ hInt hDt hVe

/-- Unconditional Gram determinant floor using `filteredCarryMat`. -/
theorem filtered_stack_gram_floor (p H T Y Z M u c : PTm n) (g : ZT n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hNM : Γ ⊢[PRAAx] le (u + c) M)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p T M (u + c))
    (hH : Γ ⊢[PRAAx] nonzero (determinant H (u + c)))
    (hB : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u + c) u c) (u + c)))
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H (u + c)))) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * filteredStackGain p T Y Z M u c k)
      (value p (determinant (gramMatrix H (hcatMat Y Z (u + c) u c) (u + c)) (u + c))) := by
  let N := u + c
  let B := hcatMat Y Z N u c
  let D := filteredRowBasis p T Z M N c
  let U := filteredCarryMat p T Y Z M u c k
  let V := stackColTransform p U u c k
  have hInt := filtered_stack_transform_integral p T Y Z M u c k hp
  have hDVal := filteredRowBasis_det_val p T Z M N c hp hNM hrank
  have hUVal := optCarryMat_det_val p (matMul D Y N N u) N u k hp
  have hVVal := determinant_blockDiag_scale_id_val p U u c k hp hUVal.andE₁
  have hDt : Γ ⊢[PRAAx] zle (value p (determinant D N)) (filteredRowCost p T Z M N c) :=
    zle_congr (zt_eq_symm hDVal.andE₂) (zt_eq_refl _) (zle_refl _)
  have hVe : Γ ⊢[PRAAx] zle (value p (determinant V N))
      (ZT.ofNat (filteredCarryCost p T Y Z M u c k) - ZT.ofNat u * k) := by
    refine zle_congr (zt_eq_symm hVVal.andE₂) (zt_eq_refl _) (zle_congr (zt_eq_refl _) ?_ (zle_refl _))
    apply ZT.derive
    have eU := ZT.toZ_eq hUVal.andE₂
    dsimp only [U, D, N, filteredCarryMat, filteredCarryCost] at eU ⊢
    simp only [ZT.toZ_sub, eU]
  exact gram_matrix_floor p H D B V N g (filteredRowCost p T Z M N c)
    (ZT.ofNat (filteredCarryCost p T Y Z M u c k)) (ZT.ofNat u * k) hp
    hH hDVal.andE₁ hB hVVal.andE₁ hInt hg hDt hVe

/-- Enlarging the row menu `T₁ = E · T₂` (`p`-integral `E`) monotonically improves
`filteredStackGain` even after re-optimizing the filtered carry `U`. -/
theorem filteredStackGain_monotone (p T1 T2 Y Z E M1 M2 u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le (u + c) M1) (hN2 : Γ ⊢[PRAAx] le (u + c) M2)
    (hE : Γ ⊢[PRAAx] integralRect p E M1 M2)
    (heq : Γ ⊢[PRAAx] matEq T1 (matMul E T2 M1 M2 (u + c)) M1 (u + c))
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 (u + c)) :
    Γ ⊢[PRAAx] hasFullColRank p T2 M2 (u + c) ⋏
      zle (filteredStackGain p T1 Y Z M1 u c k) (filteredStackGain p T2 Y Z M2 u c k) := by
  let N := u + c
  let s := ratio p k.neg k.pos
  let D1 := filteredRowBasis p T1 Z M1 N c
  let D2 := filteredRowBasis p T2 Z M2 N c
  let C1 := filteredRowBasisCoord p T1 Z M1 N c
  let C1' := matMul C1 E N M1 M2
  let U1 := filteredCarryMat p T1 Y Z M1 u c k
  have hAnti := filteredRowCost_antitone p T1 T2 Z E M1 M2 N c hp hN1 hN2 hE heq hrank1
  have hrank2 := hAnti.andE₁
  have hC1Int := filteredRowBasisCoord_integral p T1 Z M1 N c hp hN1
  have hC1'Int : Γ ⊢[PRAAx] integralRect p C1' N M2 :=
    integralRect_matMul p C1 E N M1 M2 hp hC1Int hE
  have hC1'T2_eq : Γ ⊢[PRAAx] matEq (matMul C1' T2 N M2 N) D1 N N :=
    matEq_trans (matMul_assoc C1 E T2 N M1 M2 N)
      (matEq_trans (matMul_congr_right C1 N M1 N (matEq_symm heq))
        (matEq_symm (filteredRowBasis_eq_coord_T p T1 Z M1 N c)))
  have hC1'T2Z_eq : Γ ⊢[PRAAx] matEq (matMul (matMul C1' T2 N M2 N) Z N N c)
      (matMul D1 Z N N c) N c :=
    matMul_congr_left Z N N c hC1'T2_eq
  have hC1'T2Z_int : Γ ⊢[PRAAx] integralRect p (matMul (matMul C1' T2 N M2 N) Z N N c) N c :=
    integralRect_congr_matEq p (matMul (matMul C1' T2 N M2 N) Z N N c) (matMul D1 Z N N c)
      N c hp (wellFormedRect_matMul (matMul C1' T2 N M2 N) Z N N c) hC1'T2Z_eq
      (filteredRowBasis_clears_aux p T1 Z M1 N c hp)
  have hUniv := filteredRowBasis_universal_factor p T2 Z C1' N M2 N c hp hN2 hC1'Int hC1'T2Z_int
  let D0 := rowBasis p T2 M2 N
  let Q0 := subMat (matMul C1' (RationalLocalInversion.ratSmithLinv p T2 M2 N) N M2 M2)
    zero zero N N
  let Qmat := matMul (matMul Q0 (RationalLocalInversion.ratSmithLinv p
      (matMul D0 Z N N c) N c) N N N)
    (RationalLocalClearing.clearDiagInvMat p (matMul D0 Z N N c) N c N) N N N
  have hQInt : Γ ⊢[PRAAx] integralRect p Qmat N N := hUniv.andE₁
  have hD1_eq : Γ ⊢[PRAAx] matEq D1 (matMul Qmat D2 N N N) N N :=
    matEq_trans (matEq_symm hC1'T2_eq) hUniv.andE₂
  have hD1Val := filteredRowBasis_det_val p T1 Z M1 N c hp hN1 hrank1
  have hD2Val := filteredRowBasis_det_val p T2 Z M2 N c hp hN2 hrank2
  have hD1Split := det_val_split_mul hp hD1_eq hD1Val.andE₁
  have hDetQNz := hD1Split.andE₁.andE₁
  let A2 := scaleMat s (matMul D2 Y N N u) N u
  let X := matMul A2 U1 N u u
  have hQX_eq : Γ ⊢[PRAAx] matEq (matMul Qmat X N N u)
      (scaleMat s (matMul (matMul D1 Y N N u) U1 N u u) N u) N u := by
    have h1 : Γ ⊢[PRAAx] matEq (matMul Qmat (matMul A2 U1 N u u) N N u)
        (matMul (matMul Qmat A2 N N u) U1 N u u) N u :=
      matEq_symm (matMul_assoc Qmat A2 U1 N N u u)
    have h2 : Γ ⊢[PRAAx] matEq (matMul (matMul Qmat A2 N N u) U1 N u u)
        (matMul (scaleMat s (matMul Qmat (matMul D2 Y N N u) N N u) N u) U1 N u u) N u :=
      matMul_congr_left U1 N u u (scaleMat_mul_left s Qmat (matMul D2 Y N N u) N N u)
    have h3 : Γ ⊢[PRAAx] matEq
        (matMul (scaleMat s (matMul Qmat (matMul D2 Y N N u) N N u) N u) U1 N u u)
        (scaleMat s (matMul (matMul Qmat (matMul D2 Y N N u) N N u) U1 N u u) N u) N u :=
      scaleMat_mul_right s (matMul Qmat (matMul D2 Y N N u) N N u) U1 N u u
    have h4 : Γ ⊢[PRAAx] matEq (matMul Qmat (matMul D2 Y N N u) N N u) (matMul D1 Y N N u) N u :=
      matEq_trans (matEq_symm (matMul_assoc Qmat D2 Y N N N u))
        (matMul_congr_left Y N N u (matEq_symm hD1_eq))
    have h5 : Γ ⊢[PRAAx] matEq
        (scaleMat s (matMul (matMul Qmat (matMul D2 Y N N u) N N u) U1 N u u) N u)
        (scaleMat s (matMul (matMul D1 Y N N u) U1 N u u) N u) N u :=
      scaleMat_congr_matEq (matMul_congr_left U1 N u u h4)
    exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 h5))
  have hQX_int : Γ ⊢[PRAAx] integralRect p (matMul Qmat X N N u) N u :=
    integralRect_congr_matEq p (matMul Qmat X N N u)
      (scaleMat s (matMul (matMul D1 Y N N u) U1 N u u) N u) N u hp
      (wellFormedRect_matMul Qmat X N N u) hQX_eq
      (optCarryMat_clears p (matMul D1 Y N N u) N u k hp)
  have hCostX := clearCost_le_det_val_of_left_integral p X Qmat N u hp hQInt hDetQNz hQX_int
  let W := colClearMat p X N u
  have hWInt := colClearMat_integral p X N u hp
  have hWVal := colClearMat_det_val p X N u hp
  have hWClears := colClearMat_clears p X N u hp
  have hU1Int := optCarryMat_integral p (matMul D1 Y N N u) N u k hp
  have hU1Val := optCarryMat_det_val p (matMul D1 Y N N u) N u k hp
  let U' := matMul U1 W u u u
  have hU'Int : Γ ⊢[PRAAx] integralRect p U' u u := integralRect_matMul p U1 W u u u hp hU1Int hWInt
  have hU'Val := det_val_mul_right hp hU1Val.andE₁ hWVal.andE₁
  have hA2U'_eq : Γ ⊢[PRAAx] matEq (scaleMat s (matMul (matMul D2 Y N N u) U' N u u) N u)
      (matMul X W N u u) N u :=
    matEq_trans (matEq_symm (scaleMat_mul_right s (matMul D2 Y N N u) U' N u u))
      (matEq_symm (matMul_assoc A2 U1 W N u u u))
  have hA2U'_int : Γ ⊢[PRAAx] integralRect p
      (scaleMat s (matMul (matMul D2 Y N N u) U' N u u) N u) N u :=
    integralRect_congr_matEq p (scaleMat s (matMul (matMul D2 Y N N u) U' N u u) N u)
      (matMul X W N u u) N u hp
      (wellFormedRect_scaleMat s (matMul (matMul D2 Y N N u) U' N u u) N u) hA2U'_eq hWClears
  have hOpt2 := optCarryCost_optimal p (matMul D2 Y N N u) U' N u k hp hU'Int hU'Val.andE₁ hA2U'_int
  have hE2Bound : Γ ⊢[PRAAx] zle
      (ZT.ofNat (filteredCarryCost p T2 Y Z M2 u c k) + filteredRowCost p T2 Z M2 N c)
      (ZT.ofNat (filteredCarryCost p T1 Y Z M1 u c k) + filteredRowCost p T1 Z M1 N c) := by
    have hSum1 : Γ ⊢[PRAAx] zle
        (ZT.ofNat (filteredCarryCost p T2 Y Z M2 u c k))
        (ZT.ofNat (filteredCarryCost p T1 Y Z M1 u c k) + value p (determinant Qmat N)) := by
      have hw := zle_add (zle_refl (ZT.ofNat (filteredCarryCost p T1 Y Z M1 u c k)))
        (zle_congr (zt_eq_symm hWVal.andE₂) (zt_eq_refl _) hCostX)
      refine zle_trans hOpt2 (zle_congr ?_ (zt_eq_refl _) hw)
      apply ZT.derive
      have eU' := ZT.toZ_eq hU'Val.andE₂
      have eU1 := ZT.toZ_eq hU1Val.andE₂
      dsimp only [U', W, U1, filteredCarryMat, filteredCarryCost, N] at eU' eU1 ⊢
      simp only [ZT.toZ_add] at eU' ⊢
      linear_combination -eU' - eU1
    refine zle_congr (zt_eq_refl _) ?_ (zle_add hSum1 (zle_refl (filteredRowCost p T2 Z M2 N c)))
    apply ZT.derive
    have eSplit := ZT.toZ_eq hD1Split.andE₂
    have eD1 := ZT.toZ_eq hD1Val.andE₂
    have eD2 := ZT.toZ_eq hD2Val.andE₂
    dsimp only [D1, D2, N] at eSplit eD1 eD2 ⊢
    simp only [ZT.toZ_add] at eSplit ⊢
    linear_combination eD1 - eSplit - eD2
  refine .andI hrank2 (zle_congr ?_ ?_ (zle_add (zle_refl (ZT.ofNat u * k)) (zle_neg hE2Bound)))
  · apply ZT.derive
    simp only [filteredStackGain, N, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_add]
    ring
  · apply ZT.derive
    simp only [filteredStackGain, N, ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_add]
    ring

/-- Stacking another block below `T₁` monotonically improves or preserves `filteredStackGain`. -/
theorem filteredStackGain_vcat_ge_top (p T1 T2 Y Z M1 M2 u c : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hN1 : Γ ⊢[PRAAx] le (u + c) M1)
    (hrank1 : Γ ⊢[PRAAx] hasFullColRank p T1 M1 (u + c)) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat T1 T2 M1 M2 (u + c)) (M1 + M2) (u + c) ⋏
      zle (filteredStackGain p T1 Y Z M1 u c k)
        (filteredStackGain p (vcatMat T1 T2 M1 M2 (u + c)) Y Z (M1 + M2) u c k) :=
  filteredStackGain_monotone p T1 (vcatMat T1 T2 M1 M2 (u + c)) Y Z (rowEmbedTop M1 M2)
    M1 (M1 + M2) u c k hp hN1 (LeanProofs.IPRA.le_trans hN1 (LeanProofs.IPRA.le_add_right M1 M2))
    (rowEmbedTop_integral p M1 M2 hp)
    (matEq_symm (matMul_rowEmbedTop_vcat T1 T2 M1 M2 (u + c)))
    hrank1

#print axioms qmul_embed_comm
#print axioms wellFormedRect_transpose
#print axioms integralRect_transpose
#print axioms transpose_congr_matEq
#print axioms transpose_transpose
#print axioms transpose_matMul
#print axioms clearCost_congr_matEq
#print axioms clearCost_transpose
#print axioms determinant_quadForm_ge_two_rowLatticeVal
#print axioms ratSmithInv_det_val
#print axioms rowLatticeVal_congr_matEq
#print axioms filteredRowCost_congr_matEq
#print axioms rowLatticeVal_mul_right
#print axioms filteredRowCost_mul_right_inv
#print axioms auxClearCost_mul_right_inv
#print axioms filteredCost_metric_change_invariance
#print axioms filteredCost_metric_change_invariance_auto
#print axioms auxClearCost_le_mul_of_scaled_integral
#print axioms single_block_dominance
#print axioms single_block_dominance_sub
#print axioms subst_optCarryMat
#print axioms subst_optCarryCost
#print axioms subst_filteredCarryMat
#print axioms subst_filteredCarryCost
#print axioms subst_filteredStackGain
#print axioms optCarryMat_integral
#print axioms optCarryMat_det_val
#print axioms optCarryMat_clears
#print axioms optCarryCost_optimal
#print axioms filteredCarryCost_le_optCarryCost
#print axioms filtered_stack_transform_integral
#print axioms filtered_stack_det_floor
#print axioms filtered_stack_gram_floor
#print axioms filteredStackGain_monotone
#print axioms filteredStackGain_vcat_ge_top

end LeanProofs.IPRA.Analysis.RationalLocalOptimalCarry
