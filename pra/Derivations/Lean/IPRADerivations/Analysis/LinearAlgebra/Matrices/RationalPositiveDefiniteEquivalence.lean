import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-!
# Positive-Definite Equivalence, Quadratic-Form Algebra, and Automatic `positivePivots` Closure

General rational linear algebra module (outside `GRH/`):

1. **Section 1 (Quadratic-form predicates `posSemiDef`, `posDef`, `loewnerLe` and basic algebra)**:
   defines positive semidefiniteness, strict positive definiteness, and the Loewner partial order
   for rational matrices via `quadForm`; proves bilinear/quadratic linearity, symmetry, scaling,
   congruence, `metricGram`, `stdBasisVec`, and principal-submatrix symmetry helpers.
2. **Section 2 (Block quadratic-form splitting and Schur completing-the-square identity)**:
   proves `matEq_blockDiagMat_blockUpperTri`, `matMul_blockUpperTri`, `quadForm_blockDiagMat`,
   `quadForm_vcat_zero_bot`, `quadForm_vcat_zero_top`, `quadForm_schur_split`
   (`vᵀ M v = (x + K y)ᵀ M₁₁ (x + K y) + yᵀ (blockSchur M p q) y`), and `quadForm_schurLift`.
3. **Section 3 (Equivalence `posDef H m ↔ positivePivots H m`)**:
   proves `positivePivots_of_posDef` by bounded Schur-complement induction (`induction_of_formula`),
   resolving the note in `rh_global.tex` (`sec:rh-global`, line 335), together with
   `posDef_of_positivePivots`, `posDef_iff_positivePivots`, `posSemiDef_of_positivePivots`, and
   `posSemiDef_of_posDef`.
4. **Section 4 (Automatic `positivePivots` closure theorems)**:
   proves `positivePivots` closure for scalar scaling (`positivePivots_scaleMat`), addition with PSD
   or Gram matrices (`positivePivots_matAdd_psd`, `positivePivots_matAdd`,
   `positivePivots_add_metricGram`), identity/diagonal matrices (`positivePivots_of_isDiagMat`,
   `positivePivots_identityMat`, `positivePivots_diagMat`), block-diagonal matrices
   (`positivePivots_blockDiagMat`), arbitrary principal submatrices
   (`positivePivots_principal_subMat`), rational matrix inverses (`positivePivots_ratInv`),
   injective Gram pullbacks (`positivePivots_metricGram_of_inj`), Kronecker products
   (`positivePivots_matKron`), and `*`-algebra trace metrics (`positivePivots_blockMetric`,
   `positivePivots_weightedTraceMetric`).
5. **Section 5**: `#print axioms` audit for every public theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalPositiveDefiniteEquivalence

open_ipra
open LeanProofs.IPRA (one two subst_repl_shift)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE
  reflexive transitive eq_le)
open RationalAlgebra (add_congr add_associative add_commutative
  multiply_congr negative_involution positive_product)
open RationalArithmetic (add multiply negative)
open RationalDivision (positive subst_positive
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  rationalEq_add_congr rationalEq_multiply_congr negative_rationalEq_congr
  add_zero_left add_zero_right multiply_zero_left multiply_zero_right positive_nonzero)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (denominator_positive)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMatrixAlgebra (cell_congr condVal_one
  identityMat subst_identityMat identityMat_diag identityMat_off
  diagMat subst_diagMat diagMat_diag diagMat_off
  matEq subst_matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr
  matMul subst_matMul matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right)
open RationalBlockMatrices (subMat subst_subMat subMat_at
  hcatMat subst_hcatMat hcatMat_left hcatMat_right
  vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  blockDiagMat subst_blockDiagMat blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at
  matNeg subst_matNeg matNeg_at matNeg_congr_matEq
  matAdd subst_matAdd matAdd_at matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc
  matEq_hcatMat matEq_vcatMat
  matMul_zero_left matMul_zero_right matMul_vcat_left matMul_hcat_vcat
  transpose_zeroMat transpose_identityMat transpose_vcatMat
  blockLowerTri blockUpperTri subst_blockLowerTri subst_blockUpperTri
  blockLowerTri_tl blockLowerTri_tr blockLowerTri_bl blockLowerTri_br
  blockUpperTri_tl blockUpperTri_tr blockUpperTri_bl blockUpperTri_br)
open RationalBlockSchur (blockSchur matEq_vcat_hcat_subMat matMul_blockLowerTri_schur)
open RationalKroneckerProduct (matKron matKron_at kron_quo_lt lt_factor_right
  metricGram_matKron nonzero_determinant_matKron matKron_congr_matEq)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at
  scaleMat_mul_left scaleMat_mul_right)
open RationalLocalLattice (subMat_zero_at matMul_hcat_right)
open RationalLocalDefect (matEq_subMat matEq_vcat_subMat)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalLocalSmith (isDiagMat isDiagMat_intro isDiagMat_at)
open RationalSymmetricFactorization (symmetric subst_symmetric symmetric_at
  positivePivots subst_positivePivots symmetric_positive_nonzero scaledFactor
  pivotWeight positive_pivots_weights positive_pivots_factor_nonzero)
open RationalGramDiagonal (metric subst_metric positiveWeights subst_positiveWeights
  weightList weight_read)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right
  ratInv_symmetric symmetric_to_matEq_transpose symmetric_of_matEq_transpose
  bilinearForm subst_bilinearForm quadForm subst_quadForm
  bilinearForm_congr_matEq quadForm_nonneg stdBasisVec stdBasisVec_at
  bilinearForm_stdBasisVec pd_factor_matEq pd_metric_isDiag metric_eq_diagMat
  rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  rationalLE_add_nonneg positive_nonneg positive_mul)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  transpose_matAdd transpose_matNeg transpose_matSub
  metricGram subst_metricGram metricGram_symmetric)
open RationalOrthogonalBasis (positivePivotsB vecZero subst_vecZero
  positivePivots_zero positivePivots_congr positivePivots_congr_matEq positivePivots_one_iff
  positivePivots_bordered_mp positive_of_rationalEq positive_of_le_pos positive_congr
  quadForm_pos_or_vecZero subMat_full matEq_gramMatrix_metricGram
  positivePivots_gramMatrix_of_nonzero_det symmetric_congr_matEq)
open RationalStarAlgebraTraceForm (blockMetric weightedTraceMetric)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq not_nonzero_of_rationalEq_zero
  le_of_add_le_add_left)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Local Arithmetic and Matrix Helpers -/

@[simp] private theorem subst_inst_shift {k : ℕ} (u t : PTm k) :
    Syn.subst (Syn.inst u) (Syn.shift t) = t := by
  rw [Syn.subst_shift]
  change Syn.subst var t = t
  exact Syn.subst_id t

@[simp] private theorem up_var_zero {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.up σ 0 = var 0 := by
  simp only [Syn.up_zero]

@[simp] private theorem subst_up_shift_var {k : ℕ} (t : PTm k) :
    Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin (k + 1) => var i.succ) (Syn.subst (fun i : Fin k => var i.succ) t) := by
  change Syn.subst (Syn.up (fun i : Fin k => var i.succ)) (Syn.shift t) =
    Syn.shift (Syn.subst (fun i : Fin k => var i.succ) t)
  rw [Syn.subst_shift, Syn.shift_subst]
  simp

@[simp] private theorem subst_zero' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (zero : PTm k) = (zero : PTm l) := by
  simp [PTm.subst_zero]

@[simp] private theorem subst_one' {k l : ℕ} (σ : Fin k → PTm l) :
    Syn.subst σ (one : PTm k) = (one : PTm l) := by
  simp [one, PTm.subst_succ, PTm.subst_zero]

@[simp] private theorem shift_zero_eq {k : ℕ} :
    Syn.shift (zero : PTm k) = (zero : PTm (k + 1)) := by
  simp [Syn.shift, PTm.subst_zero]

@[simp] private theorem shift_one_eq {k : ℕ} :
    Syn.shift (one : PTm k) = (one : PTm (k + 1)) := by
  simp [Syn.shift, one, PTm.subst_succ, PTm.subst_zero]

private theorem zero_lt_one : Γ ⊢[PRAAx] lt zero one := le_refl one

private theorem scalar_one_positive : Γ ⊢[PRAAx] positive (scalarOne : PTm n) := by
  have hr : Γ ⊢[PRAAx] RationalArithmetic.represents (scalarOne : PTm n) (ZT.ofNat one) one :=
    normalize_preserves_value (ZT.ofNat one) one (le_refl one)
  have he := ZT.toZ_eq hr
  have hNat : Γ ⊢[PRAAx] (numeratorOf (scalarOne : PTm n)).pos ≐
      (numeratorOf (scalarOne : PTm n)).neg + one * denominatorOf (scalarOne : PTm n) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
    simp only [ZT.toZ] at he
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, Q.mk_one, map_add, map_mul, map_one]
    linear_combination -he
  have hP := denominator_positive (Γ := Γ) (scalarOne : PTm n)
  ipra_le sl hP with natEq hNat

private theorem scalar_one_nonzero : Γ ⊢[PRAAx] nonzero (scalarOne : PTm n) :=
  positive_nonzero scalar_one_positive

private theorem positive_natCode_of_pos {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] positive (natCode k) := by
  have hr := natCode_represents (Γ := Γ) k
  have he := ZT.toZ_eq hr
  have hNat : Γ ⊢[PRAAx] (numeratorOf (natCode k)).pos ≐
      (numeratorOf (natCode k)).neg + k * denominatorOf (natCode k) := by
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at he
    simp only [ZT.toZ] at he
    apply deriveNat
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul]
    linear_combination -he
  have hP : Γ ⊢[PRAAx] le one (k * denominatorOf (natCode k)) :=
    positive_product hk (denominator_positive _)
  ipra_le sl hP with natEq hNat

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a := zero_add a
private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) := le_add_right a b
private theorem ipra_add_one_eq_succ (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (add_succ a zero).eqTrans (congrSucc (add_zero a))

private theorem ipra_add_lt_add_left (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (c + a) (c + b) :=
  le_congr (add_succ c a) (.eqRefl (c + b)) (add_le_add_left c h)

private theorem ipra_lt_add_right (c : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt a (b + c) :=
  le_trans h (ipra_le_add_right b c)

private theorem ipra_add_monus_lt {p q i : PTm n} (hpi : Γ ⊢[PRAAx] le p i)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) : Γ ⊢[PRAAx] lt (PTm.monus i p) q :=
  le_of_add_le_add_left (le_congr ((add_succ p (PTm.monus i p)).eqTrans
    (congrSucc (eq_add_of_le hpi).eqSymm)).eqSymm (.eqRefl (p + q)) hi)

private theorem positive_add_nonneg {a b : PTm n}
    (ha : Γ ⊢[PRAAx] positive a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b) :
    Γ ⊢[PRAAx] positive (add a b) :=
  positive_of_le_pos ha
    (rationalLE_of_rationalEq_left
      (rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a))
      (rationalLE_add_nonneg (reflexive a) hb))

private theorem positive_add_nonneg_left {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] positive b) :
    Γ ⊢[PRAAx] positive (add a b) :=
  positive_of_rationalEq (positive_add_nonneg hb ha) (rationalEq_of_eq (add_commutative b a))

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem matEq_matAdd_hcatMat (A₁ B₁ A₂ B₂ M P Q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (hcatMat A₁ B₁ M P Q) (hcatMat A₂ B₂ M P Q) M (P + Q))
      (hcatMat (matAdd A₁ A₂ M P) (matAdd B₁ B₂ M Q) M P Q) M (P + Q) := by
  refine matEq_intro _ _ M (P + Q) ?_
  let A₁₂ := Syn.shift (Syn.shift A₁); let B₁₂ := Syn.shift (Syn.shift B₁)
  let A₂₂ := Syn.shift (Syn.shift A₂); let B₂₂ := Syn.shift (Syn.shift B₂)
  let M₂ := Syn.shift (Syn.shift M); let P₂ := Syn.shift (Syn.shift P); let Q₂ := Syn.shift (Syn.shift Q)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j (P₂ + Q₂) :: lt i M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Δ ⊢[PRAAx] lt i M₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt j (P₂ + Q₂) := Prf.hyp0
  have ha := matAdd_at (hcatMat A₁₂ B₁₂ M₂ P₂ Q₂) (hcatMat A₂₂ B₂₂ M₂ P₂ Q₂) M₂ (P₂ + Q₂) i j hi hj
  have eq : Δ ⊢[PRAAx]
      cell (matAdd (hcatMat A₁₂ B₁₂ M₂ P₂ Q₂) (hcatMat A₂₂ B₂₂ M₂ P₂ Q₂) M₂ (P₂ + Q₂)) i j ≐
      cell (hcatMat (matAdd A₁₂ A₂₂ M₂ P₂) (matAdd B₁₂ B₂₂ M₂ Q₂) M₂ P₂ Q₂) i j := by
    refine .orE (lt_or_le j P₂) ?_ ?_
    · exact ha.wk.eqTrans
        ((add_congr (hcatMat_left A₁₂ B₁₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0)
          (hcatMat_left A₂₂ B₂₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0)).eqTrans
          ((matAdd_at A₁₂ A₂₂ M₂ P₂ i j hi.wk Prf.hyp0).eqSymm.eqTrans
            (hcatMat_left (matAdd A₁₂ A₂₂ M₂ P₂) (matAdd B₁₂ B₂₂ M₂ Q₂) M₂ P₂ Q₂ i j hi.wk Prf.hyp0).eqSymm))
    · have hjq : (le P₂ j :: Δ) ⊢[PRAAx] lt (PTm.monus j P₂) Q₂ :=
        ipra_add_monus_lt Prf.hyp0 hj.wk
      exact ha.wk.eqTrans
        ((add_congr (hcatMat_right A₁₂ B₁₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0 hj.wk)
          (hcatMat_right A₂₂ B₂₂ M₂ P₂ Q₂ i j hi.wk Prf.hyp0 hj.wk)).eqTrans
          ((matAdd_at B₁₂ B₂₂ M₂ Q₂ i (PTm.monus j P₂) hi.wk hjq).eqSymm.eqTrans
            (hcatMat_right (matAdd A₁₂ A₂₂ M₂ P₂) (matAdd B₁₂ B₂₂ M₂ Q₂) M₂ P₂ Q₂ i j
              hi.wk Prf.hyp0 hj.wk).eqSymm))
  simpa only [Δ, A₁₂, B₁₂, A₂₂, B₂₂, M₂, P₂, Q₂, i, j, Syn.shift, subst_matAdd, subst_hcatMat,
    PTm.subst_add] using rationalEq_of_eq eq

/-! ## Section 1: Predicates `posSemiDef`, `posDef`, `loewnerLe` & Quadratic-Form Algebra -/

/-- `H` is positive semidefinite of order `m` (`∀ v, 0 ≤ vᵀ H v`). -/
def posSemiDef (H m : PTm n) : Fm PTm n :=
  .all (rationalLE scalarZero (quadForm (Syn.shift H) (var 0) (Syn.shift m)))

/-- `H` is strictly positive definite of order `m` (`∀ v, vecZero v m ∨ 0 < vᵀ H v`). -/
def posDef (H m : PTm n) : Fm PTm n :=
  .all (vecZero (var 0) (Syn.shift m) ⋎ positive (quadForm (Syn.shift H) (var 0) (Syn.shift m)))

/-- Rational Loewner partial order `A ⪯ B` of order `m` (`∀ v, vᵀ A v ≤ vᵀ B v`). -/
def loewnerLe (A B m : PTm n) : Fm PTm n :=
  .all (rationalLE (quadForm (Syn.shift A) (var 0) (Syn.shift m))
    (quadForm (Syn.shift B) (var 0) (Syn.shift m)))

ipra_subst posSemiDef [subst_rationalLE, subst_quadForm, subst_scalarZero, Syn.subst_shift, Syn.shift_subst]
ipra_subst posDef [subst_vecZero, subst_positive, subst_quadForm, Syn.subst_shift, Syn.shift_subst]
ipra_subst loewnerLe [subst_rationalLE, subst_quadForm, Syn.subst_shift, Syn.shift_subst]

theorem posSemiDef_at {H v m : PTm n} (h : Γ ⊢[PRAAx] posSemiDef H m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (quadForm H v m) := by
  have he := h.allE v
  simpa only [subst_rationalLE, subst_scalarZero, subst_quadForm, Syn.subst_var,
    Syn.inst_zero, subst_inst_shift] using he

theorem posDef_at {H v m : PTm n} (h : Γ ⊢[PRAAx] posDef H m) :
    Γ ⊢[PRAAx] vecZero v m ⋎ positive (quadForm H v m) := by
  have he := h.allE v
  simpa only [Fm.subst_or, subst_vecZero, subst_positive, subst_quadForm, Syn.subst_var,
    Syn.inst_zero, subst_inst_shift] using he

theorem loewnerLe_at {A B v m : PTm n} (h : Γ ⊢[PRAAx] loewnerLe A B m) :
    Γ ⊢[PRAAx] rationalLE (quadForm A v m) (quadForm B v m) := by
  have he := h.allE v
  simpa only [subst_rationalLE, subst_quadForm, Syn.subst_var, Syn.inst_zero, subst_inst_shift]
    using he

theorem vecZero_at {v m i : PTm n} (hv : Γ ⊢[PRAAx] vecZero v m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell v i zero) scalarZero := by
  have he := hv.allE i
  simp only [Fm.subst_imp, subst_lt, subst_rationalEq, subst_cell, subst_scalarZero,
    PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at he
  exact he.impE hi

theorem vecZero_congr_matEq {u v m : PTm n}
    (huv : Γ ⊢[PRAAx] matEq u v m one) (hu : Γ ⊢[PRAAx] vecZero u m) :
    Γ ⊢[PRAAx] vecZero v m := by
  unfold vecZero
  refine .allI (.impI ?_)
  let i : PTm (n + 1) := var 0
  let u₁ := Syn.shift u; let v₁ := Syn.shift v; let m₁ := Syn.shift m
  let Δ := lt i m₁ :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m₁ := Prf.hyp0
  have huv0 : (Γ.map Fm.shift) ⊢[PRAAx] matEq u₁ v₁ m₁ one := by
    simpa only [u₁, v₁, m₁, Fm.shift, Syn.shift, subst_matEq, subst_one'] using huv.shift
  have hu0 : (Γ.map Fm.shift) ⊢[PRAAx] vecZero u₁ m₁ := by
    simpa only [u₁, m₁, Fm.shift, Syn.shift, subst_vecZero] using hu.shift
  exact rationalEq_trans (rationalEq_symm (matEq_at huv0.wk hi zero_lt_one)) (vecZero_at hu0.wk hi)

theorem vecZero_zeroMat (m : PTm n) : Γ ⊢[PRAAx] vecZero (zeroMat m one) m := by
  unfold vecZero
  refine .allI (.impI ?_)
  let i : PTm (n + 1) := var 0
  let m₁ := Syn.shift m
  let Δ := lt i m₁ :: Γ.map Fm.shift
  have hz : Δ ⊢[PRAAx] cell (zeroMat m₁ one) i zero ≐ scalarZero :=
    zeroMat_at m₁ one i zero Prf.hyp0 zero_lt_one
  simpa only [Δ, m₁, i, Syn.shift, subst_zeroMat, subst_one'] using rationalEq_of_eq hz

theorem matEq_zeroMat_of_vecZero {v m : PTm n} (hv : Γ ⊢[PRAAx] vecZero v m) :
    Γ ⊢[PRAAx] matEq v (zeroMat m one) m one := by
  refine matEq_intro v (zeroMat m one) m one ?_
  let v₂ := Syn.shift (Syn.shift v)
  let m₂ := Syn.shift (Syn.shift m)
  let o₂ := Syn.shift (Syn.shift (one : PTm n))
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j o₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hv₂ : Δ ⊢[PRAAx] vecZero v₂ m₂ := by
    simpa only [Δ, v₂, m₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_vecZero] using hv.shift.shift.wk.wk
  have hj0 : Δ ⊢[PRAAx] j ≐ zero := by
    have hlt1 : Δ ⊢[PRAAx] lt j one := by
      simpa only [Δ, o₂, shift_one_eq] using Prf.hyp0
    exact le_antisymm (le_of_add_le_add_right (c := one)
      (le_congr (ipra_add_one_eq_succ j).eqSymm (ipra_zero_add one).eqSymm hlt1)) (zero_le j)
  have hat := vecZero_at hv₂ (Prf.hyp1 : Δ ⊢[PRAAx] lt i m₂)
  have hz : Δ ⊢[PRAAx] cell (zeroMat m₂ o₂) i j ≐ scalarZero :=
    zeroMat_at m₂ o₂ i j Prf.hyp1 Prf.hyp0
  have heq := rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl v₂) (.eqRefl i) hj0))
    (rationalEq_trans hat (rationalEq_of_eq hz.eqSymm))
  simpa only [Δ, v₂, m₂, o₂, i, j, Syn.shift, subst_zeroMat] using heq

theorem posDef_of_nonzero_entry {H v m i : PTm n}
    (h : Γ ⊢[PRAAx] posDef H m) (hi : Γ ⊢[PRAAx] lt i m) (hnz : Γ ⊢[PRAAx] nonzero (cell v i zero)) :
    Γ ⊢[PRAAx] positive (quadForm H v m) := by
  refine .orE (posDef_at h) ?_ Prf.hyp0
  have hz := vecZero_at (Γ := vecZero v m :: Γ) Prf.hyp0 hi.wk
  exact not_nonzero_of_rationalEq_zero hz hnz.wk

theorem quadForm_congr_dim {H u m m' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] quadForm H u m ≐ quadForm H u m' := by
  ipra_congr (quadForm (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl H, .eqRefl u, hm]
    using [subst_quadForm]

theorem quadForm_congr_matEq {H₁ H₂ u m : PTm n}
    (hH : Γ ⊢[PRAAx] matEq H₁ H₂ m m) :
    Γ ⊢[PRAAx] rationalEq (quadForm H₁ u m) (quadForm H₂ u m) :=
  bilinearForm_congr_matEq hH

theorem bilinearForm_congr_vec {H u₁ u₂ v₁ v₂ m : PTm n}
    (hu : Γ ⊢[PRAAx] matEq u₁ u₂ m one) (hv : Γ ⊢[PRAAx] matEq v₁ v₂ m one) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u₁ v₁ m) (bilinearForm H u₂ v₂ m) :=
  matEq_at (matMul_congr_matEq (matMul_congr_left H one m m (transpose_congr_matEq hu)) hv)
    zero_lt_one zero_lt_one

theorem quadForm_congr_vec {H u₁ u₂ m : PTm n}
    (hu : Γ ⊢[PRAAx] matEq u₁ u₂ m one) :
    Γ ⊢[PRAAx] rationalEq (quadForm H u₁ m) (quadForm H u₂ m) :=
  bilinearForm_congr_vec hu hu

theorem bilinearForm_symm {H u v m : PTm n} (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u v m) (bilinearForm H v u m) := by
  let M := matMul (matMul (transpose u m one) H one m m) v one m one
  have hHT := symmetric_to_matEq_transpose hSym
  have hTr : Γ ⊢[PRAAx] matEq (transpose M one one)
      (matMul (matMul (transpose v m one) H one m m) u one m one) one one := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_matMul (matMul (transpose u m one) H one m m) v one m one
    have t2 := matMul_congr_right (transpose v m one) one m one
      (matEq_trans (transpose_matMul (transpose u m one) H one m m)
        (matMul_congr_matEq hHT (transpose_transpose u m one)))
    have t3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose v m one) H u one m m one)
    exact matEq_trans t1 (matEq_trans t2 t3)
  have h00 : Γ ⊢[PRAAx] _ := transpose_lookup M one one zero zero zero_lt_one zero_lt_one
  exact rationalEq_trans (rationalEq_of_eq h00.eqSymm) (matEq_at hTr zero_lt_one zero_lt_one)

theorem bilinearForm_add_left (H u₁ u₂ v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H (matAdd u₁ u₂ m one) v m)
      (add (bilinearForm H u₁ v m) (bilinearForm H u₂ v m)) := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left H one m m (transpose_matAdd u₁ u₂ m one)
  have h2 := matEq_trans h1 (matMul_add_left (transpose u₁ m one) (transpose u₂ m one) H one m m)
  have h3 := matEq_trans (matMul_congr_left v one m one h2)
    (matMul_add_left (matMul (transpose u₁ m one) H one m m)
      (matMul (transpose u₂ m one) H one m m) v one m one)
  exact rationalEq_trans (matEq_at h3 zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matAdd_at _ _ one one zero zero zero_lt_one zero_lt_one))

theorem bilinearForm_add_right (H u v₁ v₂ m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u (matAdd v₁ v₂ m one) m)
      (add (bilinearForm H u v₁ m) (bilinearForm H u v₂ m)) := by
  have h : Γ ⊢[PRAAx] _ := matMul_add_right (matMul (transpose u m one) H one m m) v₁ v₂ one m one
  exact rationalEq_trans (matEq_at h zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matAdd_at _ _ one one zero zero zero_lt_one zero_lt_one))

theorem bilinearForm_neg_left (H u v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H (matNeg u m one) v m) (negative (bilinearForm H u v m)) := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left H one m m (transpose_matNeg u m one)
  have h2 := matEq_trans h1 (matMul_neg_left (transpose u m one) H one m m)
  have h3 := matEq_trans (matMul_congr_left v one m one h2)
    (matMul_neg_left (matMul (transpose u m one) H one m m) v one m one)
  exact rationalEq_trans (matEq_at h3 zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matNeg_at _ one one zero zero zero_lt_one zero_lt_one))

theorem bilinearForm_neg_right (H u v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u (matNeg v m one) m) (negative (bilinearForm H u v m)) := by
  have h : Γ ⊢[PRAAx] _ := matMul_neg_right (matMul (transpose u m one) H one m m) v one m one
  exact rationalEq_trans (matEq_at h zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matNeg_at _ one one zero zero zero_lt_one zero_lt_one))

theorem bilinearForm_sub_left (H u₁ u₂ v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H (matSub u₁ u₂ m one) v m)
      (RationalDivision.subtract (bilinearForm H u₁ v m) (bilinearForm H u₂ v m)) := by
  unfold matSub
  exact rationalEq_trans (bilinearForm_add_left H u₁ (matNeg u₂ m one) v m)
    (rationalEq_add_congr (rationalEq_refl _) (bilinearForm_neg_left H u₂ v m))

theorem bilinearForm_sub_right (H u v₁ v₂ m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (bilinearForm H u (matSub v₁ v₂ m one) m)
      (RationalDivision.subtract (bilinearForm H u v₁ m) (bilinearForm H u v₂ m)) := by
  unfold matSub
  exact rationalEq_trans (bilinearForm_add_right H u v₁ (matNeg v₂ m one) m)
    (rationalEq_add_congr (rationalEq_refl _) (bilinearForm_neg_right H u v₂ m))

theorem quadForm_add_expand (H u v m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (matAdd u v m one) m)
      (add (add (quadForm H u m) (bilinearForm H u v m))
        (add (bilinearForm H v u m) (quadForm H v m))) := by
  unfold quadForm
  exact rationalEq_trans (bilinearForm_add_left H u v (matAdd u v m one) m)
    (rationalEq_add_congr (bilinearForm_add_right H u u v m) (bilinearForm_add_right H v u v m))

theorem quadForm_add_split (H u v m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (matAdd u v m one) m)
      (add (quadForm H u m)
        (add (add (bilinearForm H u v m) (bilinearForm H u v m)) (quadForm H v m))) := by
  have h1 : Γ ⊢[PRAAx] rationalEq (quadForm H (matAdd u v m one) m)
      (add (add (quadForm H u m) (bilinearForm H u v m))
        (add (bilinearForm H v u m) (quadForm H v m))) :=
    quadForm_add_expand H u v m
  have hSymUV := rationalEq_symm (bilinearForm_symm (u := u) (v := v) hSym)
  have h2 : Γ ⊢[PRAAx] rationalEq
      (add (add (quadForm H u m) (bilinearForm H u v m))
        (add (bilinearForm H v u m) (quadForm H v m)))
      (add (add (quadForm H u m) (bilinearForm H u v m))
        (add (bilinearForm H u v m) (quadForm H v m))) :=
    rationalEq_add_congr
      (rationalEq_refl (add (quadForm H u m) (bilinearForm H u v m)))
      (rationalEq_add_congr hSymUV (rationalEq_refl (quadForm H v m)))
  have hAssoc : Γ ⊢[PRAAx] rationalEq
      (add (add (quadForm H u m) (bilinearForm H u v m))
        (add (bilinearForm H u v m) (quadForm H v m)))
      (add (quadForm H u m)
        (add (bilinearForm H u v m) (add (bilinearForm H u v m) (quadForm H v m)))) :=
    rationalEq_of_eq (add_associative (quadForm H u m) (bilinearForm H u v m)
      (add (bilinearForm H u v m) (quadForm H v m)))
  have hInner : Γ ⊢[PRAAx] rationalEq
      (add (quadForm H u m)
        (add (bilinearForm H u v m) (add (bilinearForm H u v m) (quadForm H v m))))
      (add (quadForm H u m)
        (add (add (bilinearForm H u v m) (bilinearForm H u v m)) (quadForm H v m))) :=
    rationalEq_add_congr (rationalEq_refl (quadForm H u m))
      (rationalEq_symm (rationalEq_of_eq (add_associative (bilinearForm H u v m)
        (bilinearForm H u v m) (quadForm H v m))))
  exact rationalEq_trans h1 (rationalEq_trans h2 (rationalEq_trans hAssoc hInner))

theorem quadForm_zero_vec (H m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (zeroMat m one) m) scalarZero := by
  unfold quadForm bilinearForm
  have h : Γ ⊢[PRAAx] _ := matMul_zero_right one m one (matMul (transpose (zeroMat m one) m one) H one m m)
  exact rationalEq_trans (matEq_at h zero_lt_one zero_lt_one)
    (rationalEq_of_eq (zeroMat_at one one zero zero zero_lt_one zero_lt_one))

theorem quadForm_neg (H u m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (matNeg u m one) m) (quadForm H u m) := by
  unfold quadForm
  have h1 : Γ ⊢[PRAAx] _ := rationalEq_trans (bilinearForm_neg_left H u (matNeg u m one) m)
    (rationalEq_of_eq (negative_rationalEq_congr (bilinearForm_neg_right H u u m)))
  exact rationalEq_trans h1 (rationalEq_trans (rationalEq_of_eq (negative_involution _))
    (rationalEq_recode _))

theorem quadForm_matAdd_metric (A B u m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (matAdd A B m m) u m)
      (add (quadForm A u m) (quadForm B u m)) := by
  unfold quadForm bilinearForm
  have h1 : Γ ⊢[PRAAx] _ := matMul_add_right (transpose u m one) A B one m m
  have h2 := matEq_trans (matMul_congr_left u one m one h1)
    (matMul_add_left (matMul (transpose u m one) A one m m)
      (matMul (transpose u m one) B one m m) u one m one)
  exact rationalEq_trans (matEq_at h2 zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matAdd_at _ _ one one zero zero zero_lt_one zero_lt_one))

theorem quadForm_matNeg_metric (A u m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (matNeg A m m) u m) (negative (quadForm A u m)) := by
  unfold quadForm bilinearForm
  have h1 : Γ ⊢[PRAAx] _ := matMul_neg_right (transpose u m one) A one m m
  have h2 := matEq_trans (matMul_congr_left u one m one h1)
    (matMul_neg_left (matMul (transpose u m one) A one m m) u one m one)
  exact rationalEq_trans (matEq_at h2 zero_lt_one zero_lt_one)
    (rationalEq_of_eq (matNeg_at _ one one zero zero zero_lt_one zero_lt_one))

theorem quadForm_matSub_metric (A B u m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (matSub A B m m) u m)
      (RationalDivision.subtract (quadForm A u m) (quadForm B u m)) := by
  unfold matSub
  exact rationalEq_trans (quadForm_matAdd_metric A (matNeg B m m) u m)
    (rationalEq_add_congr (rationalEq_refl _) (quadForm_matNeg_metric B u m))

theorem quadForm_scaleMat (c H u m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (scaleMat c H m m) u m) (multiply c (quadForm H u m)) := by
  unfold quadForm bilinearForm
  have h1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left c (transpose u m one) H one m m
  have h2 := matEq_trans (matMul_congr_left u one m one h1)
    (scaleMat_mul_right c (matMul (transpose u m one) H one m m) u one m one)
  exact rationalEq_trans (matEq_at h2 zero_lt_one zero_lt_one)
    (rationalEq_of_eq (scaleMat_at c _ one one zero zero zero_lt_one zero_lt_one))

theorem quadForm_metricGram (H V w m u : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (metricGram H V m u) w u)
      (quadForm H (matMul V w m u one) m) := by
  unfold quadForm bilinearForm metricGram
  let wT := transpose w u one
  let VH := matMul (transpose V m u) H u m m
  have a1 : Γ ⊢[PRAAx] _ := matMul_congr_left w one u one
    (matEq_symm (matMul_assoc wT VH V one u m u))
  have a2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul wT VH one u m) V w one m u one
  have a3 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul V w m u one) one m one
    (matEq_symm (matMul_assoc wT (transpose V m u) H one u m m))
  have a4 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul V w m u one) one m one
    (matMul_congr_left H one m m (matEq_symm (transpose_matMul V w m u one)))
  exact matEq_at (matEq_trans a1 (matEq_trans a2 (matEq_trans a3 a4))) zero_lt_one zero_lt_one

theorem quadForm_stdBasisVec (H m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (quadForm H (stdBasisVec m i) m) (cell H i i) :=
  bilinearForm_stdBasisVec H m i i hi hi

theorem symmetric_principal_subMat {H r k m : PTm n}
    (hrk : Γ ⊢[PRAAx] le (r + k) m) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] symmetric (subMat H r r k k) k := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ k k ?_)
  let H₂ := Syn.shift (Syn.shift H); let r₂ := Syn.shift (Syn.shift r)
  let k₂ := Syn.shift (Syn.shift k); let m₂ := Syn.shift (Syn.shift m)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j k₂ :: lt i k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hrk₂ : Δ ⊢[PRAAx] le (r₂ + k₂) m₂ := by
    simpa only [Δ, r₂, k₂, m₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_le, PTm.subst_add] using hrk.shift.shift.wk.wk
  have hSym₂ : Δ ⊢[PRAAx] symmetric H₂ m₂ := by
    simpa only [Δ, H₂, m₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_symmetric] using hSym.shift.shift.wk.wk
  have hri : Δ ⊢[PRAAx] lt (r₂ + i) m₂ := le_trans (ipra_add_lt_add_left r₂ Prf.hyp1) hrk₂
  have hrj : Δ ⊢[PRAAx] lt (r₂ + j) m₂ := le_trans (ipra_add_lt_add_left r₂ Prf.hyp0) hrk₂
  have ht : Δ ⊢[PRAAx] cell (transpose (subMat H₂ r₂ r₂ k₂ k₂) k₂ k₂) i j ≐
      cell (subMat H₂ r₂ r₂ k₂ k₂) j i :=
    transpose_lookup (subMat H₂ r₂ r₂ k₂ k₂) k₂ k₂ i j Prf.hyp1 Prf.hyp0
  have h1 : Δ ⊢[PRAAx] cell (subMat H₂ r₂ r₂ k₂ k₂) j i ≐ cell H₂ (r₂ + j) (r₂ + i) :=
    subMat_at H₂ r₂ r₂ k₂ k₂ j i Prf.hyp0 Prf.hyp1
  have h2 : Δ ⊢[PRAAx] cell (subMat H₂ r₂ r₂ k₂ k₂) i j ≐ cell H₂ (r₂ + i) (r₂ + j) :=
    subMat_at H₂ r₂ r₂ k₂ k₂ i j Prf.hyp1 Prf.hyp0
  have hS := symmetric_at hSym₂ hrj hri
  have hres := rationalEq_trans (rationalEq_of_eq (ht.eqTrans h1))
    (rationalEq_trans hS (rationalEq_of_eq h2.eqSymm))
  simpa only [Δ, H₂, r₂, k₂, i, j, Syn.shift, subst_transpose, subst_subMat] using hres

theorem symmetric_scaleMat (c H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] symmetric (scaleMat c H m m) m := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ m m ?_)
  let c₂ := Syn.shift (Syn.shift c); let H₂ := Syn.shift (Syn.shift H); let m₂ := Syn.shift (Syn.shift m)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSym₂ : Δ ⊢[PRAAx] symmetric H₂ m₂ := by
    simpa only [Δ, H₂, m₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_symmetric] using hSym.shift.shift.wk.wk
  have ht : Δ ⊢[PRAAx] _ := transpose_lookup (scaleMat c₂ H₂ m₂ m₂) m₂ m₂ i j Prf.hyp1 Prf.hyp0
  have hs1 : Δ ⊢[PRAAx] _ := scaleMat_at c₂ H₂ m₂ m₂ j i Prf.hyp0 Prf.hyp1
  have hs2 : Δ ⊢[PRAAx] _ := scaleMat_at c₂ H₂ m₂ m₂ i j Prf.hyp1 Prf.hyp0
  have hS := symmetric_at hSym₂ Prf.hyp0 Prf.hyp1
  have hm := rationalEq_multiply_congr (rationalEq_refl c₂) hS
  have hres := rationalEq_trans (rationalEq_of_eq (ht.eqTrans hs1))
    (rationalEq_trans hm (rationalEq_of_eq hs2.eqSymm))
  simpa only [Δ, c₂, H₂, m₂, i, j, Syn.shift, subst_transpose, subst_scaleMat] using hres

theorem symmetric_matAdd (A B m : PTm n)
    (hA : Γ ⊢[PRAAx] symmetric A m) (hB : Γ ⊢[PRAAx] symmetric B m) :
    Γ ⊢[PRAAx] symmetric (matAdd A B m m) m :=
  symmetric_of_matEq_transpose
    (matEq_trans (transpose_matAdd A B m m)
      (matAdd_congr_matEq (symmetric_to_matEq_transpose hA) (symmetric_to_matEq_transpose hB)))

theorem symmetric_matSub (A B m : PTm n)
    (hA : Γ ⊢[PRAAx] symmetric A m) (hB : Γ ⊢[PRAAx] symmetric B m) :
    Γ ⊢[PRAAx] symmetric (matSub A B m m) m :=
  symmetric_of_matEq_transpose
    (matEq_trans (transpose_matSub A B m m)
      (matSub_congr_matEq (symmetric_to_matEq_transpose hA) (symmetric_to_matEq_transpose hB)))

theorem symmetric_blockDiagMat (A B p q : PTm n)
    (hA : Γ ⊢[PRAAx] symmetric A p) (hB : Γ ⊢[PRAAx] symmetric B q) :
    Γ ⊢[PRAAx] symmetric (blockDiagMat A B p q) (p + q) := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ (p + q) (p + q) ?_)
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let p₂ := Syn.shift (Syn.shift p); let q₂ := Syn.shift (Syn.shift q)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j (p₂ + q₂) :: lt i (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] symmetric A₂ p₂ := by
    simpa only [Δ, A₂, p₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_symmetric]
      using hA.shift.shift.wk.wk
  have hB₂ : Δ ⊢[PRAAx] symmetric B₂ q₂ := by
    simpa only [Δ, B₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply, subst_symmetric]
      using hB.shift.shift.wk.wk
  have ht : Δ ⊢[PRAAx] cell (transpose (blockDiagMat A₂ B₂ p₂ q₂) (p₂ + q₂) (p₂ + q₂)) i j ≐
      cell (blockDiagMat A₂ B₂ p₂ q₂) j i :=
    transpose_lookup (blockDiagMat A₂ B₂ p₂ q₂) (p₂ + q₂) (p₂ + q₂) i j Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx]
      rationalEq (cell (blockDiagMat A₂ B₂ p₂ q₂) j i) (cell (blockDiagMat A₂ B₂ p₂ q₂) i j) := by
    refine .orE (lt_or_le i p₂) ?_ ?_
    · refine .orE (lt_or_le j p₂) ?_ ?_
      · exact rationalEq_trans
          (rationalEq_of_eq (blockDiagMat_tl A₂ B₂ p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk))
          (rationalEq_trans (symmetric_at hA₂.wk.wk Prf.hyp0 Prf.hyp0.wk)
            (rationalEq_of_eq (blockDiagMat_tl A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0).eqSymm))
      · exact rationalEq_of_eq
          ((blockDiagMat_bl A₂ B₂ p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk.wk Prf.hyp0.wk).eqTrans
            (blockDiagMat_tr A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm)
    · refine .orE (lt_or_le j p₂) ?_ ?_
      · exact rationalEq_of_eq
          ((blockDiagMat_tr A₂ B₂ p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk Prf.hyp1.wk.wk).eqTrans
            (blockDiagMat_bl A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqSymm)
      · exact rationalEq_trans
          (rationalEq_of_eq (blockDiagMat_br A₂ B₂ p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk.wk
            Prf.hyp0.wk Prf.hyp1.wk.wk))
          (rationalEq_trans
            (symmetric_at hB₂.wk.wk (ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk)
              (ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk))
            (rationalEq_of_eq (blockDiagMat_br A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk
              Prf.hyp0 Prf.hyp0.wk.wk).eqSymm))
  simpa only [Δ, A₂, B₂, p₂, q₂, i, j, Syn.shift, subst_transpose, subst_blockDiagMat,
    PTm.subst_add] using rationalEq_trans (rationalEq_of_eq ht) eq

/-! ## Section 2: Block Quadratic-Form Splitting & Schur Completing-the-Square Identity -/

theorem matEq_blockDiagMat_blockUpperTri (A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q) (blockUpperTri A (zeroMat p q) B p q) (p + q) (p + q) := by
  refine matEq_intro _ _ (p + q) (p + q) ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let p₂ := Syn.shift (Syn.shift p); let q₂ := Syn.shift (Syn.shift q)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j (p₂ + q₂) :: lt i (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have eq : Δ ⊢[PRAAx]
      cell (blockDiagMat A₂ B₂ p₂ q₂) i j ≐ cell (blockUpperTri A₂ (zeroMat p₂ q₂) B₂ p₂ q₂) i j := by
    refine .orE (lt_or_le i p₂) ?_ ?_
    · refine .orE (lt_or_le j p₂) ?_ ?_
      · exact (blockDiagMat_tl A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0).eqTrans
          (blockUpperTri_tl A₂ (zeroMat p₂ q₂) B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0).eqSymm
      · have hjq : (le p₂ j :: lt i p₂ :: Δ) ⊢[PRAAx] lt (PTm.monus j p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        exact (blockDiagMat_tr A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk).eqTrans
          ((zeroMat_at p₂ q₂ i (PTm.monus j p₂) Prf.hyp0.wk hjq).eqSymm.eqTrans
            (blockUpperTri_tr A₂ (zeroMat p₂ q₂) B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm)
    · refine .orE (lt_or_le j p₂) ?_ ?_
      · exact (blockDiagMat_bl A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqTrans
          (blockUpperTri_bl A₂ (zeroMat p₂ q₂) B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqSymm
      · exact (blockDiagMat_br A₂ B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk).eqTrans
          (blockUpperTri_br A₂ (zeroMat p₂ q₂) B₂ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk
            Prf.hyp0 Prf.hyp0.wk.wk).eqSymm
  simpa only [Δ, A₂, B₂, p₂, q₂, i, j, Syn.shift, subst_blockDiagMat, subst_blockUpperTri,
    subst_zeroMat, PTm.subst_add] using rationalEq_of_eq eq

theorem matMul_blockUpperTri_vcat (A₁₁ A₁₂ A₂₂ X Y p q N : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockUpperTri A₁₁ A₁₂ A₂₂ p q) (vcatMat X Y p q N) (p + q) (p + q) N)
      (vcatMat (matAdd (matMul A₁₁ X p p N) (matMul A₁₂ Y p q N) p N) (matMul A₂₂ Y q q N) p q N)
      (p + q) N := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_vcat_left (hcatMat A₁₁ A₁₂ p p q) (hcatMat (zeroMat q p) A₂₂ q p q)
    (vcatMat X Y p q N) p q (p + q) N
  have hTop : Γ ⊢[PRAAx] _ := matMul_hcat_vcat A₁₁ A₁₂ X Y p p q N
  have hBot : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_vcat (zeroMat q p) A₂₂ X Y q p q N)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left q p N X) (matEq_refl _ q N))
      (matAdd_zero_left _ q N))
  exact matEq_trans h1 (matEq_vcatMat hTop hBot)

theorem matMul_blockUpperTri (A₁₁ A₁₂ A₂₂ B₁₁ B₁₂ B₂₂ p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockUpperTri A₁₁ A₁₂ A₂₂ p q) (blockUpperTri B₁₁ B₁₂ B₂₂ p q) (p + q) (p + q) (p + q))
      (blockUpperTri (matMul A₁₁ B₁₁ p p p)
        (matAdd (matMul A₁₁ B₁₂ p p q) (matMul A₁₂ B₂₂ p q q) p q)
        (matMul A₂₂ B₂₂ q q q) p q) (p + q) (p + q) := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_blockUpperTri_vcat A₁₁ A₁₂ A₂₂
    (hcatMat B₁₁ B₁₂ p p q) (hcatMat (zeroMat q p) B₂₂ q p q) p q (p + q)
  have ht1 : Γ ⊢[PRAAx] _ := matMul_hcat_right A₁₁ B₁₁ B₁₂ p p p q
  have ht2 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_right A₁₂ (zeroMat q p) B₂₂ p q p q)
    (matEq_hcatMat (matMul_zero_right p q p A₁₂) (matEq_refl _ p q))
  have hTop := matEq_trans (matAdd_congr_matEq ht1 ht2)
    (matEq_trans (matEq_matAdd_hcatMat _ _ _ _ p p q)
      (matEq_hcatMat (matAdd_zero_right _ p p) (matEq_refl _ p q)))
  have hBot : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_right A₂₂ (zeroMat q p) B₂₂ q q p q)
    (matEq_hcatMat (matMul_zero_right q q p A₂₂) (matEq_refl _ q q))
  exact matEq_trans h1 (matEq_vcatMat hTop hBot)

theorem transpose_blockUpperTri (A₁₁ A₁₂ A₂₂ p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (transpose (blockUpperTri A₁₁ A₁₂ A₂₂ p q) (p + q) (p + q))
      (blockLowerTri (transpose A₁₁ p p) (transpose A₁₂ p q) (transpose A₂₂ q q) p q)
      (p + q) (p + q) := by
  refine matEq_intro _ _ (p + q) (p + q) ?_
  let A₁₁' := Syn.shift (Syn.shift A₁₁); let A₁₂' := Syn.shift (Syn.shift A₁₂)
  let A₂₂' := Syn.shift (Syn.shift A₂₂)
  let p₂ := Syn.shift (Syn.shift p); let q₂ := Syn.shift (Syn.shift q)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j (p₂ + q₂) :: lt i (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have ht : Δ ⊢[PRAAx] _ := transpose_lookup (blockUpperTri A₁₁' A₁₂' A₂₂' p₂ q₂) (p₂ + q₂) (p₂ + q₂) i j
    Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx]
      cell (transpose (blockUpperTri A₁₁' A₁₂' A₂₂' p₂ q₂) (p₂ + q₂) (p₂ + q₂)) i j ≐
      cell (blockLowerTri (transpose A₁₁' p₂ p₂) (transpose A₁₂' p₂ q₂) (transpose A₂₂' q₂ q₂) p₂ q₂) i j := by
    refine .orE (lt_or_le i p₂) ?_ ?_
    · refine .orE (lt_or_le j p₂) ?_ ?_
      · exact ht.wk.wk.eqTrans
          ((blockUpperTri_tl A₁₁' A₁₂' A₂₂' p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk).eqTrans
            ((transpose_lookup A₁₁' p₂ p₂ i j Prf.hyp0.wk Prf.hyp0).eqSymm.eqTrans
              (blockLowerTri_tl _ _ _ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0).eqSymm))
      · exact ht.wk.wk.eqTrans
          ((blockUpperTri_bl A₁₁' A₁₂' A₂₂' p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk.wk Prf.hyp0.wk).eqTrans
            (blockLowerTri_tr _ _ _ p₂ q₂ i j Prf.hyp0.wk Prf.hyp0 Prf.hyp0.wk.wk).eqSymm)
    · refine .orE (lt_or_le j p₂) ?_ ?_
      · have hiq : (lt j p₂ :: le p₂ i :: Δ) ⊢[PRAAx] lt (PTm.monus i p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        exact ht.wk.wk.eqTrans
          ((blockUpperTri_tr A₁₁' A₁₂' A₂₂' p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk Prf.hyp1.wk.wk).eqTrans
            ((transpose_lookup A₁₂' p₂ q₂ (PTm.monus i p₂) j hiq Prf.hyp0).eqSymm.eqTrans
              (blockLowerTri_bl _ _ _ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0).eqSymm))
      · have hiq : (le p₂ j :: le p₂ i :: Δ) ⊢[PRAAx] lt (PTm.monus i p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
        have hjq : (le p₂ j :: le p₂ i :: Δ) ⊢[PRAAx] lt (PTm.monus j p₂) q₂ :=
          ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        exact ht.wk.wk.eqTrans
          ((blockUpperTri_br A₁₁' A₁₂' A₂₂' p₂ q₂ j i Prf.hyp0 Prf.hyp0.wk.wk
              Prf.hyp0.wk Prf.hyp1.wk.wk).eqTrans
            ((transpose_lookup A₂₂' q₂ q₂ (PTm.monus i p₂) (PTm.monus j p₂) hiq hjq).eqSymm.eqTrans
              (blockLowerTri_br _ _ _ p₂ q₂ i j Prf.hyp0.wk Prf.hyp1.wk.wk
                Prf.hyp0 Prf.hyp0.wk.wk).eqSymm))
  simpa only [Δ, A₁₁', A₁₂', A₂₂', p₂, q₂, i, j, Syn.shift, subst_transpose,
    subst_blockUpperTri, subst_blockLowerTri, PTm.subst_add] using rationalEq_of_eq eq

theorem quadForm_blockDiagMat (A B x y p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm (blockDiagMat A B p q) (vcatMat x y p q one) (p + q))
      (add (quadForm A x p) (quadForm B y q)) := by
  let v := vcatMat x y p q one
  have hMv : Γ ⊢[PRAAx] matEq (matMul (blockDiagMat A B p q) v (p + q) (p + q) one)
      (vcatMat (matMul A x p p one) (matMul B y q q one) p q one) (p + q) one := by
    have t1 : Γ ⊢[PRAAx] _ := matMul_congr_left v (p + q) (p + q) one
      (matEq_blockDiagMat_blockUpperTri A B p q)
    have t2 : Γ ⊢[PRAAx] _ := matMul_blockUpperTri_vcat A (zeroMat p q) B x y p q one
    have tTop : Γ ⊢[PRAAx] _ := matEq_trans
      (matAdd_congr_matEq (matEq_refl (matMul A x p p one) p one) (matMul_zero_left p q one y))
      (matAdd_zero_right (matMul A x p p one) p one)
    exact matEq_trans t1 (matEq_trans t2 (matEq_vcatMat tTop (matEq_refl (matMul B y q q one) q one)))
  have hFull : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose v (p + q) one) (blockDiagMat A B p q) one (p + q) (p + q))
        v one (p + q) one)
      (matAdd (matMul (transpose x p one) (matMul A x p p one) one p one)
        (matMul (transpose y q one) (matMul B y q q one) one q one) one one) one one := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose v (p + q) one) (blockDiagMat A B p q) v
      one (p + q) (p + q) one
    have a2 := matMul_congr_matEq (transpose_vcatMat x y p q one) hMv
    have a3 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (transpose x p one) (transpose y q one)
      (matMul A x p p one) (matMul B y q q one) one p q one
    exact matEq_trans a1 (matEq_trans a2 a3)
  have hAdd : Γ ⊢[PRAAx] _ := rationalEq_add_congr
    (matEq_at (matEq_symm (matMul_assoc (transpose x p one) A x one p p one)) zero_lt_one zero_lt_one)
    (matEq_at (matEq_symm (matMul_assoc (transpose y q one) B y one q q one)) zero_lt_one zero_lt_one)
  exact rationalEq_trans (matEq_at hFull zero_lt_one zero_lt_one)
    (rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ one one zero zero zero_lt_one zero_lt_one)) hAdd)

theorem quadForm_vcat_zero_bot (M x p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm M (vcatMat x (zeroMat q one) p q one) (p + q))
      (quadForm (subMat M zero zero p p) x p) := by
  let z := zeroMat q one
  let v := vcatMat x z p q one
  let M₁₁ := subMat M zero zero p p; let M₁₂ := subMat M zero p p q
  let M₂₁ := subMat M p zero q p; let M₂₂ := subMat M p p q q
  have hMv : Γ ⊢[PRAAx] matEq (matMul M v (p + q) (p + q) one)
      (vcatMat (matMul M₁₁ x p p one) (matMul M₂₁ x q p one) p q one) (p + q) one := by
    have m1 : Γ ⊢[PRAAx] _ := matMul_congr_left v (p + q) (p + q) one (matEq_vcat_hcat_subMat M p q)
    have m2 : Γ ⊢[PRAAx] _ := matMul_vcat_left (hcatMat M₁₁ M₁₂ p p q) (hcatMat M₂₁ M₂₂ q p q) v p q (p + q) one
    have mT : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_vcat M₁₁ M₁₂ x z p p q one)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ p one) (matMul_zero_right p q one M₁₂))
        (matAdd_zero_right _ p one))
    have mB : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_vcat M₂₁ M₂₂ x z q p q one)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ q one) (matMul_zero_right q q one M₂₂))
        (matAdd_zero_right _ q one))
    exact matEq_trans m1 (matEq_trans m2 (matEq_vcatMat mT mB))
  have hFull : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose v (p + q) one) M one (p + q) (p + q)) v one (p + q) one)
      (matMul (transpose x p one) (matMul M₁₁ x p p one) one p one) one one := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose v (p + q) one) M v one (p + q) (p + q) one
    have a2 := matMul_congr_matEq (transpose_vcatMat x z p q one) hMv
    have a3 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (transpose x p one) (transpose z q one)
      (matMul M₁₁ x p p one) (matMul M₂₁ x q p one) one p q one
    have a4 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul M₂₁ x q p one) one q one (transpose_zeroMat q one)
    have a5 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq
      (matEq_refl (matMul (transpose x p one) (matMul M₁₁ x p p one) one p one) one one)
      (matEq_trans a4 (matMul_zero_left one q one (matMul M₂₁ x q p one))))
      (matAdd_zero_right (matMul (transpose x p one) (matMul M₁₁ x p p one) one p one) one one)
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 a5))
  exact rationalEq_trans (matEq_at hFull zero_lt_one zero_lt_one)
    (matEq_at (matEq_symm (matMul_assoc (transpose x p one) M₁₁ x one p p one)) zero_lt_one zero_lt_one)

theorem quadForm_vcat_zero_top (M y p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm M (vcatMat (zeroMat p one) y p q one) (p + q))
      (quadForm (subMat M p p q q) y q) := by
  let z := zeroMat p one
  let v := vcatMat z y p q one
  let M₁₁ := subMat M zero zero p p; let M₁₂ := subMat M zero p p q
  let M₂₁ := subMat M p zero q p; let M₂₂ := subMat M p p q q
  have hMv : Γ ⊢[PRAAx] matEq (matMul M v (p + q) (p + q) one)
      (vcatMat (matMul M₁₂ y p q one) (matMul M₂₂ y q q one) p q one) (p + q) one := by
    have m1 : Γ ⊢[PRAAx] _ := matMul_congr_left v (p + q) (p + q) one (matEq_vcat_hcat_subMat M p q)
    have m2 : Γ ⊢[PRAAx] _ := matMul_vcat_left (hcatMat M₁₁ M₁₂ p p q) (hcatMat M₂₁ M₂₂ q p q) v p q (p + q) one
    have mT : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_vcat M₁₁ M₁₂ z y p p q one)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_right p p one M₁₁) (matEq_refl _ p one))
        (matAdd_zero_left _ p one))
    have mB : Γ ⊢[PRAAx] _ := matEq_trans (matMul_hcat_vcat M₂₁ M₂₂ z y q p q one)
      (matEq_trans (matAdd_congr_matEq (matMul_zero_right q p one M₂₁) (matEq_refl _ q one))
        (matAdd_zero_left _ q one))
    exact matEq_trans m1 (matEq_trans m2 (matEq_vcatMat mT mB))
  have hFull : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose v (p + q) one) M one (p + q) (p + q)) v one (p + q) one)
      (matMul (transpose y q one) (matMul M₂₂ y q q one) one q one) one one := by
    have a1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose v (p + q) one) M v one (p + q) (p + q) one
    have a2 := matMul_congr_matEq (transpose_vcatMat z y p q one) hMv
    have a3 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (transpose z p one) (transpose y q one)
      (matMul M₁₂ y p q one) (matMul M₂₂ y q q one) one p q one
    have a4 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul M₁₂ y p q one) one p one (transpose_zeroMat p one)
    have a5 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq
      (matEq_trans a4 (matMul_zero_left one p one (matMul M₁₂ y p q one)))
      (matEq_refl (matMul (transpose y q one) (matMul M₂₂ y q q one) one q one) one one))
      (matAdd_zero_left (matMul (transpose y q one) (matMul M₂₂ y q q one) one q one) one one)
    exact matEq_trans a1 (matEq_trans a2 (matEq_trans a3 a5))
  exact rationalEq_trans (matEq_at hFull zero_lt_one zero_lt_one)
    (matEq_at (matEq_symm (matMul_assoc (transpose y q one) M₂₂ y one q q one)) zero_lt_one zero_lt_one)

/-- Schur lift vector `vcatMat (-M₁₁⁻¹ M₁₂ y) y p q one`. -/
def schurLiftVec (M p q y : PTm n) : PTm n :=
  let M₁₁ := subMat M zero zero p p
  let M₁₂ := subMat M zero p p q
  let KR := matMul (ratInv M₁₁ p) M₁₂ p p q
  vcatMat (matNeg (matMul KR y p q one) p one) y p q one

/-- Shifted top block `x + M₁₁⁻¹ M₁₂ y` appearing in completing the square. -/
def schurShiftVec (M p q x y : PTm n) : PTm n :=
  let M₁₁ := subMat M zero zero p p
  let M₁₂ := subMat M zero p p q
  let KR := matMul (ratInv M₁₁ p) M₁₂ p p q
  matAdd x (matMul KR y p q one) p one

ipra_subst schurLiftVec [subst_vcatMat, subst_matNeg, subst_matMul, subst_ratInv, subst_subMat,
  PTm.subst_zero, subst_one']
ipra_subst schurShiftVec [subst_matAdd, subst_matMul, subst_ratInv, subst_subMat,
  PTm.subst_zero, subst_one']

theorem subMat_bot_left_eq_transpose {M p q : PTm n}
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q)) :
    Γ ⊢[PRAAx] matEq (subMat M p zero q p) (transpose (subMat M zero p p q) p q) q p := by
  refine matEq_intro _ _ q p ?_
  let M₂ := Syn.shift (Syn.shift M); let p₂ := Syn.shift (Syn.shift p); let q₂ := Syn.shift (Syn.shift q)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j p₂ :: lt i q₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSym₂ : Δ ⊢[PRAAx] symmetric M₂ (p₂ + q₂) := by
    simpa only [Δ, M₂, p₂, q₂, Fm.shift, Syn.shift, List.map_map, Function.comp_apply,
      subst_symmetric, PTm.subst_add] using hSym.shift.shift.wk.wk
  have hip : Δ ⊢[PRAAx] lt (p₂ + i) (p₂ + q₂) := ipra_add_lt_add_left p₂ Prf.hyp1
  have hjp : Δ ⊢[PRAAx] lt j (p₂ + q₂) := ipra_lt_add_right q₂ Prf.hyp0
  have h1 : Δ ⊢[PRAAx] _ := subMat_at M₂ p₂ zero q₂ p₂ i j Prf.hyp1 Prf.hyp0
  have h2 : Δ ⊢[PRAAx] _ := transpose_lookup (subMat M₂ zero p₂ p₂ q₂) p₂ q₂ i j Prf.hyp1 Prf.hyp0
  have hSub : Δ ⊢[PRAAx] _ := subMat_at M₂ zero p₂ p₂ q₂ j i Prf.hyp0 Prf.hyp1
  have hLHS : Δ ⊢[PRAAx] rationalEq (cell (subMat M₂ p₂ zero q₂ p₂) i j) (cell M₂ (p₂ + i) j) :=
    rationalEq_of_eq (h1.eqTrans (cell_congr (.eqRefl M₂) (.eqRefl _) (ipra_zero_add j)))
  have hRHS : Δ ⊢[PRAAx] rationalEq (cell (transpose (subMat M₂ zero p₂ p₂ q₂) p₂ q₂) i j)
      (cell M₂ j (p₂ + i)) :=
    rationalEq_of_eq (h2.eqTrans (hSub.eqTrans (cell_congr (.eqRefl M₂) (ipra_zero_add j) (.eqRefl (p₂ + i)))))
  have eqFin := rationalEq_trans hLHS (rationalEq_trans (symmetric_at hSym₂ hip hjp) (rationalEq_symm hRHS))
  simpa only [Δ, M₂, p₂, q₂, i, j, Syn.shift, subst_subMat, subst_transpose, PTm.subst_zero] using eqFin

/-- **Schur completing-the-square identity**: for symmetric `M : (p + q) × (p + q)` with
`det M₁₁ ≠ 0`, `vᵀ M v = (x + M₁₁⁻¹ M₁₂ y)ᵀ M₁₁ (x + M₁₁⁻¹ M₁₂ y) + yᵀ (blockSchur M p q) y`. -/
theorem quadForm_schur_split (M x y p q : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (h11nz : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero p p) p)) :
    Γ ⊢[PRAAx] rationalEq (quadForm M (vcatMat x y p q one) (p + q))
      (add (quadForm (subMat M zero zero p p) (schurShiftVec M p q x y) p)
        (quadForm (blockSchur M p q) y q)) := by
  let M₁₁ := subMat M zero zero p p
  let M₁₂ := subMat M zero p p q
  let M₂₁ := subMat M p zero q p
  let KR := matMul (ratInv M₁₁ p) M₁₂ p p q
  let KL := matMul M₂₁ (ratInv M₁₁ p) q p p
  let U := blockUpperTri (identityMat p) (matNeg KR p q) (identityMat q) p q
  let L := blockLowerTri (identityMat p) (matNeg KL q p) (identityMat q) p q
  let x' := schurShiftVec M p q x y
  let u := vcatMat x' y p q one
  let v := vcatMat x y p q one
  have hpq : Γ ⊢[PRAAx] le (zero + p) (p + q) :=
    le_congr (ipra_zero_add p).eqSymm (.eqRefl (p + q)) (ipra_le_add_right p q)
  have h11sym : Γ ⊢[PRAAx] symmetric M₁₁ p :=
    symmetric_principal_subMat (r := zero) (k := p) (m := p + q) hpq hSym
  have hKR_T : Γ ⊢[PRAAx] matEq (transpose KR p q) KL q p := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_matMul (ratInv M₁₁ p) M₁₂ p p q
    have t2 := matMul_congr_matEq (matEq_symm (subMat_bot_left_eq_transpose hSym))
      (symmetric_to_matEq_transpose (ratInv_symmetric M₁₁ p h11sym h11nz))
    exact matEq_trans t1 t2
  have hUT : Γ ⊢[PRAAx] matEq (transpose U (p + q) (p + q)) L (p + q) (p + q) := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_blockUpperTri (identityMat p) (matNeg KR p q) (identityMat q) p q
    have tNeg := matEq_trans (transpose_matNeg KR p q) (matNeg_congr_matEq hKR_T)
    exact matEq_trans t1 (matEq_vcatMat
      (matEq_hcatMat (transpose_identityMat p) (matEq_refl (zeroMat p q) p q))
      (matEq_hcatMat tNeg (transpose_identityMat q)))
  have hUu : Γ ⊢[PRAAx] matEq (matMul U u (p + q) (p + q) one) v (p + q) one := by
    have m1 : Γ ⊢[PRAAx] _ := matMul_blockUpperTri_vcat (identityMat p) (matNeg KR p q)
      (identityMat q) x' y p q one
    have hNegKR : Γ ⊢[PRAAx] matEq (matMul (matNeg KR p q) y p q one)
        (matNeg (matMul KR y p q one) p one) p one :=
      matMul_neg_left KR y p q one
    have hTop : Γ ⊢[PRAAx] matEq
        (matAdd (matMul (identityMat p) x' p p one) (matMul (matNeg KR p q) y p q one) p one)
        x p one := by
      have c1 := matAdd_congr_matEq (matMul_id_left x' p one) hNegKR
      have c2 : Γ ⊢[PRAAx] matEq (matAdd x' (matNeg (matMul KR y p q one) p one) p one) x p one := by
        unfold x' schurShiftVec
        exact matEq_trans (matAdd_assoc x (matMul KR y p q one) (matNeg (matMul KR y p q one) p one) p one)
          (matEq_trans (matAdd_congr_matEq (matEq_refl x p one)
            (matAdd_neg_cancel (matMul KR y p q one) p one)) (matAdd_zero_right x p one))
      exact matEq_trans c1 c2
    exact matEq_trans m1 (matEq_vcatMat hTop (matMul_id_left y q one))
  have hCong := quadForm_congr_vec (H := M) (matEq_symm hUu)
  have hPull : Γ ⊢[PRAAx] rationalEq (quadForm M (matMul U u (p + q) (p + q) one) (p + q))
      (quadForm (matMul (matMul (transpose U (p + q) (p + q)) M (p + q) (p + q) (p + q))
        U (p + q) (p + q) (p + q)) u (p + q)) := by
    unfold quadForm bilinearForm
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul U u (p + q) (p + q) one) one (p + q) one
      (matMul_congr_left M one (p + q) (p + q) (transpose_matMul U u (p + q) (p + q) one))
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul U u (p + q) (p + q) one) one (p + q) one
      (matMul_assoc (transpose u (p + q) one) (transpose U (p + q) (p + q)) M one (p + q) (p + q) (p + q))
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose u (p + q) one)
      (matMul (transpose U (p + q) (p + q)) M (p + q) (p + q) (p + q))
      (matMul U u (p + q) (p + q) one) one (p + q) (p + q) one
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose u (p + q) one) one (p + q) one
      (matEq_symm (matMul_assoc (matMul (transpose U (p + q) (p + q)) M (p + q) (p + q) (p + q))
        U u (p + q) (p + q) (p + q) one))
    have p5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose u (p + q) one)
      (matMul (matMul (transpose U (p + q) (p + q)) M (p + q) (p + q) (p + q)) U (p + q) (p + q) (p + q))
      u one (p + q) (p + q) one)
    exact matEq_at (matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5))))
      zero_lt_one zero_lt_one
  have hLM := matMul_blockLowerTri_schur M p q h11nz
  have hUMU : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose U (p + q) (p + q)) M (p + q) (p + q) (p + q)) U (p + q) (p + q) (p + q))
      (blockDiagMat M₁₁ (blockSchur M p q) p q) (p + q) (p + q) := by
    have s1 := matMul_congr_left U (p + q) (p + q) (p + q)
      (matEq_trans (matMul_congr_left M (p + q) (p + q) (p + q) hUT) hLM)
    have s2 : Γ ⊢[PRAAx] _ := matMul_blockUpperTri M₁₁ M₁₂ (blockSchur M p q)
      (identityMat p) (matNeg KR p q) (identityMat q) p q
    have h12Cancel : Γ ⊢[PRAAx] matEq
        (matAdd (matMul M₁₁ (matNeg KR p q) p p q) (matMul M₁₂ (identityMat q) p q q) p q)
        (zeroMat p q) p q := by
      have k1 : Γ ⊢[PRAAx] matEq (matMul M₁₁ KR p p q) M₁₂ p q :=
        matEq_trans (matEq_symm (matMul_assoc M₁₁ (ratInv M₁₁ p) M₁₂ p p p q))
          (matEq_trans (matMul_congr_left M₁₂ p p q (ratInv_mul_right M₁₁ p h11nz))
            (matMul_id_left M₁₂ p q))
      have c1 := matAdd_congr_matEq (matEq_trans (matMul_neg_right M₁₁ KR p p q) (matNeg_congr_matEq k1))
        (matMul_id_right M₁₂ p q)
      exact matEq_trans c1 (matEq_trans (matAdd_comm (matNeg M₁₂ p q) M₁₂ p q) (matAdd_neg_cancel M₁₂ p q))
    have s3 := matEq_vcatMat
      (matEq_hcatMat (matMul_id_right M₁₁ p p) h12Cancel)
      (matEq_hcatMat (matEq_refl (zeroMat q p) q p) (matMul_id_right (blockSchur M p q) q q))
    have s4 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_blockDiagMat_blockUpperTri M₁₁ (blockSchur M p q) p q)
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))
  exact rationalEq_trans hCong
    (rationalEq_trans hPull (rationalEq_trans (quadForm_congr_matEq hUMU)
      (quadForm_blockDiagMat M₁₁ (blockSchur M p q) x' y p q)))

theorem quadForm_schurLift (M p q y : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric M (p + q))
    (h11nz : Γ ⊢[PRAAx] nonzero (determinant (subMat M zero zero p p) p)) :
    Γ ⊢[PRAAx] rationalEq (quadForm M (schurLiftVec M p q y) (p + q))
      (quadForm (blockSchur M p q) y q) := by
  let M₁₁ := subMat M zero zero p p
  let M₁₂ := subMat M zero p p q
  let KR := matMul (ratInv M₁₁ p) M₁₂ p p q
  let x := matNeg (matMul KR y p q one) p one
  have hSplit := quadForm_schur_split M x y p q hSym h11nz
  have hZero : Γ ⊢[PRAAx] matEq (schurShiftVec M p q x y) (zeroMat p one) p one := by
    unfold schurShiftVec x
    exact matEq_trans (matAdd_comm (matNeg (matMul KR y p q one) p one) (matMul KR y p q one) p one)
      (matAdd_neg_cancel (matMul KR y p q one) p one)
  have hQ0 := rationalEq_trans (quadForm_congr_vec (H := M₁₁) hZero) (quadForm_zero_vec M₁₁ p)
  exact rationalEq_trans hSplit
    (rationalEq_trans (rationalEq_add_congr hQ0 (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (add_zero_left _)) (rationalEq_recode _)))

/-! ## Section 3: Equivalence `posDef H m ↔ positivePivots H m` -/

/-- **Positive-definite equivalence (forward direction)**:
every symmetric matrix with strictly positive quadratic form on all nonzero vectors has all
Schur-complement pivots strictly positive. -/
theorem positivePivots_of_posDef (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPD : Γ ⊢[PRAAx] posDef H m) :
    Γ ⊢[PRAAx] positivePivots H m := by
  let H₁ := Syn.shift H
  let m₁ := Syn.shift m
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) m₁) (positivePivotsB (subMat H₁ zero zero (var 0) (var 0)) (var 0))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ positivePivots (subMat H₁ zero zero (var 0) (var 0)) (var 0)
  have hform : formula invB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hform ?_ ?_
    · dsimp only [invFm, H₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact .impI (positivePivots_zero _)
    · dsimp only [invFm, H₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat, PTm.subst_zero,
        subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t m₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] positivePivots (subMat H₁ zero zero t t) t :=
        Prf.hyp1.impE (le_of_lt ht)
      have hSym₁ : Δ ⊢[PRAAx] symmetric H₁ m₁ := by
        simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift.wk.wk
      have hPD₁ : Δ ⊢[PRAAx] posDef H₁ m₁ := by
        simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_posDef] using hPD.shift.wk.wk
      have ht1_le : Δ ⊢[PRAAx] le (t + one) m₁ :=
        le_congr (ipra_add_one_eq_succ t).eqSymm (.eqRefl m₁) ht
      have ht1_eq : Δ ⊢[PRAAx] t + one ≐ succ t := ipra_add_one_eq_succ t
      let M := subMat H₁ zero zero (t + one) (t + one)
      have hMsym : Δ ⊢[PRAAx] symmetric M (t + one) :=
        symmetric_principal_subMat (r := zero) (k := t + one) (m := m₁)
          (le_congr (ipra_zero_add (t + one)).eqSymm (.eqRefl m₁) ht1_le) hSym₁
      have hM11_eq : Δ ⊢[PRAAx] matEq (subMat M zero zero t t) (subMat H₁ zero zero t t) t t := by
        refine matEq_intro _ _ t t ?_
        let M₂ := Syn.shift (Syn.shift M); let H₃ := Syn.shift (Syn.shift H₁)
        let t₃ := Syn.shift (Syn.shift t); let m₃ := Syn.shift (Syn.shift m₁)
        let i : PTm (n + 3) := var 1; let j : PTm (n + 3) := var 0
        let Δ₂ := lt j t₃ :: lt i t₃ :: Δ.map (Fm.shift ∘ Fm.shift)
        have hlt1₀ : (Δ.map Fm.shift) ⊢[PRAAx] le (Syn.shift t + one) (Syn.shift m₁) := by
          simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_add, subst_one'] using ht1_le.shift
        have hlt1₁ : (Δ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] le (t₃ + one) m₃ := by
          simpa only [t₃, m₃, List.map_map, Function.comp_apply, Fm.shift, Syn.shift,
            subst_le, PTm.subst_add, subst_one'] using hlt1₀.shift
        have hlt1 : Δ₂ ⊢[PRAAx] le (t₃ + one) m₃ := hlt1₁.wk.wk
        have hi1 : Δ₂ ⊢[PRAAx] lt i (t₃ + one) := ipra_lt_add_right one Prf.hyp1
        have hj1 : Δ₂ ⊢[PRAAx] lt j (t₃ + one) := ipra_lt_add_right one Prf.hyp0
        have e1 : Δ₂ ⊢[PRAAx] _ := subMat_zero_at M₂ t₃ t₃ i j Prf.hyp1 Prf.hyp0
        have e1' : Δ₂ ⊢[PRAAx] cell M₂ i j ≐ cell (subMat H₃ zero zero (t₃ + one) (t₃ + one)) i j := by
          simp only [M₂, H₃, t₃, M, Syn.shift, subst_subMat, PTm.subst_zero, PTm.subst_add, subst_one']
          exact .eqRefl _
        have e2 := subMat_zero_at H₃ (t₃ + one) (t₃ + one) i j hi1 hj1
        have e3 : Δ₂ ⊢[PRAAx] _ := subMat_zero_at H₃ t₃ t₃ i j Prf.hyp1 Prf.hyp0
        simpa only [Δ₂, M₂, H₃, t₃, m₃, M, i, j, Syn.shift, subst_subMat, PTm.subst_zero,
          PTm.subst_add, subst_one'] using
          rationalEq_of_eq (e1.eqTrans (e1'.eqTrans (e2.eqTrans e3.eqSymm)))
      have hM11_pos : Δ ⊢[PRAAx] positivePivots (subMat M zero zero t t) t :=
        positivePivots_congr_matEq (matEq_symm hM11_eq) ih
      have hM11_sym : Δ ⊢[PRAAx] symmetric (subMat M zero zero t t) t :=
        symmetric_principal_subMat (r := zero) (k := t) (m := t + one)
          (le_congr (ipra_zero_add t).eqSymm (.eqRefl (t + one)) (ipra_le_add_right t one)) hMsym
      have hM11_nz : Δ ⊢[PRAAx] nonzero (determinant (subMat M zero zero t t) t) :=
        symmetric_positive_nonzero (subMat M zero zero t t) t hM11_sym hM11_pos
      let e₀ : PTm (n + 1) := stdBasisVec one zero
      let z := schurLiftVec M t one e₀
      let tail := PTm.monus m₁ (t + one)
      let v := vcatMat z (zeroMat tail one) (t + one) tail one
      have hCellV : Δ ⊢[PRAAx] cell v t zero ≐ scalarOne := by
        have ht_lt : Δ ⊢[PRAAx] lt t (t + one) :=
          le_congr (ipra_add_one_eq_succ t) (.eqRefl (t + one)) (le_refl (t + one))
        have eV : Δ ⊢[PRAAx] _ := vcatMat_top z (zeroMat tail one) (t + one) tail one t zero ht_lt zero_lt_one
        have eZ : Δ ⊢[PRAAx] cell z t zero ≐ cell e₀ (PTm.monus t t) zero := by
          unfold z schurLiftVec
          exact vcatMat_bot _ e₀ t one one t zero (le_refl t) ht_lt zero_lt_one
        have eM : Δ ⊢[PRAAx] PTm.monus t t ≐ zero := monus_self t
        have eS := (cell_congr (.eqRefl e₀) eM (.eqRefl zero)).eqTrans
          ((stdBasisVec_at one zero zero zero_lt_one).eqTrans
            (condVal_one (RationalMatrixAlgebra.isEq_self (zero : PTm (n + 1)))))
        exact eV.eqTrans (eZ.eqTrans eS)
      have hVnz : Δ ⊢[PRAAx] nonzero (cell v t zero) :=
        nonzero_of_rationalEq (scalar_one_nonzero (Γ := Δ)) (rationalEq_of_eq hCellV)
      have hQpos : Δ ⊢[PRAAx] positive (quadForm H₁ v m₁) :=
        posDef_of_nonzero_entry hPD₁ ht hVnz
      have hm_eq : Δ ⊢[PRAAx] (t + one) + tail ≐ m₁ := (eq_add_of_le ht1_le).eqSymm
      have hQeq : Δ ⊢[PRAAx] rationalEq (quadForm H₁ v m₁) (cell (blockSchur M t one) zero zero) := by
        have q1 := rationalEq_of_eq (quadForm_congr_dim (H := H₁) (u := v) hm_eq.eqSymm)
        have q2 : Δ ⊢[PRAAx] _ := quadForm_vcat_zero_bot H₁ z (t + one) tail
        have q3 := quadForm_schurLift M t one e₀ hMsym hM11_nz
        have q4 : Δ ⊢[PRAAx] _ := quadForm_stdBasisVec (blockSchur M t one) one zero zero_lt_one
        exact rationalEq_trans q1 (rationalEq_trans q2 (rationalEq_trans q3 q4))
      have hSchurPos : Δ ⊢[PRAAx] positivePivots (blockSchur M t one) one :=
        (positivePivots_one_iff (blockSchur M t one)).iffMpr (positive_of_rationalEq hQpos hQeq)
      have hMpos := positivePivots_bordered_mp M t one hMsym hM11_pos hSchurPos
      have hMeq : Δ ⊢[PRAAx] M ≐ subMat H₁ zero zero (succ t) (succ t) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl H₁, ht1_eq]
          using [subst_subMat, PTm.subst_zero]
      exact positivePivots_congr hMeq ht1_eq hMpos
  have hm := hall.allE m
  simp only [invFm, H₁, m₁, Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat,
    PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hm
  exact positivePivots_congr_matEq (subMat_full H m m) (hm.impE (le_refl m))

/-- **Positive-definite equivalence (reverse direction)**:
every symmetric matrix with positive Schur pivots has strictly positive quadratic form on all
nonzero vectors. -/
theorem posDef_of_positivePivots (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] posDef H m := by
  unfold posDef
  refine .allI ?_
  have hSym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric (Syn.shift H) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots (Syn.shift H) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  exact quadForm_pos_or_vecZero (Syn.shift H) (var 0) (Syn.shift m) hSym₁ hPos₁

/-- Full characterization of positive definiteness via Schur pivots for symmetric matrices. -/
theorem posDef_iff_positivePivots (H m : PTm n) (hSym : Γ ⊢[PRAAx] symmetric H m) :
    Γ ⊢[PRAAx] Fm.iff (posDef H m) (positivePivots H m) :=
  .andI
    (.impI (positivePivots_of_posDef H m hSym.wk Prf.hyp0))
    (.impI (posDef_of_positivePivots H m hSym.wk Prf.hyp0))

theorem posSemiDef_of_positivePivots (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m) (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] posSemiDef H m := by
  unfold posSemiDef
  refine .allI ?_
  have hSym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric (Syn.shift H) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots (Syn.shift H) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  exact quadForm_nonneg (Syn.shift H) (var 0) (Syn.shift m) hSym₁ hPos₁

theorem posSemiDef_of_posDef (H m : PTm n) (hPD : Γ ⊢[PRAAx] posDef H m) :
    Γ ⊢[PRAAx] posSemiDef H m := by
  unfold posSemiDef
  refine .allI ?_
  have hPD₁ : (Γ.map Fm.shift) ⊢[PRAAx] posDef (Syn.shift H) (Syn.shift m) := by
    simpa only [Fm.shift, Syn.shift, subst_posDef] using hPD.shift
  refine .orE (posDef_at hPD₁ (v := var 0)) ?_ ?_
  · have hv := matEq_zeroMat_of_vecZero (Γ := vecZero (var 0) (Syn.shift m) :: Γ.map Fm.shift) Prf.hyp0
    have hq := rationalEq_trans (quadForm_congr_vec (H := Syn.shift H) hv)
      (quadForm_zero_vec (Syn.shift H) (Syn.shift m))
    exact rationalLE_of_rationalEq (rationalEq_refl _) (rationalEq_symm hq) (reflexive scalarZero)
  · exact positive_nonneg Prf.hyp0

/-! ## Section 4: Automatic `positivePivots` Closure Theorems -/

theorem positivePivots_scaleMat (c H m : PTm n)
    (hc : Γ ⊢[PRAAx] positive c)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] positivePivots (scaleMat c H m m) m := by
  have hSym' := symmetric_scaleMat c H m hSym
  refine positivePivots_of_posDef (scaleMat c H m m) m hSym' (.allI ?_)
  let v : PTm (n + 1) := var 0
  let c₁ := Syn.shift c; let H₁ := Syn.shift H; let m₁ := Syn.shift m
  have hc₁ : (Γ.map Fm.shift) ⊢[PRAAx] positive c₁ := by
    simpa only [c₁, Fm.shift, Syn.shift, subst_positive] using hc.shift
  have hSym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric H₁ m₁ := by
    simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [H₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  have hQ : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq (quadForm (Syn.shift (scaleMat c H m m)) v m₁)
      (multiply c₁ (quadForm H₁ v m₁)) := by
    simpa only [c₁, H₁, m₁, Syn.shift, subst_scaleMat] using quadForm_scaleMat c₁ H₁ v m₁
  refine .orE (posDef_at (posDef_of_positivePivots H₁ m₁ hSym₁ hPos₁ (Γ := Γ.map Fm.shift)) (v := v))
    (.orI₁ Prf.hyp0) ?_
  exact .orI₂ (positive_of_rationalEq (positive_mul hc₁.wk Prf.hyp0) (rationalEq_symm hQ.wk))

theorem positivePivots_matAdd_psd (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hApos : Γ ⊢[PRAAx] positivePivots A m)
    (hBsym : Γ ⊢[PRAAx] symmetric B m) (hBpsd : Γ ⊢[PRAAx] posSemiDef B m) :
    Γ ⊢[PRAAx] positivePivots (matAdd A B m m) m := by
  have hSym' := symmetric_matAdd A B m hAsym hBsym
  refine positivePivots_of_posDef (matAdd A B m m) m hSym' (.allI ?_)
  let v : PTm (n + 1) := var 0
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let m₁ := Syn.shift m
  have hAsym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric A₁ m₁ := by
    simpa only [A₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hAsym.shift
  have hApos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots A₁ m₁ := by
    simpa only [A₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hApos.shift
  have hBpsd₁ : (Γ.map Fm.shift) ⊢[PRAAx] posSemiDef B₁ m₁ := by
    simpa only [B₁, m₁, Fm.shift, Syn.shift, subst_posSemiDef] using hBpsd.shift
  have hQ : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq (quadForm (Syn.shift (matAdd A B m m)) v m₁)
      (add (quadForm A₁ v m₁) (quadForm B₁ v m₁)) := by
    simpa only [A₁, B₁, m₁, Syn.shift, subst_matAdd] using quadForm_matAdd_metric A₁ B₁ v m₁
  refine .orE (posDef_at (posDef_of_positivePivots A₁ m₁ hAsym₁ hApos₁) (v := v))
    (.orI₁ Prf.hyp0) ?_
  have hnn := posSemiDef_at hBpsd₁ (v := v)
  exact .orI₂ (positive_of_rationalEq (positive_add_nonneg Prf.hyp0 hnn.wk) (rationalEq_symm hQ.wk))

theorem positivePivots_matAdd (A B m : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m) (hApos : Γ ⊢[PRAAx] positivePivots A m)
    (hBsym : Γ ⊢[PRAAx] symmetric B m) (hBpos : Γ ⊢[PRAAx] positivePivots B m) :
    Γ ⊢[PRAAx] positivePivots (matAdd A B m m) m :=
  positivePivots_matAdd_psd A B m hAsym hApos hBsym (posSemiDef_of_positivePivots B m hBsym hBpos)

theorem positivePivots_add_metricGram (D G C b m : PTm n)
    (hDsym : Γ ⊢[PRAAx] symmetric D m) (hDpos : Γ ⊢[PRAAx] positivePivots D m)
    (hGsym : Γ ⊢[PRAAx] symmetric G b) (hGpos : Γ ⊢[PRAAx] positivePivots G b) :
    Γ ⊢[PRAAx] positivePivots (matAdd D (metricGram G C b m) m m) m := by
  have hMGsym : Γ ⊢[PRAAx] symmetric (metricGram G C b m) m := metricGram_symmetric G C b m hGsym
  have hMGpsd : Γ ⊢[PRAAx] posSemiDef (metricGram G C b m) m := by
    unfold posSemiDef
    refine .allI ?_
    let v : PTm (n + 1) := var 0
    let G₁ := Syn.shift G; let C₁ := Syn.shift C; let b₁ := Syn.shift b; let m₁ := Syn.shift m
    have hGsym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric G₁ b₁ := by
      simpa only [G₁, b₁, Fm.shift, Syn.shift, subst_symmetric] using hGsym.shift
    have hGpos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots G₁ b₁ := by
      simpa only [G₁, b₁, Fm.shift, Syn.shift, subst_positivePivots] using hGpos.shift
    have hQ : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq
        (quadForm (metricGram G₁ C₁ b₁ m₁) v m₁) (quadForm G₁ (matMul C₁ v b₁ m₁ one) b₁) :=
      quadForm_metricGram G₁ C₁ v b₁ m₁
    have hRes := rationalLE_of_rationalEq_right (rationalEq_symm hQ)
      (quadForm_nonneg G₁ (matMul C₁ v b₁ m₁ one) b₁ hGsym₁ hGpos₁)
    simpa only [G₁, C₁, b₁, m₁, v, Syn.shift, subst_metricGram] using hRes
  exact positivePivots_matAdd_psd D (metricGram G C b m) m hDsym hDpos hMGsym hMGpsd

theorem positivePivots_blockDiagMat (A B p q : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A p) (hApos : Γ ⊢[PRAAx] positivePivots A p)
    (hBsym : Γ ⊢[PRAAx] symmetric B q) (hBpos : Γ ⊢[PRAAx] positivePivots B q) :
    Γ ⊢[PRAAx] positivePivots (blockDiagMat A B p q) (p + q) := by
  have hSym' := symmetric_blockDiagMat A B p q hAsym hBsym
  refine positivePivots_of_posDef (blockDiagMat A B p q) (p + q) hSym' (.allI ?_)
  let w : PTm (n + 1) := var 0
  let A₁ := Syn.shift A; let B₁ := Syn.shift B; let p₁ := Syn.shift p; let q₁ := Syn.shift q
  let x := subMat w zero zero p₁ one
  let y := subMat w p₁ zero q₁ one
  have hAsym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric A₁ p₁ := by
    simpa only [A₁, p₁, Fm.shift, Syn.shift, subst_symmetric] using hAsym.shift
  have hApos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots A₁ p₁ := by
    simpa only [A₁, p₁, Fm.shift, Syn.shift, subst_positivePivots] using hApos.shift
  have hBsym₁ : (Γ.map Fm.shift) ⊢[PRAAx] symmetric B₁ q₁ := by
    simpa only [B₁, q₁, Fm.shift, Syn.shift, subst_symmetric] using hBsym.shift
  have hBpos₁ : (Γ.map Fm.shift) ⊢[PRAAx] positivePivots B₁ q₁ := by
    simpa only [B₁, q₁, Fm.shift, Syn.shift, subst_positivePivots] using hBpos.shift
  have hwVcat : (Γ.map Fm.shift) ⊢[PRAAx] matEq w (vcatMat x y p₁ q₁ one) (p₁ + q₁) one :=
    matEq_vcat_subMat w p₁ q₁ one
  have hQeq : (Γ.map Fm.shift) ⊢[PRAAx] rationalEq
      (quadForm (Syn.shift (blockDiagMat A B p q)) w (Syn.shift (p + q)))
      (add (quadForm A₁ x p₁) (quadForm B₁ y q₁)) := by
    simpa only [A₁, B₁, p₁, q₁, Syn.shift, subst_blockDiagMat, PTm.subst_add] using
      rationalEq_trans (quadForm_congr_vec (H := blockDiagMat A₁ B₁ p₁ q₁) hwVcat)
        (quadForm_blockDiagMat A₁ B₁ x y p₁ q₁)
  have hAnn : (Γ.map Fm.shift) ⊢[PRAAx] rationalLE scalarZero (quadForm A₁ x p₁) :=
    quadForm_nonneg A₁ x p₁ hAsym₁ hApos₁
  have hBnn : (Γ.map Fm.shift) ⊢[PRAAx] rationalLE scalarZero (quadForm B₁ y q₁) :=
    quadForm_nonneg B₁ y q₁ hBsym₁ hBpos₁
  refine .orE (posDef_at (posDef_of_positivePivots A₁ p₁ hAsym₁ hApos₁) (v := x)) ?_ ?_
  · refine .orE (posDef_at (posDef_of_positivePivots B₁ q₁ hBsym₁.wk hBpos₁.wk) (v := y)) ?_ ?_
    · refine .orI₁ ?_
      have hx0 := matEq_zeroMat_of_vecZero (Γ := vecZero y q₁ :: vecZero x p₁ :: Γ.map Fm.shift)
        Prf.hyp1
      have hy0 := matEq_zeroMat_of_vecZero (Γ := vecZero y q₁ :: vecZero x p₁ :: Γ.map Fm.shift)
        Prf.hyp0
      have hv0 : (vecZero y q₁ :: vecZero x p₁ :: Γ.map Fm.shift) ⊢[PRAAx]
          matEq (vcatMat x y p₁ q₁ one) (zeroMat (p₁ + q₁) one) (p₁ + q₁) one := by
        have h1 := matEq_vcatMat hx0 hy0
        have h2 : (vecZero y q₁ :: vecZero x p₁ :: Γ.map Fm.shift) ⊢[PRAAx]
            matEq (vcatMat (zeroMat p₁ one) (zeroMat q₁ one) p₁ q₁ one) (zeroMat (p₁ + q₁) one)
              (p₁ + q₁) one := by
          refine matEq_intro _ _ (p₁ + q₁) one ?_
          let p₃ := Syn.shift (Syn.shift p₁); let q₃ := Syn.shift (Syn.shift q₁)
          let o₃ := Syn.shift (Syn.shift (one : PTm (n + 1)))
          let i : PTm (n + 3) := var 1; let j : PTm (n + 3) := var 0
          let Δ₂ := lt j o₃ :: lt i (p₃ + q₃) ::
            (vecZero y q₁ :: vecZero x p₁ :: Γ.map Fm.shift).map (Fm.shift ∘ Fm.shift)
          have hzr : Δ₂ ⊢[PRAAx] _ := zeroMat_at (p₃ + q₃) o₃ i j Prf.hyp1 Prf.hyp0
          have hzl : Δ₂ ⊢[PRAAx] cell (vcatMat (zeroMat p₃ o₃) (zeroMat q₃ o₃) p₃ q₃ o₃) i j ≐ scalarZero := by
            refine .orE (lt_or_le i p₃) ?_ ?_
            · exact (vcatMat_top (zeroMat p₃ o₃) (zeroMat q₃ o₃) p₃ q₃ o₃ i j
                  Prf.hyp0 Prf.hyp0.wk).eqTrans
                (zeroMat_at p₃ o₃ i j Prf.hyp0 Prf.hyp0.wk)
            · exact (vcatMat_bot (zeroMat p₃ o₃) (zeroMat q₃ o₃) p₃ q₃ o₃ i j
                  Prf.hyp0 Prf.hyp1.wk Prf.hyp0.wk).eqTrans
                (zeroMat_at q₃ o₃ (PTm.monus i p₃) j (ipra_add_monus_lt Prf.hyp0 Prf.hyp1.wk)
                  Prf.hyp0.wk)
          simpa only [Δ₂, p₃, q₃, o₃, i, j, Syn.shift, subst_vcatMat, subst_zeroMat,
            PTm.subst_add] using rationalEq_of_eq (hzl.eqTrans hzr.eqSymm)
        exact matEq_trans h1 h2
      have hvz := vecZero_congr_matEq (matEq_symm (matEq_trans hwVcat.wk.wk hv0)) (vecZero_zeroMat _)
      simpa only [p₁, q₁, Syn.shift, PTm.subst_add] using hvz
    · refine .orI₂ ?_
      exact positive_of_rationalEq (positive_add_nonneg_left hAnn.wk.wk Prf.hyp0)
        (rationalEq_symm hQeq.wk.wk)
  · refine .orI₂ ?_
    exact positive_of_rationalEq (positive_add_nonneg Prf.hyp0 hBnn.wk)
      (rationalEq_symm hQeq.wk)

theorem symmetric_of_isDiagMat (D m : PTm n) (hDiag : Γ ⊢[PRAAx] isDiagMat D m) :
    Γ ⊢[PRAAx] symmetric D m := by
  refine symmetric_of_matEq_transpose (matEq_intro _ _ m m ?_)
  let D₂ := Syn.shift (Syn.shift D); let m₂ := Syn.shift (Syn.shift m)
  let i : PTm (n + 2) := var 1; let j : PTm (n + 2) := var 0
  let Δ := lt j m₂ :: lt i m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hDiag₀ : (Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] isDiagMat D₂ m₂ := by
    simpa only [D₂, m₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift,
      RationalLocalSmith.subst_isDiagMat] using hDiag.shift.shift
  have hDiag₂ : Δ ⊢[PRAAx] isDiagMat D₂ m₂ := hDiag₀.wk.wk
  have ht : Δ ⊢[PRAAx] cell (transpose D₂ m₂ m₂) i j ≐ cell D₂ j i :=
    transpose_lookup D₂ m₂ m₂ i j Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx] rationalEq (cell D₂ j i) (cell D₂ i j) := by
    refine .orE (eq_or_ne i j) ?_ ?_
    · exact rationalEq_of_eq (cell_congr (.eqRefl D₂) Prf.hyp0.eqSymm Prf.hyp0)
    · have hne2 : (neg (i ≐ j) :: Δ) ⊢[PRAAx] neg (j ≐ i) :=
        .impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm)
      have z1 := isDiagMat_at hDiag₂.wk Prf.hyp0.wk Prf.hyp1.wk hne2
      have z2 := isDiagMat_at hDiag₂.wk Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact rationalEq_trans z1 (rationalEq_symm z2)
  simpa only [Δ, D₂, m₂, i, j, Syn.shift, subst_transpose] using rationalEq_trans (rationalEq_of_eq ht) eq

theorem positivePivots_of_isDiagMat (D m : PTm n)
    (hDiag : Γ ⊢[PRAAx] isDiagMat D m)
    (hPosDiag : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (cell (Syn.shift D) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] positivePivots D m := by
  let D₁ := Syn.shift D; let m₁ := Syn.shift m
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) m₁) (positivePivotsB (subMat D₁ zero zero (var 0) (var 0)) (var 0))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ positivePivots (subMat D₁ zero zero (var 0) (var 0)) (var 0)
  have hform : formula invB = invFm := rfl
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB hform ?_ ?_
    · dsimp only [invFm, D₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, subst_inst_shift]
      exact .impI (positivePivots_zero _)
    · dsimp only [invFm, D₁, m₁]
      simp only [Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat, PTm.subst_zero,
        subst_repl_shift, PTm.subst_succ, Syn.subst_var]
      refine .impI ?_
      let t : PTm (n + 1) := var 0
      let Δ := lt t m₁ :: invFm :: Γ.map Fm.shift
      have ht : Δ ⊢[PRAAx] lt t m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] positivePivots (subMat D₁ zero zero t t) t :=
        Prf.hyp1.impE (le_of_lt ht)
      have hDiag₀ : (Γ.map Fm.shift) ⊢[PRAAx] isDiagMat D₁ m₁ := by
        simpa only [D₁, m₁, Fm.shift, Syn.shift, RationalLocalSmith.subst_isDiagMat] using hDiag.shift
      have hDiag₁ : Δ ⊢[PRAAx] isDiagMat D₁ m₁ := hDiag₀.wk.wk
      have hSym₁ : Δ ⊢[PRAAx] symmetric D₁ m₁ := symmetric_of_isDiagMat D₁ m₁ hDiag₁
      have hPosD₀ : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
          positive (cell (Syn.shift D₁) (var 0) (var 0))) := by
        simpa only [D₁, m₁, Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
          subst_positive, subst_cell, Syn.subst_var, up_var_zero, subst_up_shift_var,
          Syn.subst_shift, Syn.shift_subst] using hPosDiag.shift
      have hPosD₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
          positive (cell (Syn.shift D₁) (var 0) (var 0))) := hPosD₀.wk.wk
      have hDtPos : Δ ⊢[PRAAx] positive (cell D₁ t t) := by
        have he := hPosD₁.allE t
        simp only [Fm.subst_imp, subst_lt, subst_positive, subst_cell, Syn.subst_var,
          Syn.inst_zero, subst_inst_shift] at he
        exact he.impE ht
      have ht1_le : Δ ⊢[PRAAx] le (t + one) m₁ :=
        le_congr (ipra_add_one_eq_succ t).eqSymm (.eqRefl m₁) ht
      have ht1_eq : Δ ⊢[PRAAx] t + one ≐ succ t := ipra_add_one_eq_succ t
      let A := subMat D₁ zero zero t t
      let B := subMat D₁ t t one one
      have hAsym : Δ ⊢[PRAAx] symmetric A t :=
        symmetric_principal_subMat (r := zero) (k := t) (m := m₁)
          (le_congr (ipra_zero_add t).eqSymm (.eqRefl m₁) (le_of_lt ht)) hSym₁
      have hBsym : Δ ⊢[PRAAx] symmetric B one :=
        symmetric_principal_subMat (r := t) (k := one) (m := m₁) ht1_le hSym₁
      have hB00 : Δ ⊢[PRAAx] cell B zero zero ≐ cell D₁ t t :=
        (subMat_at D₁ t t one one zero zero zero_lt_one zero_lt_one).eqTrans
          (cell_congr (.eqRefl D₁) (add_zero t) (add_zero t))
      have hBpos : Δ ⊢[PRAAx] positivePivots B one :=
        (positivePivots_one_iff B).iffMpr (positive_congr hB00.eqSymm hDtPos)
      have hBlockPos : Δ ⊢[PRAAx] positivePivots (blockDiagMat A B t one) (t + one) :=
        positivePivots_blockDiagMat A B t one hAsym ih hBsym hBpos
      have hSplitEq : Δ ⊢[PRAAx] matEq (blockDiagMat A B t one)
          (subMat D₁ zero zero (t + one) (t + one)) (t + one) (t + one) := by
        refine matEq_intro _ _ (t + one) (t + one) ?_
        let D₃ := Syn.shift (Syn.shift D₁); let m₃ := Syn.shift (Syn.shift m₁)
        let t₃ := Syn.shift (Syn.shift t); let o₃ := Syn.shift (Syn.shift (one : PTm (n + 1)))
        let A₂ := subMat D₃ zero zero t₃ t₃; let B₂ := subMat D₃ t₃ t₃ o₃ o₃
        let i : PTm (n + 3) := var 1; let j : PTm (n + 3) := var 0
        let Δ₂ := lt j (t₃ + o₃) :: lt i (t₃ + o₃) :: Δ.map (Fm.shift ∘ Fm.shift)
        have hDiag₃ : Δ₂ ⊢[PRAAx] isDiagMat D₃ m₃ := by
          have h0 : (Δ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] isDiagMat D₃ m₃ := by
            simpa only [D₃, m₃, List.map_map, Function.comp_apply, Fm.shift, Syn.shift,
              RationalLocalSmith.subst_isDiagMat] using hDiag₁.shift.shift
          exact h0.wk.wk
        have ht₃ : Δ₂ ⊢[PRAAx] le (t₃ + o₃) m₃ := by
          have h0 : (Δ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] le (t₃ + o₃) m₃ := by
            simpa only [t₃, o₃, m₃, List.map_map, Function.comp_apply, Fm.shift, Syn.shift,
              subst_le, PTm.subst_add] using ht1_le.shift.shift
          exact h0.wk.wk
        have hiM : Δ₂ ⊢[PRAAx] lt i m₃ := le_trans Prf.hyp1 ht₃
        have hjM : Δ₂ ⊢[PRAAx] lt j m₃ := le_trans Prf.hyp0 ht₃
        have eq : Δ₂ ⊢[PRAAx]
            rationalEq (cell (blockDiagMat A₂ B₂ t₃ o₃) i j)
              (cell (subMat D₃ zero zero (t₃ + o₃) (t₃ + o₃)) i j) := by
          have hSubR : Δ₂ ⊢[PRAAx] _ := subMat_zero_at D₃ (t₃ + o₃) (t₃ + o₃) i j Prf.hyp1 Prf.hyp0
          refine .orE (lt_or_le i t₃) ?_ ?_
          · refine .orE (lt_or_le j t₃) ?_ ?_
            · have e1 : (lt j t₃ :: lt i t₃ :: Δ₂) ⊢[PRAAx] _ :=
                blockDiagMat_tl A₂ B₂ t₃ o₃ i j Prf.hyp0.wk Prf.hyp0
              have e2 : (lt j t₃ :: lt i t₃ :: Δ₂) ⊢[PRAAx] _ :=
                subMat_zero_at D₃ t₃ t₃ i j Prf.hyp0.wk Prf.hyp0
              exact rationalEq_of_eq ((e1.eqTrans e2).eqTrans hSubR.wk.wk.eqSymm)
            · have hne : (le t₃ j :: lt i t₃ :: Δ₂) ⊢[PRAAx] neg (i ≐ j) := by
                refine .impI ?_
                have hlt : ((i ≐ j) :: le t₃ j :: lt i t₃ :: Δ₂) ⊢[PRAAx] lt j j :=
                  le_trans (lt_congr Prf.hyp0 (.eqRefl t₃) Prf.hyp0.wk.wk) Prf.hyp0.wk
                exact lt_irrefl j _ hlt
              have hz := isDiagMat_at hDiag₃.wk.wk hiM.wk.wk hjM.wk.wk hne
              exact rationalEq_trans
                (rationalEq_of_eq (blockDiagMat_tr A₂ B₂ t₃ o₃ i j Prf.hyp0.wk Prf.hyp0
                  Prf.hyp0.wk.wk))
                (rationalEq_trans (rationalEq_symm hz) (rationalEq_of_eq hSubR.wk.wk.eqSymm))
          · refine .orE (lt_or_le j t₃) ?_ ?_
            · have hne : (lt j t₃ :: le t₃ i :: Δ₂) ⊢[PRAAx] neg (i ≐ j) := by
                refine .impI ?_
                have hlt : ((i ≐ j) :: lt j t₃ :: le t₃ i :: Δ₂) ⊢[PRAAx] lt i i :=
                  le_trans (lt_congr Prf.hyp0.eqSymm (.eqRefl t₃) Prf.hyp0.wk) Prf.hyp0.wk.wk
                exact lt_irrefl i _ hlt
              have hz := isDiagMat_at hDiag₃.wk.wk hiM.wk.wk hjM.wk.wk hne
              exact rationalEq_trans
                (rationalEq_of_eq (blockDiagMat_bl A₂ B₂ t₃ o₃ i j Prf.hyp0.wk
                  Prf.hyp1.wk.wk Prf.hyp0))
                (rationalEq_trans (rationalEq_symm hz) (rationalEq_of_eq hSubR.wk.wk.eqSymm))
            · have hi1 : (le t₃ j :: le t₃ i :: Δ₂) ⊢[PRAAx] lt (PTm.monus i t₃) o₃ :=
                ipra_add_monus_lt Prf.hyp0.wk Prf.hyp1.wk.wk
              have hj1 : (le t₃ j :: le t₃ i :: Δ₂) ⊢[PRAAx] lt (PTm.monus j t₃) o₃ :=
                ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
              have e1 : (le t₃ j :: le t₃ i :: Δ₂) ⊢[PRAAx] _ :=
                blockDiagMat_br A₂ B₂ t₃ o₃ i j Prf.hyp0.wk Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
              have e2 := subMat_at D₃ t₃ t₃ o₃ o₃ (PTm.monus i t₃) (PTm.monus j t₃) hi1 hj1
              have e3 := cell_congr (.eqRefl D₃)
                (eq_add_of_le (Γ := le t₃ j :: le t₃ i :: Δ₂) Prf.hyp0.wk).eqSymm
                (eq_add_of_le (Γ := le t₃ j :: le t₃ i :: Δ₂) Prf.hyp0).eqSymm
              exact rationalEq_of_eq ((e1.eqTrans (e2.eqTrans e3)).eqTrans hSubR.wk.wk.eqSymm)
        simpa only [Δ₂, A₂, B₂, D₃, m₃, t₃, o₃, A, B, i, j, Syn.shift, subst_blockDiagMat,
          subst_subMat, PTm.subst_zero, PTm.subst_add] using eq
      have hPosT1 := positivePivots_congr_matEq hSplitEq hBlockPos
      have hEqMat : Δ ⊢[PRAAx] subMat D₁ zero zero (t + one) (t + one) ≐
          subMat D₁ zero zero (succ t) (succ t) := by
        ipra_congr (subMat (var 0) zero zero (var 1) (var 1) : PTm 2) with [.eqRefl D₁, ht1_eq]
          using [subst_subMat, PTm.subst_zero]
      exact positivePivots_congr hEqMat ht1_eq hPosT1
  have hm := hall.allE m
  simp only [invFm, D₁, m₁, Fm.subst_imp, subst_le, subst_positivePivots, subst_subMat,
    PTm.subst_zero, Syn.subst_var, Syn.inst_zero, subst_inst_shift] at hm
  exact positivePivots_congr_matEq (subMat_full D m m) (hm.impE (le_refl m))

private theorem isDiagMat_identityMat (m : PTm n) : Γ ⊢[PRAAx] isDiagMat (identityMat m) m := by
  refine isDiagMat_intro _ _ ?_
  let m₂ := Syn.shift (Syn.shift m)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h0 : Δ ⊢[PRAAx] _ := identityMat_off m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
  simpa only [Δ, m₂, Syn.shift, subst_identityMat] using rationalEq_of_eq h0

private theorem symmetric_identityMat (m : PTm n) : Γ ⊢[PRAAx] symmetric (identityMat m) m :=
  symmetric_of_isDiagMat (identityMat m) m (isDiagMat_identityMat m)

theorem positivePivots_identityMat (m : PTm n) : Γ ⊢[PRAAx] positivePivots (identityMat m) m := by
  refine positivePivots_of_isDiagMat (identityMat m) m (isDiagMat_identityMat m) ?_
  refine .allI (.impI ?_)
  let m₁ := Syn.shift m
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have h1 : Δ ⊢[PRAAx] _ := identityMat_diag m₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl (var 0))
  simpa only [Δ, m₁, Syn.shift, subst_identityMat] using
    positive_congr h1.eqSymm (scalar_one_positive (Γ := Δ))

private theorem isDiagMat_diagMat (m d : PTm n) : Γ ⊢[PRAAx] isDiagMat (diagMat m d) m := by
  refine isDiagMat_intro _ _ ?_
  let m₂ := Syn.shift (Syn.shift m); let d₂ := Syn.shift (Syn.shift d)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h0 : Δ ⊢[PRAAx] _ := diagMat_off m₂ d₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
  simpa only [Δ, m₂, d₂, Syn.shift, subst_diagMat] using rationalEq_of_eq h0

private theorem symmetric_diagMat (m d : PTm n) : Γ ⊢[PRAAx] symmetric (diagMat m d) m :=
  symmetric_of_isDiagMat (diagMat m d) m (isDiagMat_diagMat m d)

theorem positivePivots_diagMat (m d : PTm n)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      positive (entry (Syn.shift d) (var 0)))) :
    Γ ⊢[PRAAx] positivePivots (diagMat m d) m := by
  refine positivePivots_of_isDiagMat (diagMat m d) m (isDiagMat_diagMat m d) ?_
  refine .allI (.impI ?_)
  let m₁ := Syn.shift m; let d₁ := Syn.shift d
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have hd₀ : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
      positive (entry (Syn.shift d₁) (var 0))) := by
    simpa only [m₁, d₁, Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
      subst_positive, subst_entry, Syn.subst_var, up_var_zero, subst_up_shift_var,
      Syn.subst_shift, Syn.shift_subst] using hd.shift
  have hd₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
      positive (entry (Syn.shift d₁) (var 0))) := hd₀.wk
  have hpi : Δ ⊢[PRAAx] positive (entry d₁ (var 0)) := by
    have he := hd₁.allE (var 0)
    simp only [Fm.subst_imp, subst_lt, subst_positive, subst_entry, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] at he
    exact he.impE Prf.hyp0
  have hdd : Δ ⊢[PRAAx] _ := diagMat_diag m₁ d₁ (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl (var 0))
  simpa only [Δ, m₁, d₁, Syn.shift, subst_diagMat] using positive_congr hdd.eqSymm hpi

theorem positivePivots_principal_subMat (H r k m : PTm n)
    (hrk : Γ ⊢[PRAAx] le (r + k) m)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] positivePivots (subMat H r r k k) k := by
  have hSsym := symmetric_principal_subMat hrk hSym
  refine positivePivots_of_posDef (subMat H r r k k) k hSsym (.allI ?_)
  let x : PTm (n + 1) := var 0
  let H₁ := Syn.shift H; let r₁ := Syn.shift r; let k₁ := Syn.shift k; let m₁ := Syn.shift m
  let Δ := Γ.map Fm.shift
  have hrk₁ : Δ ⊢[PRAAx] le (r₁ + k₁) m₁ := by
    simpa only [Δ, r₁, k₁, m₁, Fm.shift, Syn.shift, subst_le, PTm.subst_add] using hrk.shift
  have hSym₁ : Δ ⊢[PRAAx] symmetric H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : Δ ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  let tail := PTm.monus m₁ (r₁ + k₁)
  let wMid := vcatMat x (zeroMat tail one) k₁ tail one
  let w := vcatMat (zeroMat r₁ one) wMid r₁ (k₁ + tail) one
  have hm_eq : Δ ⊢[PRAAx] r₁ + (k₁ + tail) ≐ m₁ :=
    (add_assoc r₁ k₁ tail).eqSymm.eqTrans (eq_add_of_le hrk₁).eqSymm
  have hSubEq : Δ ⊢[PRAAx] matEq (subMat (subMat H₁ r₁ r₁ (k₁ + tail) (k₁ + tail)) zero zero k₁ k₁)
      (subMat H₁ r₁ r₁ k₁ k₁) k₁ k₁ := by
    refine matEq_intro _ _ k₁ k₁ ?_
    let H₃ := Syn.shift (Syn.shift H₁); let r₃ := Syn.shift (Syn.shift r₁)
    let k₃ := Syn.shift (Syn.shift k₁); let m₃ := Syn.shift (Syn.shift m₁)
    let tail₃ := Syn.shift (Syn.shift tail)
    let i : PTm (n + 3) := var 1; let j : PTm (n + 3) := var 0
    let Δ₂ := lt j k₃ :: lt i k₃ :: Δ.map (Fm.shift ∘ Fm.shift)
    have hkt : Δ₂ ⊢[PRAAx] lt i (k₃ + tail₃) := ipra_lt_add_right tail₃ Prf.hyp1
    have hjt : Δ₂ ⊢[PRAAx] lt j (k₃ + tail₃) := ipra_lt_add_right tail₃ Prf.hyp0
    have e1 : Δ₂ ⊢[PRAAx] _ := subMat_zero_at (subMat H₃ r₃ r₃ (k₃ + tail₃) (k₃ + tail₃))
      k₃ k₃ i j Prf.hyp1 Prf.hyp0
    have e2 := subMat_at H₃ r₃ r₃ (k₃ + tail₃) (k₃ + tail₃) i j hkt hjt
    have e3 : Δ₂ ⊢[PRAAx] _ := subMat_at H₃ r₃ r₃ k₃ k₃ i j Prf.hyp1 Prf.hyp0
    simpa only [Δ₂, H₃, r₃, k₃, m₃, tail₃, tail, i, j, Syn.shift, subst_subMat,
      PTm.subst_zero, PTm.subst_add] using rationalEq_of_eq (e1.eqTrans (e2.eqTrans e3.eqSymm))
  have hQeq : Δ ⊢[PRAAx] rationalEq (quadForm H₁ w m₁)
      (quadForm (Syn.shift (subMat H r r k k)) x k₁) := by
    simpa only [H₁, r₁, k₁, Syn.shift, subst_subMat] using
      rationalEq_trans (rationalEq_of_eq (quadForm_congr_dim (H := H₁) (u := w) hm_eq.eqSymm))
        (rationalEq_trans (quadForm_vcat_zero_top H₁ wMid r₁ (k₁ + tail))
          (rationalEq_trans (quadForm_vcat_zero_bot (subMat H₁ r₁ r₁ (k₁ + tail) (k₁ + tail)) x k₁ tail)
            (quadForm_congr_matEq hSubEq)))
  refine .orE (posDef_at (posDef_of_positivePivots H₁ m₁ hSym₁ hPos₁) (v := w)) ?_ ?_
  · refine .orI₁ ?_
    unfold vecZero
    refine .allI (.impI ?_)
    let i : PTm (n + 2) := var 0
    let Δ₂ := lt i (Syn.shift k₁) :: (vecZero w m₁ :: Δ).map Fm.shift
    have hi : Δ₂ ⊢[PRAAx] lt i (Syn.shift k₁) := Prf.hyp0
    have hrk₂₀ : ((vecZero w m₁ :: Δ).map Fm.shift) ⊢[PRAAx]
        le (Syn.shift r₁ + Syn.shift k₁) (Syn.shift m₁) := by
      simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_add] using hrk₁.wk.shift
    have hrk₂ : Δ₂ ⊢[PRAAx] le (Syn.shift r₁ + Syn.shift k₁) (Syn.shift m₁) := hrk₂₀.wk
    have hri_lt : Δ₂ ⊢[PRAAx] lt (Syn.shift r₁ + i) (Syn.shift m₁) :=
      le_trans (ipra_add_lt_add_left (Syn.shift r₁) hi) hrk₂
    have hri_kt : Δ₂ ⊢[PRAAx] lt (Syn.shift r₁ + i) (Syn.shift r₁ + (Syn.shift k₁ + Syn.shift tail)) := by
      have hm2a : (vecZero w m₁ :: Δ) ⊢[PRAAx] r₁ + (k₁ + tail) ≐ m₁ := hm_eq.wk
      have hm2₀ : ((vecZero w m₁ :: Δ).map Fm.shift) ⊢[PRAAx]
          Syn.shift r₁ + (Syn.shift k₁ + Syn.shift tail) ≐ Syn.shift m₁ := by
        simpa only [Fm.shift, Syn.shift, Fm.subst_eq, PTm.subst_add] using hm2a.shift
      exact lt_congr (.eqRefl _) hm2₀.wk.eqSymm hri_lt
    have hw₂₀ : ((vecZero w m₁ :: Δ).map Fm.shift) ⊢[PRAAx] vecZero (Syn.shift w) (Syn.shift m₁) := by
      simpa only [Fm.shift, Syn.shift, subst_vecZero] using
        (Prf.hyp0 : (vecZero w m₁ :: Δ) ⊢[PRAAx] vecZero w m₁).shift
    have hw₂ : Δ₂ ⊢[PRAAx] vecZero (Syn.shift w) (Syn.shift m₁) := hw₂₀.wk
    have hCell : Δ₂ ⊢[PRAAx] cell (Syn.shift w) (Syn.shift r₁ + i) zero ≐ cell (Syn.shift x) i zero := by
      have e1 : Δ₂ ⊢[PRAAx] _ := vcatMat_bot (zeroMat (Syn.shift r₁) one) (Syn.shift wMid)
        (Syn.shift r₁) (Syn.shift k₁ + Syn.shift tail) one (Syn.shift r₁ + i) zero
        (ipra_le_add_right (Syn.shift r₁) i) hri_kt zero_lt_one
      have hm1 : Δ₂ ⊢[PRAAx] PTm.monus (Syn.shift r₁ + i) (Syn.shift r₁) ≐ i :=
        add_left_cancel ((eq_add_of_le (ipra_le_add_right (Syn.shift r₁) i)).eqSymm)
      have e2 : Δ₂ ⊢[PRAAx] _ := vcatMat_top (Syn.shift x) (zeroMat (Syn.shift tail) one)
        (Syn.shift k₁) (Syn.shift tail) one i zero hi zero_lt_one
      have e2' : Δ₂ ⊢[PRAAx] cell (Syn.shift wMid) i zero ≐ cell (Syn.shift x) i zero := by
        simpa only [wMid, tail, Syn.shift, subst_vcatMat, subst_zeroMat, subst_one'] using e2
      simpa only [Δ₂, w, wMid, tail, Fm.shift, Syn.shift, subst_vcatMat, subst_zeroMat,
        PTm.subst_add, PTm.subst_monus, subst_one'] using
        e1.eqTrans ((cell_congr (.eqRefl _) hm1 (.eqRefl zero)).eqTrans e2')
    exact rationalEq_trans (rationalEq_of_eq hCell.eqSymm) (vecZero_at hw₂ hri_lt)
  · refine .orI₂ (positive_of_rationalEq Prf.hyp0 hQeq.wk)

theorem positivePivots_ratInv (H m : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m) :
    Γ ⊢[PRAAx] positivePivots (ratInv H m) m := by
  have hHnz := symmetric_positive_nonzero H m hSym hPos
  have hIsym := ratInv_symmetric H m hSym hHnz
  refine positivePivots_of_posDef (ratInv H m) m hIsym (.allI ?_)
  let v : PTm (n + 1) := var 0
  let H₁ := Syn.shift H; let m₁ := Syn.shift m
  let Δ := Γ.map Fm.shift
  have hSym₁ : Δ ⊢[PRAAx] symmetric H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : Δ ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  have hNz₁ : Δ ⊢[PRAAx] nonzero (determinant H₁ m₁) := symmetric_positive_nonzero H₁ m₁ hSym₁ hPos₁
  let w := matMul (ratInv H₁ m₁) v m₁ m₁ one
  have hHw : Δ ⊢[PRAAx] matEq (matMul H₁ w m₁ m₁ one) v m₁ one :=
    matEq_trans (matEq_symm (matMul_assoc H₁ (ratInv H₁ m₁) v m₁ m₁ m₁ one))
      (matEq_trans (matMul_congr_left v m₁ m₁ one (ratInv_mul_right H₁ m₁ hNz₁))
        (matMul_id_left v m₁ one))
  have hQeq : Δ ⊢[PRAAx] rationalEq (quadForm H₁ w m₁) (quadForm (Syn.shift (ratInv H m)) v m₁) := by
    have t1 : Δ ⊢[PRAAx] rationalEq (quadForm H₁ w m₁) (quadForm (ratInv H₁ m₁) v m₁) := by
      unfold quadForm bilinearForm
      have a0 : Δ ⊢[PRAAx] _ := matMul_assoc (transpose w m₁ one) H₁ w one m₁ m₁ one
      have a1 := matMul_congr_right (transpose w m₁ one) one m₁ one hHw
      have a2 : Δ ⊢[PRAAx] _ := matMul_congr_left v one m₁ one
        (transpose_matMul (ratInv H₁ m₁) v m₁ m₁ one)
      have a3 : Δ ⊢[PRAAx] _ := matMul_congr_left v one m₁ one
        (matMul_congr_right (transpose v m₁ one) one m₁ m₁
          (symmetric_to_matEq_transpose (ratInv_symmetric H₁ m₁ hSym₁ hNz₁)))
      exact matEq_at (matEq_trans a0 (matEq_trans a1 (matEq_trans a2 a3))) zero_lt_one zero_lt_one
    simpa only [H₁, m₁, Syn.shift, subst_ratInv] using t1
  refine .orE (posDef_at (posDef_of_positivePivots H₁ m₁ hSym₁ hPos₁) (v := w)) ?_ ?_
  · refine .orI₁ ?_
    have hw0 := matEq_zeroMat_of_vecZero (Γ := vecZero w m₁ :: Δ) Prf.hyp0
    have hv0 : (vecZero w m₁ :: Δ) ⊢[PRAAx] matEq v (zeroMat m₁ one) m₁ one :=
      matEq_trans (matEq_symm hHw.wk)
        (matEq_trans (matMul_congr_right H₁ m₁ m₁ one hw0) (matMul_zero_right m₁ m₁ one H₁))
    exact vecZero_congr_matEq (matEq_symm hv0) (vecZero_zeroMat m₁)
  · refine .orI₂ (positive_of_rationalEq Prf.hyp0 hQeq.wk)

theorem positivePivots_metricGram_of_inj (H V m u : PTm n)
    (hSym : Γ ⊢[PRAAx] symmetric H m)
    (hPos : Γ ⊢[PRAAx] positivePivots H m)
    (hInj : Γ ⊢[PRAAx] .all (vecZero (matMul (Syn.shift V) (var 0) (Syn.shift m) (Syn.shift u) one)
      (Syn.shift m) ⟶ vecZero (var 0) (Syn.shift u))) :
    Γ ⊢[PRAAx] positivePivots (metricGram H V m u) u := by
  have hMGsym := metricGram_symmetric H V m u hSym
  refine positivePivots_of_posDef (metricGram H V m u) u hMGsym (.allI ?_)
  let w : PTm (n + 1) := var 0
  let H₁ := Syn.shift H; let V₁ := Syn.shift V; let m₁ := Syn.shift m; let u₁ := Syn.shift u
  let Δ := Γ.map Fm.shift
  have hSym₁ : Δ ⊢[PRAAx] symmetric H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_symmetric] using hSym.shift
  have hPos₁ : Δ ⊢[PRAAx] positivePivots H₁ m₁ := by
    simpa only [Δ, H₁, m₁, Fm.shift, Syn.shift, subst_positivePivots] using hPos.shift
  have hInjAll : Δ ⊢[PRAAx] .all (vecZero (matMul (Syn.shift V₁) (var 0) (Syn.shift m₁)
      (Syn.shift u₁) one) (Syn.shift m₁) ⟶ vecZero (var 0) (Syn.shift u₁)) := by
    simpa only [Δ, V₁, m₁, u₁, Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_imp, subst_vecZero,
      subst_matMul, Syn.subst_var, up_var_zero, subst_up_shift_var, Syn.subst_shift,
      Syn.shift_subst, subst_one'] using hInj.shift
  have hInj₁ : Δ ⊢[PRAAx] vecZero (matMul V₁ w m₁ u₁ one) m₁ ⟶ vecZero w u₁ := by
    have he := hInjAll.allE w
    simpa only [w, Fm.subst_imp, subst_vecZero, subst_matMul, Syn.subst_var, Syn.inst_zero,
      subst_inst_shift, subst_one'] using he
  have hQeq : Δ ⊢[PRAAx] rationalEq (quadForm (Syn.shift (metricGram H V m u)) w u₁)
      (quadForm H₁ (matMul V₁ w m₁ u₁ one) m₁) := by
    simpa only [H₁, V₁, m₁, u₁, Syn.shift, subst_metricGram] using quadForm_metricGram H₁ V₁ w m₁ u₁
  refine .orE (posDef_at (posDef_of_positivePivots H₁ m₁ hSym₁ hPos₁) (v := matMul V₁ w m₁ u₁ one))
    (.orI₁ (Prf.impE hInj₁.wk Prf.hyp0))
    (.orI₂ (positive_of_rationalEq Prf.hyp0 (rationalEq_symm hQeq.wk)))

private theorem isDiagMat_matKron (DA DB m₁ m₂ : PTm n)
    (hDA : Γ ⊢[PRAAx] isDiagMat DA m₁) (hDB : Γ ⊢[PRAAx] isDiagMat DB m₂) :
    Γ ⊢[PRAAx] isDiagMat (matKron DA DB m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  refine isDiagMat_intro _ _ ?_
  let DA₂ := Syn.shift (Syn.shift DA); let DB₂ := Syn.shift (Syn.shift DB)
  let m₁₂ := Syn.shift (Syn.shift m₁); let m₂₂ := Syn.shift (Syn.shift m₂)
  let r : PTm (n + 2) := var 1; let c : PTm (n + 2) := var 0
  let Δ := neg (r ≐ c) :: lt c (m₁₂ * m₂₂) :: lt r (m₁₂ * m₂₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hr : Δ ⊢[PRAAx] lt r (m₁₂ * m₂₂) := Prf.hyp1.wk
  have hc : Δ ⊢[PRAAx] lt c (m₁₂ * m₂₂) := Prf.hyp0.wk
  have hDA₀ : (Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] isDiagMat DA₂ m₁₂ := by
    simpa only [DA₂, m₁₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift,
      RationalLocalSmith.subst_isDiagMat] using hDA.shift.shift
  have hDA₂ : Δ ⊢[PRAAx] isDiagMat DA₂ m₁₂ := hDA₀.wk.wk.wk
  have hDB₀ : (Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx] isDiagMat DB₂ m₂₂ := by
    simpa only [DB₂, m₂₂, List.map_map, Function.comp_apply, Fm.shift, Syn.shift,
      RationalLocalSmith.subst_isDiagMat] using hDB.shift.shift
  have hDB₂ : Δ ⊢[PRAAx] isDiagMat DB₂ m₂₂ := hDB₀.wk.wk.wk
  have hm2_succ := lt_factor_right hr
  have hr_dm := div_mod_at (x := r) hm2_succ
  have hc_dm := div_mod_at (x := c) hm2_succ
  have hqr : Δ ⊢[PRAAx] lt (quo r m₂₂) m₁₂ := kron_quo_lt hr
  have hqc : Δ ⊢[PRAAx] lt (quo c m₂₂) m₁₂ := kron_quo_lt hc
  have hk : Δ ⊢[PRAAx] _ := matKron_at DA₂ DB₂ m₁₂ m₁₂ m₂₂ m₂₂ r c hr hc
  have hZero : Δ ⊢[PRAAx] rationalEq (cell (matKron DA₂ DB₂ m₁₂ m₁₂ m₂₂ m₂₂) r c) scalarZero := by
    refine .orE (eq_or_ne (quo r m₂₂) (quo c m₂₂)) ?_ ?_
    · refine .orE (eq_or_ne (rem r m₂₂) (rem c m₂₂)) ?_ ?_
      · let Δbad := (rem r m₂₂ ≐ rem c m₂₂) :: (quo r m₂₂ ≐ quo c m₂₂) :: Δ
        have hrc : Δbad ⊢[PRAAx] r ≐ c :=
          hr_dm.andE₁.wk.wk.eqTrans
            ((congrAdd (congrMul (.eqRefl m₂₂) Prf.hyp1) Prf.hyp0).eqTrans hc_dm.andE₁.wk.wk.eqSymm)
        exact .botE _ ((Prf.hyp0 : Δ ⊢[PRAAx] neg (r ≐ c)).wk.wk.impE hrc)
      · have hzB : (neg (rem r m₂₂ ≐ rem c m₂₂) :: (quo r m₂₂ ≐ quo c m₂₂) :: Δ) ⊢[PRAAx] _ :=
          isDiagMat_at hDB₂.wk.wk hr_dm.andE₂.wk.wk hc_dm.andE₂.wk.wk Prf.hyp0
        exact rationalEq_trans (rationalEq_of_eq hk.wk.wk)
          (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hzB)
            (rationalEq_of_eq (multiply_zero_right _)))
    · have hzA : (neg (quo r m₂₂ ≐ quo c m₂₂) :: Δ) ⊢[PRAAx] _ :=
        isDiagMat_at hDA₂.wk hqr.wk hqc.wk Prf.hyp0
      exact rationalEq_trans (rationalEq_of_eq hk.wk)
        (rationalEq_trans (rationalEq_multiply_congr hzA (rationalEq_refl _))
          (rationalEq_of_eq (multiply_zero_left _)))
  simpa only [Δ, DA₂, DB₂, m₁₂, m₂₂, r, c, Syn.shift, RationalKroneckerProduct.subst_matKron,
    PTm.subst_mul] using hZero

private theorem posDiag_matKron (DA DB m₁ m₂ : PTm n)
    (hDA_pos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
      positive (cell (Syn.shift DA) (var 0) (var 0))))
    (hDB_pos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
      positive (cell (Syn.shift DB) (var 0) (var 0)))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (m₁ * m₂)) ⟶
      positive (cell (Syn.shift (matKron DA DB m₁ m₁ m₂ m₂)) (var 0) (var 0))) := by
  refine .allI (.impI ?_)
  let r : PTm (n + 1) := var 0
  let DA₁ := Syn.shift DA; let DB₁ := Syn.shift DB
  let m₁' := Syn.shift m₁; let m₂' := Syn.shift m₂
  let Δ := lt r (m₁' * m₂') :: Γ.map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r (m₁' * m₂') := Prf.hyp0
  have hr_dm := div_mod_at (x := r) (lt_factor_right hr)
  have hqr := kron_quo_lt hr
  have hk : Δ ⊢[PRAAx] _ := matKron_at DA₁ DB₁ m₁' m₁' m₂' m₂' r r hr hr
  have hAall₀ : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁') ⟶
      positive (cell (Syn.shift DA₁) (var 0) (var 0))) := by
    simpa only [DA₁, m₁', Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_imp,
      subst_lt, subst_positive, subst_cell, Syn.subst_var, up_var_zero, subst_up_shift_var,
      Syn.subst_shift, Syn.shift_subst] using hDA_pos.shift
  have hAall : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁') ⟶
      positive (cell (Syn.shift DA₁) (var 0) (var 0))) := hAall₀.wk
  have hBall₀ : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂') ⟶
      positive (cell (Syn.shift DB₁) (var 0) (var 0))) := by
    simpa only [DB₁, m₂', Fm.shift, Syn.shift, Fm.subst_all, Fm.subst_imp,
      subst_lt, subst_positive, subst_cell, Syn.subst_var, up_var_zero, subst_up_shift_var,
      Syn.subst_shift, Syn.shift_subst] using hDB_pos.shift
  have hBall : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂') ⟶
      positive (cell (Syn.shift DB₁) (var 0) (var 0))) := hBall₀.wk
  have hPA := (hAall.allE (quo r m₂')).impE (by
    simpa only [Fm.subst_imp, subst_lt, subst_positive, subst_cell, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] using hqr)
  have hPB := (hBall.allE (rem r m₂')).impE (by
    simpa only [Fm.subst_imp, subst_lt, subst_positive, subst_cell, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] using hr_dm.andE₂)
  have hPA' : Δ ⊢[PRAAx] positive (cell DA₁ (quo r m₂') (quo r m₂')) := by
    simpa only [Fm.subst_imp, subst_lt, subst_positive, subst_cell, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] using hPA
  have hPB' : Δ ⊢[PRAAx] positive (cell DB₁ (rem r m₂') (rem r m₂')) := by
    simpa only [Fm.subst_imp, subst_lt, subst_positive, subst_cell, Syn.subst_var,
      Syn.inst_zero, subst_inst_shift] using hPB
  have hProd := positive_congr hk.eqSymm (positive_mul hPA' hPB')
  simpa only [Δ, DA₁, DB₁, m₁', m₂', r, Syn.shift,
    RationalKroneckerProduct.subst_matKron, PTm.subst_mul] using hProd

theorem positivePivots_matKron (A B m₁ m₂ : PTm n)
    (hAsym : Γ ⊢[PRAAx] symmetric A m₁) (hApos : Γ ⊢[PRAAx] positivePivots A m₁)
    (hBsym : Γ ⊢[PRAAx] symmetric B m₂) (hBpos : Γ ⊢[PRAAx] positivePivots B m₂) :
    Γ ⊢[PRAAx] positivePivots (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) := by
  let LA := scaledFactor A m₁; let DA := metric pivotWeight m₁ (pairT A m₁)
  let LB := scaledFactor B m₂; let DB := metric pivotWeight m₂ (pairT B m₂)
  have hLAnz := positive_pivots_factor_nonzero A m₁ hAsym hApos
  have hLBnz := positive_pivots_factor_nonzero B m₂ hBsym hBpos
  have hLnz := nonzero_determinant_matKron LA LB m₁ m₂ hLAnz hLBnz
  have hDA_isDiag := pd_metric_isDiag (Γ := Γ) A m₁
  have hDB_isDiag := pd_metric_isDiag (Γ := Γ) B m₂
  have hPWa := positive_pivots_weights A m₁ hApos
  have hPWb := positive_pivots_weights B m₂ hBpos
  have hDA_pos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶
      positive (cell (Syn.shift DA) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let i : PTm (n + 1) := var 0
    let A₁ := Syn.shift A; let m₁' := Syn.shift m₁
    let Δ := lt i m₁' :: Γ.map Fm.shift
    have hPWa₀ : (Γ.map Fm.shift) ⊢[PRAAx] positiveWeights pivotWeight m₁' (pairT A₁ m₁') := by
      simpa only [A₁, m₁', Fm.shift, Syn.shift, subst_positiveWeights, subst_pairT] using hPWa.shift
    have hPWa₁ : Δ ⊢[PRAAx] positiveWeights pivotWeight m₁' (pairT A₁ m₁') := hPWa₀.wk
    have hw1 : Δ ⊢[PRAAx] lt i m₁' ⟶ le one (inst2 pivotWeight i (pairT A₁ m₁')) := by
      have he := hPWa₁.allE i
      simpa only [positiveWeights, Fm.subst_imp, subst_lt, subst_le,
        subst_inst2, subst_pairT, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift, subst_one'] using he
    have hw_le := hw1.impE Prf.hyp0
    have hEq : Δ ⊢[PRAAx] _ := rationalEq_trans
      (matEq_at (metric_eq_diagMat pivotWeight m₁' (pairT A₁ m₁')) Prf.hyp0 Prf.hyp0)
      (rationalEq_of_eq ((diagMat_diag m₁' (weightList pivotWeight m₁' (pairT A₁ m₁')) i i
        Prf.hyp0 Prf.hyp0 (.eqRefl i)).eqTrans (weight_read pivotWeight m₁' (pairT A₁ m₁') i Prf.hyp0)))
    have hRes := positive_of_rationalEq (positive_natCode_of_pos hw_le) (rationalEq_symm hEq)
    simpa only [Δ, DA, A₁, m₁', i, Syn.shift, subst_metric, subst_pairT] using hRes
  have hDB_pos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶
      positive (cell (Syn.shift DB) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let j : PTm (n + 1) := var 0
    let B₁ := Syn.shift B; let m₂' := Syn.shift m₂
    let Δ := lt j m₂' :: Γ.map Fm.shift
    have hPWb₀ : (Γ.map Fm.shift) ⊢[PRAAx] positiveWeights pivotWeight m₂' (pairT B₁ m₂') := by
      simpa only [B₁, m₂', Fm.shift, Syn.shift, subst_positiveWeights, subst_pairT] using hPWb.shift
    have hPWb₁ : Δ ⊢[PRAAx] positiveWeights pivotWeight m₂' (pairT B₁ m₂') := hPWb₀.wk
    have hw1 : Δ ⊢[PRAAx] lt j m₂' ⟶ le one (inst2 pivotWeight j (pairT B₁ m₂')) := by
      have he := hPWb₁.allE j
      simpa only [positiveWeights, Fm.subst_imp, subst_lt, subst_le,
        subst_inst2, subst_pairT, Syn.subst_var, Syn.inst_zero,
        subst_inst_shift, subst_one'] using he
    have hw_le := hw1.impE Prf.hyp0
    have hEq : Δ ⊢[PRAAx] _ := rationalEq_trans
      (matEq_at (metric_eq_diagMat pivotWeight m₂' (pairT B₁ m₂')) Prf.hyp0 Prf.hyp0)
      (rationalEq_of_eq ((diagMat_diag m₂' (weightList pivotWeight m₂' (pairT B₁ m₂')) j j
        Prf.hyp0 Prf.hyp0 (.eqRefl j)).eqTrans (weight_read pivotWeight m₂' (pairT B₁ m₂') j Prf.hyp0)))
    have hRes := positive_of_rationalEq (positive_natCode_of_pos hw_le) (rationalEq_symm hEq)
    simpa only [Δ, DB, B₁, m₂', j, Syn.shift, subst_metric, subst_pairT] using hRes
  let DK := matKron DA DB m₁ m₁ m₂ m₂
  have hDK_diag := isDiagMat_matKron DA DB m₁ m₂ hDA_isDiag hDB_isDiag
  have hDK_posDiag := posDiag_matKron DA DB m₁ m₂ hDA_pos hDB_pos
  have hDKpos := positivePivots_of_isDiagMat DK (m₁ * m₂) hDK_diag hDK_posDiag
  have hDKsym := symmetric_of_isDiagMat DK (m₁ * m₂) hDK_diag
  have hGramPos := positivePivots_gramMatrix_of_nonzero_det DK (matKron LA LB m₁ m₁ m₂ m₂)
    (m₁ * m₂) hDKsym hDKpos hLnz
  have hMG_A : Γ ⊢[PRAAx] matEq A (metricGram DA LA m₁ m₁) m₁ m₁ :=
    pd_factor_matEq A m₁ hAsym hApos
  have hMG_B : Γ ⊢[PRAAx] matEq B (metricGram DB LB m₂ m₂) m₂ m₂ :=
    pd_factor_matEq B m₂ hBsym hBpos
  have hFullEq : Γ ⊢[PRAAx] matEq
      (RationalDeterminantGramMatrix.gramMatrix DK (matKron LA LB m₁ m₁ m₂ m₂) (m₁ * m₂))
      (matKron A B m₁ m₁ m₂ m₂) (m₁ * m₂) (m₁ * m₂) := matEq_trans
    (matEq_gramMatrix_metricGram DK (matKron LA LB m₁ m₁ m₂ m₂) (m₁ * m₂))
    (matEq_trans (metricGram_matKron DA DB LA LB m₁ m₁ m₂ m₂)
      (matKron_congr_matEq (matEq_symm hMG_A) (matEq_symm hMG_B)))
  exact positivePivots_congr_matEq hFullEq hGramPos

theorem positivePivots_blockMetric (T v h : PTm n)
    (hTsym : Γ ⊢[PRAAx] symmetric T h) (hTpos : Γ ⊢[PRAAx] positivePivots T h) :
    Γ ⊢[PRAAx] positivePivots (blockMetric T v h) (v * h) :=
  positivePivots_matKron (identityMat v) T v h
    (symmetric_identityMat v) (positivePivots_identityMat v) hTsym hTpos

theorem positivePivots_weightedTraceMetric (w T v h : PTm n)
    (hw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift v) ⟶ positive (entry (Syn.shift w) (var 0))))
    (hTsym : Γ ⊢[PRAAx] symmetric T h) (hTpos : Γ ⊢[PRAAx] positivePivots T h) :
    Γ ⊢[PRAAx] positivePivots (weightedTraceMetric w T v h) (v * h) :=
  positivePivots_matKron (diagMat v w) T v h
    (symmetric_diagMat v w) (positivePivots_diagMat v w hw) hTsym hTpos

/-! ## Section 5: Axiom Audit -/

#print axioms posSemiDef_at
#print axioms posDef_at
#print axioms loewnerLe_at
#print axioms vecZero_at
#print axioms vecZero_congr_matEq
#print axioms vecZero_zeroMat
#print axioms matEq_zeroMat_of_vecZero
#print axioms posDef_of_nonzero_entry
#print axioms quadForm_congr_dim
#print axioms quadForm_congr_matEq
#print axioms bilinearForm_congr_vec
#print axioms quadForm_congr_vec
#print axioms bilinearForm_symm
#print axioms bilinearForm_add_left
#print axioms bilinearForm_add_right
#print axioms bilinearForm_neg_left
#print axioms bilinearForm_neg_right
#print axioms bilinearForm_sub_left
#print axioms bilinearForm_sub_right
#print axioms quadForm_add_expand
#print axioms quadForm_add_split
#print axioms quadForm_zero_vec
#print axioms quadForm_neg
#print axioms quadForm_matAdd_metric
#print axioms quadForm_matNeg_metric
#print axioms quadForm_matSub_metric
#print axioms quadForm_scaleMat
#print axioms quadForm_metricGram
#print axioms quadForm_stdBasisVec
#print axioms symmetric_principal_subMat
#print axioms symmetric_scaleMat
#print axioms symmetric_matAdd
#print axioms symmetric_matSub
#print axioms symmetric_blockDiagMat
#print axioms matEq_blockDiagMat_blockUpperTri
#print axioms matMul_blockUpperTri_vcat
#print axioms matMul_blockUpperTri
#print axioms transpose_blockUpperTri
#print axioms quadForm_blockDiagMat
#print axioms quadForm_vcat_zero_bot
#print axioms quadForm_vcat_zero_top
#print axioms subMat_bot_left_eq_transpose
#print axioms quadForm_schur_split
#print axioms quadForm_schurLift
#print axioms positivePivots_of_posDef
#print axioms posDef_of_positivePivots
#print axioms posDef_iff_positivePivots
#print axioms posSemiDef_of_positivePivots
#print axioms posSemiDef_of_posDef
#print axioms positivePivots_scaleMat
#print axioms positivePivots_matAdd_psd
#print axioms positivePivots_matAdd
#print axioms positivePivots_add_metricGram
#print axioms positivePivots_blockDiagMat
#print axioms symmetric_of_isDiagMat
#print axioms positivePivots_of_isDiagMat
#print axioms positivePivots_identityMat
#print axioms positivePivots_diagMat
#print axioms positivePivots_principal_subMat
#print axioms positivePivots_ratInv
#print axioms positivePivots_metricGram_of_inj
#print axioms positivePivots_matKron
#print axioms positivePivots_blockMetric
#print axioms positivePivots_weightedTraceMetric

end LeanProofs.IPRA.Analysis.RationalPositiveDefiniteEquivalence
