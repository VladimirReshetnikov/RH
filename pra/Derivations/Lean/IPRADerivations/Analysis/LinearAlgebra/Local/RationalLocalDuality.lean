import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent

/-!
# Constructive `p`-Local Duality, Intersection Calculus, and Torsion Bounds

General `p`-local linear algebra module (outside `GRH/`) formalizing finite-precision module-lattice
congruence invariance, intersections and relative length, exact orthogonal / Pontryagin duality over
`ℤ_(p)/p^e`, and prime-power torsion filtration bounds inside iPRA — corresponding to the general
local-algebra core of `Lib/General/Algebra/FittingIdealsAndLengths.lean` and
`Lib/General/Algebra/BlockFittingBound.lean`:

- **Section 0**: Matrix/inverse bridges (`matEq_ratSmithInv_localSmithInv`, `scaleMat_transpose`,
  `peDivRect_transpose`) and `p^e`-congruence determinant/unimodularity/length invariance
  (`peDivRect_det_unimodular`, `peDivRect_modLen_eq`).
- **Section 1**: Finite-precision intersection `interModLattice` (`latticeInterBasis`) and relative
  length `relLen p A B r e := modLen p A r e ∸ modLen p (interModLattice p A B r) r e`: Noether's
  Second Isomorphism modularity (`modLen_inter_add_sum`), `relLen` monotonicity, triangle inequality
  (`relLen_trans`), intersection subadditivity (`relLen_inter_le`), iterated intersections
  (`interModLatticeSeq`, `isModLattice_interModLatticeSeq`, `relLen_interSeq_le`), kernel/preimage
  relative-length identities (`relLen_ker_eq_im`, `preimageModLattice`, `relLen_preimage_eq`), and
  contravariant map monotonicity (`relLen_le_of_mapsTo`).
- **Section 2**: Exact orthogonal / Pontryagin duality over `ℤ_(p)/p^e` (`dualModLattice p L r e
  := (p^e · L⁻¹)ᵀ`): closure, involution, inclusion-reversal, exact orthogonality correspondence
  (`dualModLattice_orth_iff`), exact transpose-kernel duality for `spanModLattice`
  (`kerLattice_transpose_eq_dual_span`), and kernel length bound `modLen(ker(M)) ≤ v_p(det M)`
  (`modLen_ker_le_det_val`, `modLen_ker_right_le_det_val`).
- **Section 3**: Prime-power torsion filtration `pPowTorsionPreimage`, constructive `0/1` Smith
  diagonal witness selection (`pTorsionWitnessMat`, `pTorsion_smith_witness`), and general
  torsion-relation length bounds (`relLen_le_of_prime_torsion`, `relLen_le_of_relations`).
- **Section 4**: Axiom audit (`#print axioms`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalDuality

open_ipra
open LeanProofs.IPRA (one two inst2 inst3 subst_inst2 subst_inst3 congrInst2 sumF sum_zero sum_succ'
  rec2_zero rec2_succ add_le_add₂ add_le_add_left add_le_add_right subst_repl_shift
  pw pw_zero pw_add pw_succ zero_or_succ succ_mul zero_mul one_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  embed subst_embed embed_eq_iff embed_canonical embed_zero embed_one embed_multiply embed_congr)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed well_formed_unique)
open RationalRepresentations (represents_multiply)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (add_congr multiply_congr)
open RationalArithmetic (add multiply negative recode productDenominator
  subst_add subst_multiply subst_negative multiply_guard product_denominator_positive)
open RationalDivision (divide subtract reciprocal reciprocal_nonzero multiply_reciprocal_right
  multiply_reciprocal_left multiply_one_right rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_recode rationalEq_multiply_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral integral_multiply denominator_valuation_zero
  determinant_integral subst_integral)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_one value_reciprocal atLeast_mono
  atLeast_zero_of_integral atLeast_multiply zle_refl zle_trans zle_congr zle_add zle_neg
  zle_sub_add_iff zle_antisymm le_of_add_le_add_left)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero qmul canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalMatrixAlgebra (subst_up_shift subst_succ_eq_shift
  isEq subst_isEq isEq_congr isEq_cases isEq_of_eq eq_of_isEq_one ne_of_isEq_zero isEq_of_ne isEq_self
  condVal subst_condVal condVal_congr condVal_one condVal_zero cell_congr
  matMul_cell_embedding qsum_single_term integral_one integral_zero
  identityMat subst_identityMat wellFormedRect_identityMat determinant_identityMat
  determinant_congr_matEq determinant_matMul
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_of_eq subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul
  wellFormedRect wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq
  integral_congr integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect
  subst_integralRect unimodular subst_unimodular unimodular_symm unimodular_det_unit)
open RationalBlockMatrices (vcatMat subst_vcatMat integralRect_vcatMat hcatMat subst_hcatMat
  integralRect_hcatMat hcatMat_left subMat subst_subMat)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at integralRect_zeroMat matNeg subst_matNeg
  integralRect_matNeg matAdd subst_matAdd integralRect_matAdd matAdd_congr_matEq matAdd_comm
  matAdd_assoc matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matEq_vcatMat
  matMul_zero_left matMul_zero_right matMul_hcat_vcat matMul_vcat_left transpose_identityMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matAdd_sub_cancel)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
  integralRect_scaleMat localSmithInv subst_localSmithInv localSmithInv_mul_right
  localSmithInv_mul_left unimodular_of_det_val_zero ratSmithInv ratSmithInv_mul_right
  ratSmithInv_mul_left)
open RationalLocalSmith (nonzero_multiply_iff smithS smithL smithLinv smithR smithRinv
  subst_smithS subst_smithL subst_smithLinv subst_smithR subst_smithRinv
  local_smith_unimodular_left local_smith_unimodular_right local_smith_integral
  local_smith_factorization local_smith_off_diag_zero isDiagMat isDiagMat_at isDiagMat_smithS
  diagValSum subst_diagValSum toZ_diagValSum_zero toZ_diagValSum_succ
  local_smith_square_nonzero_iff local_smith_square_det_val)
open RationalLocalLattice (rowBasis subst_rowBasis rowBasisCoord subst_rowBasisCoord
  rowBasisSpan subst_rowBasisSpan rowBasisCoord_integral rowBasisSpan_integral rowBasis_span_eq
  rowBasis_det_val rowLatticeVal integralRect_subMat_zero matEq_subMat_zero matMul_topRows)
open RationalLocalDefect (integralRect_subMat matEq_subMat matEq_hcat_subMat matMul_subMat_rows
  matEq_vcat_subMat)
open RationalLocalClearing (isRectDiagMat subst_isRectDiagMat isRectDiagMat_intro
  matMul_rectDiag_left_lt matMul_rectDiag_right_lt)
open RationalLocalEigenvalueCount (bitSum subst_bitSum bitSum_zero bitSum_succ bitSum_congr
  nthBitPos subst_nthBitPos nthBitPos_spec nthBitPos_strict_mono)
open RationalLocalExceptional (natVal subst_natVal matMul_add_left scaleMat_add scaleMat_neg
  pDivRect subst_pDivRect pDivRect_intro pDivRect_at nearId_add_unimodular matInv_unique
  adjMat subst_adjMat integralRect_adjMat)
open RationalLocalOptimalCarry (integralRect_transpose transpose_congr_matEq transpose_transpose
  transpose_matMul)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalLocalLifting (latticeInterBasis subst_latticeInterBasis latticeInter_val_add_sum_eq
  latticeInterFactor latticeInter_universal latticeInter_integral_and_subadd)
open RationalLocalModuleLength (pPow subst_pPow pInvPow subst_pInvPow pPow_props pInvPow_props
  scaleMat_pInvPow_pPow scaleMat_pPow_pInvPow natVal_eq_value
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
  sumModLattice subst_sumModLattice isModLattice_sumModLattice subModLattice_sum_left
  subModLattice_sum_right sumModLattice_universal
  imLattice subst_imLattice imLiftCoord isModLattice_imLattice imLattice_contains_image
  imLattice_lift_coord imLattice_universal imLattice_mono_domain
  kerLattice subst_kerLattice kerLattice_integral subModLattice_kerLattice
  kerLattice_annihilates kerLattice_universal isModLattice_kerLattice kerLattice_mono
  modLen_ker_add_im preimageMap subst_preimageMap integralRect_preimageMap
  peDivRect_preimageMap_of_in_lattice)
open RationalLocalTiltingDescent (integralRect_matSub peDivRect_scale_integral
  matSub_common_right subModLattice_rev_of_modLen_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_one {l : ℕ} (σ : Fin n → PTm l) :
    Syn.subst σ (one : PTm n) = one := by
  simp only [one, PTm.subst_succ, PTm.subst_zero]

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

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

private theorem zt_eq_ofNat_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b) := by
  refine ZT.derive ?_
  have e := natEq h
  simp only [ZT.toZ_ofNat]
  rw [e]

private theorem le_of_eq_ipra {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr (.eqRefl a) h (le_refl a)

private theorem ipra_le_of_add_le_add_right {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (a + c) (b + c)) : Γ ⊢[PRAAx] le a b :=
  le_of_add_le_add_left (le_congr (add_comm a c) (add_comm b c) h)

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  add_zero a

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  le_add_right a b

private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  le_add_left a b

private theorem matMul_congr_matEq {A₁ A₂ B₁ B₂ M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A₁ A₂ M K) (hB : Γ ⊢[PRAAx] matEq B₁ B₂ K N) :
    Γ ⊢[PRAAx] matEq (matMul A₁ B₁ M K N) (matMul A₂ B₂ M K N) M N :=
  matEq_trans (matMul_congr_left B₁ M K N hA) (matMul_congr_right A₂ M K N hB)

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

private def integralB {m : ℕ} (p x : PTm m) : BFm m :=
  .not (.eq (rem (denominatorOf x) p) zero)

private def nonzeroB {m : ℕ} (x : PTm m) : BFm m :=
  BFm.le one (zabs (numeratorOf x))

private def integralRectRowB {m : ℕ} (p A N i : PTm m) : BFm m :=
  .all N (integralB (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

private def integralRectB {m : ℕ} (p A M N : PTm m) : BFm m :=
  .all M (integralRectRowB (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

private def isModLatticeB {m : ℕ} (p B r e : PTm m) : BFm m :=
  .and (integralRectB p B r r)
    (.and (nonzeroB (determinant B r))
      (integralRectB p (scaleMat (pPow p e) (localSmithInv p B r) r r) r r))

/-! ## Section 0: Matrix/Inverse Bridges and `p^e`-Congruence Determinant Invariance -/

theorem matEq_ratSmithInv_localSmithInv (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A m m) (hdet : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (ratSmithInv p A m) (localSmithInv p A m) m m :=
  matInv_unique A (ratSmithInv p A m) (localSmithInv p A m) m
    (ratSmithInv_mul_left p A m hp hdet) (localSmithInv_mul_right p A m hp hA hdet)

theorem scaleMat_transpose (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (scaleMat s A M N) M N)
      (scaleMat s (transpose A M N) N M) N M := by
  refine matEq_intro _ _ N M ?_
  let s₂ := Syn.shift (Syn.shift s)
  let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) M₂ :: lt (var 1) N₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hL : Δ ⊢[PRAAx] cell (transpose (scaleMat s₂ A₂ M₂ N₂) M₂ N₂) (var 1) (var 0) ≐
      cell (scaleMat s₂ A₂ M₂ N₂) (var 0) (var 1) :=
    transpose_lookup (scaleMat s₂ A₂ M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hS : Δ ⊢[PRAAx] rationalEq (cell (scaleMat s₂ A₂ M₂ N₂) (var 0) (var 1))
      (multiply s₂ (cell A₂ (var 0) (var 1))) :=
    rationalEq_of_eq (scaleMat_at s₂ A₂ M₂ N₂ (var 0) (var 1) Prf.hyp0 Prf.hyp1)
  have hR : Δ ⊢[PRAAx] rationalEq (cell (scaleMat s₂ (transpose A₂ M₂ N₂) N₂ M₂) (var 1) (var 0))
      (multiply s₂ (cell (transpose A₂ M₂ N₂) (var 1) (var 0))) :=
    rationalEq_of_eq (scaleMat_at s₂ (transpose A₂ M₂ N₂) N₂ M₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
  have hT : Δ ⊢[PRAAx] cell (transpose A₂ M₂ N₂) (var 1) (var 0) ≐ cell A₂ (var 0) (var 1) :=
    transpose_lookup A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hTot := rationalEq_trans (rationalEq_of_eq hL)
    (rationalEq_trans hS
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl s₂) (rationalEq_of_eq hT.eqSymm))
        (rationalEq_symm hR)))
  simpa only [Δ, s₂, A₂, M₂, N₂, Syn.shift, subst_transpose, subst_scaleMat, subst_cell,
    Syn.subst_var] using hTot

theorem peDivRect_transpose {p e E M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] peDivRect p e E M N) :
    Γ ⊢[PRAAx] peDivRect p e (transpose E M N) N M :=
  integralRect_congr_matEq p (scaleMat (pInvPow p e) (transpose E M N) N M)
    (transpose (scaleMat (pInvPow p e) E M N) M N) N M hp
    (wellFormedRect_scaleMat _ _ N M) (matEq_symm (scaleMat_transpose (pInvPow p e) E M N))
    (integralRect_transpose p (scaleMat (pInvPow p e) E M N) M N h)

private theorem matAdd_sub_right (B A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd B (matSub A B M N) M N) A M N :=
  matEq_trans (matAdd_comm B (matSub A B M N) M N) (matAdd_sub_cancel A B M N)

theorem peDivRect_det_unimodular (p e A B r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAInt : Γ ⊢[PRAAx] integralRect p A r r)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r)
    (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r))
    (hprec : Γ ⊢[PRAAx] zle (value p (determinant B r) + ZT.ofNat one) (ZT.ofNat e))
    (hSub : Γ ⊢[PRAAx] peDivRect p e (matSub A B r r) r r) :
    let Binv := localSmithInv p B r
    let Qmat := matMul A Binv r r r
    Γ ⊢[PRAAx] unimodular p Qmat (localSmithInv p Qmat r) r ⋏
      nonzero (determinant A r) ⋏
      ZT.eq (value p (determinant A r)) (value p (determinant B r)) ⋏
      subModLattice p A B r ⋏ subModLattice p B A r := by
  intro Binv Qmat
  let D := matSub A B r r
  let E := scaleMat (pInvPow p e) D r r
  let Rinv := ratSmithInv p B r
  let Adj := adjMat p B r
  let d := determinant B r
  let s := multiply (pPow p e) (reciprocal d)
  let E' := matMul D Binv r r r
  have hAdjInt := integralRect_adjMat p B r hp hBInt hBNz
  have hEAInt : Γ ⊢[PRAAx] integralRect p (matMul E Adj r r r) r r :=
    integralRect_matMul p E Adj r r r hp hSub hAdjInt
  have hInvEq : Γ ⊢[PRAAx] matEq Binv Rinv r r :=
    matEq_symm (matEq_ratSmithInv_localSmithInv p B r hp hBInt hBNz)
  have hAdjInv : Γ ⊢[PRAAx] matEq (scaleMat (reciprocal d) Adj r r) Rinv r r := by
    have q1 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat (reciprocal d) d Rinv r r
    have q2 := scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left d hBNz))
      (matEq_refl Rinv r r)
    exact matEq_trans q1 (matEq_trans q2 (scaleMat_one Rinv r r))
  have hDE : Γ ⊢[PRAAx] matEq D (scaleMat (pPow p e) E r r) r r :=
    matEq_symm (scaleMat_pPow_pInvPow p e D r r hp)
  have hE'Eq : Γ ⊢[PRAAx] matEq E' (scaleMat s (matMul E Adj r r r) r r) r r := by
    have p1 := matMul_congr_matEq hDE (matEq_trans hInvEq (matEq_symm hAdjInv))
    have p2 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (pPow p e) E (scaleMat (reciprocal d) Adj r r) r r r
    have p3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (scaleMat_mul_left (reciprocal d) E Adj r r r)
    have p4 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat (pPow p e) (reciprocal d) (matMul E Adj r r r) r r
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  have hPowProps := pPow_props p e hp
  have hRecProps := value_reciprocal p d hp hBNz
  have hsVal := value_multiply p (pPow p e) (reciprocal d) hp hPowProps.andE₂.andE₁ hRecProps.andE₁
  have hsAt1 : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) s := by
    refine .impI ?_
    have hComm : (nonzero s :: Γ) ⊢[PRAAx]
        ZT.eq (ZT.ofNat one + value p d) (value p d + ZT.ofNat one) := by
      refine ZT.derive ?_
      simp only [ZT.toZ_add]
      ring
    have hz : (nonzero s :: Γ) ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat e - value p d) :=
      zle_sub_add_iff (zle_congr (zt_eq_symm hComm) (zt_eq_refl (ZT.ofNat e)) hprec.wk)
    have hEq : (nonzero s :: Γ) ⊢[PRAAx] ZT.eq (value p s) (ZT.ofNat e - value p d) := by
      refine ZT.derive ?_
      have e1 := ZT.toZ_eq (hsVal.andE₂.wk : (nonzero s :: Γ) ⊢[PRAAx] _)
      have e2 := ZT.toZ_eq (hPowProps.andE₂.andE₂.wk : (nonzero s :: Γ) ⊢[PRAAx] _)
      have e3 := ZT.toZ_eq (hRecProps.andE₂.wk : (nonzero s :: Γ) ⊢[PRAAx] _)
      simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_neg] at e1 e2 e3 ⊢
      linear_combination e1 + e2 + e3
    exact zle_congr (zt_eq_refl (ZT.ofNat one)) (zt_eq_symm hEq) hz
  have hsInt : Γ ⊢[PRAAx] integral p s := by
    have hsAt0 : Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero) s :=
      atLeast_mono (zle_ofNat_le (zero_le one)) hsAt1
    exact integral_of_nonnegative p s hp (multiply_guard (pPow p e) (reciprocal d)) hsAt0
  have hE'Int : Γ ⊢[PRAAx] integralRect p E' r r :=
    integralRect_congr_matEq p E' (scaleMat s (matMul E Adj r r r) r r) r r hp
      (wellFormedRect_matMul D Binv r r r) hE'Eq
      (integralRect_scaleMat p s (matMul E Adj r r r) r r hp hsInt hEAInt)
  have hE'pDiv : Γ ⊢[PRAAx] pDivRect p E' r r := by
    refine pDivRect_intro p E' r r hE'Int ?_
    let p₂ := Syn.shift (Syn.shift p)
    let E'₂ := Syn.shift (Syn.shift E')
    let s₂ := Syn.shift (Syn.shift s)
    let M₂ := Syn.shift (Syn.shift (matMul E Adj r r r))
    let r₂ := Syn.shift (Syn.shift r)
    let Δ := lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hsAt1₂ : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) s₂ := by
      simpa only [Δ, p₂, s₂, Fm.shift, List.map_map, Function.comp_apply, subst_atLeast,
        ZT.subst_ofNat, subst_one, Syn.shift] using hsAt1.shift.shift.wk.wk
    have hM₂Int : Δ ⊢[PRAAx] integralRect p₂ M₂ r₂ r₂ := by
      simpa only [Δ, p₂, M₂, r₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
        Syn.shift] using hEAInt.shift.shift.wk.wk
    have hM₂At0 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat zero) (cell M₂ (var 1) (var 0)) :=
      atLeast_zero_of_integral hp₂ (integralRect_at hM₂Int Prf.hyp1 Prf.hyp0)
    have hProdAt1 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (multiply s₂ (cell M₂ (var 1) (var 0))) := by
      have hm := atLeast_multiply hp₂ hsAt1₂ hM₂At0
      refine .impI ?_
      have h1 := Prf.impE hm.wk Prf.hyp0
      exact zle_congr (ZT.derive (by simp [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero])) (zt_eq_refl _) h1
    have hE'₂Eq : Δ ⊢[PRAAx] matEq E'₂ (scaleMat s₂ M₂ r₂ r₂) r₂ r₂ := by
      simpa only [Δ, E'₂, s₂, M₂, r₂, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
        subst_scaleMat, Syn.shift] using hE'Eq.shift.shift.wk.wk
    have hScAt : Δ ⊢[PRAAx] _ := scaleMat_at s₂ M₂ r₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hCellEq := rationalEq_trans (matEq_at hE'₂Eq Prf.hyp1 Prf.hyp0) (rationalEq_of_eq hScAt)
    exact atLeast_of_rationalEq hp₂ hCellEq hProdAt1
  have hQEqIdE' : Γ ⊢[PRAAx] matEq Qmat (matAdd (identityMat r) E' r r) r r := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left Binv r r r (matEq_symm (matAdd_sub_right B A r r))
    have q2 : Γ ⊢[PRAAx] _ := matMul_add_left B D Binv r r r
    have q3 := matAdd_congr_matEq (localSmithInv_mul_right p B r hp hBInt hBNz) (matEq_refl E' r r)
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hQInt : Γ ⊢[PRAAx] integralRect p Qmat r r :=
    integralRect_congr_matEq p Qmat (matAdd (identityMat r) E' r r) r r hp
      (wellFormedRect_matMul A Binv r r r) hQEqIdE'
      (integralRect_matAdd p (identityMat r) E' r r hp (integralRect_identityMat p r hp) hE'Int)
  have hNearUni := nearId_add_unimodular p E' r hp hE'pDiv
  have hNearDet := unimodular_det_unit p (matAdd (identityMat r) E' r r) _ r hp hNearUni
  have hQDet := det_val_of_matEq hp hQEqIdE' hNearDet.andE₁
  have hQDetZ : Γ ⊢[PRAAx] ZT.eq (value p (determinant Qmat r)) (ZT.ofNat zero) :=
    zt_eq_trans hQDet.andE₂ hNearDet.andE₂
  have hQUni := unimodular_of_det_val_zero p Qmat r hp hQInt hQDet.andE₁ hQDetZ
  have hSplit := det_val_split_mul hp (matEq_refl Qmat r r) hQDet.andE₁
  have hBinvDet := det_val_split_mul hp (matEq_symm (localSmithInv_mul_right p B r hp hBInt hBNz))
    (unimodular_det_unit p (identityMat r) (identityMat r) r hp
      (RationalMatrixAlgebra.unimodular_identity p r hp)).andE₁
  have hIdDet := (unimodular_det_unit p (identityMat r) (identityMat r) r hp
    (RationalMatrixAlgebra.unimodular_identity p r hp)).andE₂
  have hDetAVal : Γ ⊢[PRAAx] ZT.eq (value p (determinant A r)) (value p (determinant B r)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hQDetZ
    have e2 := ZT.toZ_eq hSplit.andE₂.andE₂
    have e3 := ZT.toZ_eq hBinvDet.andE₂.andE₂
    have e4 := ZT.toZ_eq hIdDet
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 e2 e3 e4
    linear_combination e1 - e2 + e3 - e4
  have hSubBA : Γ ⊢[PRAAx] subModLattice p B A r := by
    let Qinv := localSmithInv p Qmat r
    have hANz := hSplit.andE₁
    have hAinvEq : Γ ⊢[PRAAx] matEq (localSmithInv p A r) (matMul Binv Qinv r r r) r r := by
      refine matInv_unique A (localSmithInv p A r) (matMul Binv Qinv r r r) r
        (localSmithInv_mul_left p A r hp hAInt hANz) ?_
      have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc A Binv Qinv r r r r)
      have s2 := localSmithInv_mul_right p Qmat r hp hQUni.andE₁ hQDet.andE₁
      exact matEq_trans s1 s2
    have hBAinvEq : Γ ⊢[PRAAx] matEq (matMul B (localSmithInv p A r) r r r) Qinv r r := by
      have t1 := matMul_congr_right B r r r hAinvEq
      have t2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc B Binv Qinv r r r r)
      have t3 := matMul_congr_left Qinv r r r (localSmithInv_mul_right p B r hp hBInt hBNz)
      have t4 : Γ ⊢[PRAAx] _ := matMul_id_left Qinv r r
      exact matEq_trans t1 (matEq_trans t2 (matEq_trans t3 t4))
    exact integralRect_congr_matEq p _ Qinv r r hp (wellFormedRect_matMul _ _ r r r)
      hBAinvEq hQUni.andE₂.andE₁
  exact .andI hQUni (.andI hSplit.andE₁ (.andI hDetAVal (.andI hQInt hSubBA)))

theorem peDivRect_modLen_eq (p e A B r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hAInt : Γ ⊢[PRAAx] integralRect p A r r)
    (hSub : Γ ⊢[PRAAx] peDivRect p e (matSub A B r r) r r)
    (hprec : Γ ⊢[PRAAx] lt (natVal p (determinant B r)) e) :
    Γ ⊢[PRAAx] isModLattice p A r e ⋏ modLen p A r e ≐ modLen p B r e := by
  have hDetBInt := determinant_integral p B r hp (integralMatrix_of_integralRect hB.andE₁)
  have hvB := natVal_eq_value p (determinant B r) hp hDetBInt hB.andE₂.andE₁
  have hzPrec : Γ ⊢[PRAAx] zle (value p (determinant B r) + ZT.ofNat one) (ZT.ofNat e) := by
    have h1 : Γ ⊢[PRAAx] zle (ZT.ofNat (succ (natVal p (determinant B r)))) (ZT.ofNat e) :=
      zle_ofNat_le hprec
    refine zle_congr ?_ (zt_eq_refl (ZT.ofNat e)) h1
    refine ZT.derive ?_
    have ev := ZT.toZ_eq hvB
    simp only [ZT.toZ_add, ZT.toZ_ofNat, one, Q.mk_succ, Q.mk_zero, map_add, map_zero] at ev ⊢
    linear_combination ev
  have hUni := peDivRect_det_unimodular p e A B r hp hAInt hB.andE₁ hB.andE₂.andE₁ hzPrec hSub
  have hANz := hUni.andE₂.andE₁
  have hDetAEqB := hUni.andE₂.andE₂.andE₁
  have hBA := hUni.andE₂.andE₂.andE₂.andE₂
  have hAInvInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e) (localSmithInv p A r) r r) r r := by
    let Binv := localSmithInv p B r
    let M := matMul (scaleMat (pPow p e) Binv r r) (matMul B (localSmithInv p A r) r r r) r r r
    have hMInt : Γ ⊢[PRAAx] integralRect p M r r :=
      integralRect_matMul p (scaleMat (pPow p e) Binv r r) (matMul B (localSmithInv p A r) r r r)
        r r r hp hB.andE₂.andE₂ hBA
    have hEq : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p A r) r r) M r r := by
      have q1 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (pPow p e) Binv (matMul B (localSmithInv p A r) r r r) r r r
      have q2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
        (matMul_assoc Binv B (localSmithInv p A r) r r r r)
      have q3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
        (matMul_congr_left (localSmithInv p A r) r r r
          (localSmithInv_mul_left p B r hp hB.andE₁ hB.andE₂.andE₁))
      have q4 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
        (matMul_id_left (localSmithInv p A r) r r)
      exact matEq_symm (matEq_trans q1 (matEq_trans (matEq_symm q2) (matEq_trans q3 q4)))
    exact integralRect_congr_matEq p (scaleMat (pPow p e) (localSmithInv p A r) r r) M r r hp
      (wellFormedRect_scaleMat (pPow p e) (localSmithInv p A r) r r) hEq hMInt
  have hA : Γ ⊢[PRAAx] isModLattice p A r e := .andI hAInt (.andI hANz hAInvInt)
  have hLA := toZ_modLen p A r e hp hA
  have hLB := toZ_modLen p B r e hp hB
  have hLenEq : Γ ⊢[PRAAx] modLen p A r e ≐ modLen p B r e := by
    refine eq_of_zt_ofNat (ZT.derive ?_)
    have ea := ZT.toZ_eq hLA
    have eb := ZT.toZ_eq hLB
    have ed := ZT.toZ_eq hDetAEqB
    simp only [ZT.toZ_sub] at ea eb
    linear_combination ea - eb - ed
  exact .andI hA hLenEq

/-! ## Section 1: Module-Lattice Intersection & Relative-Length Calculus -/

/-- Intersection of two `r`-dimensional `p`-local module-lattices, computed via Smith kernel. -/
def interModLattice (p A B r : PTm n) : PTm n :=
  latticeInterBasis p A B r

ipra_subst interModLattice [subst_latticeInterBasis]

theorem interModLattice_rect_universal (p A B V k r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAInt : Γ ⊢[PRAAx] integralRect p A r r) (hANz : Γ ⊢[PRAAx] nonzero (determinant A r))
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r))
    (hVA : Γ ⊢[PRAAx] integralRect p (matMul V (localSmithInv p A r) k r r) k r)
    (hVB : Γ ⊢[PRAAx] integralRect p (matMul V (localSmithInv p B r) k r r) k r) :
    let W := interModLattice p A B r
    Γ ⊢[PRAAx] integralRect p (matMul V (localSmithInv p W r) k r r) k r := by
  intro W
  let C1 := matMul V (localSmithInv p A r) k r r
  let C2 := matMul V (localSmithInv p B r) k r r
  have hVFacA : Γ ⊢[PRAAx] matEq (matMul C1 A k r r) V k r := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc V (localSmithInv p A r) A k r r r
    have q2 := matMul_congr_right V k r r (localSmithInv_mul_left p A r hp hAInt hANz)
    exact matEq_trans q1 (matEq_trans q2 (matMul_id_right V k r))
  have hVFacB : Γ ⊢[PRAAx] matEq (matMul C2 B k r r) V k r := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc V (localSmithInv p B r) B k r r r
    have q2 := matMul_congr_right V k r r (localSmithInv_mul_left p B r hp hBInt hBNz)
    exact matEq_trans q1 (matEq_trans q2 (matMul_id_right V k r))
  have hC1C2 : Γ ⊢[PRAAx] matEq (matMul C1 A k r r) (matMul C2 B k r r) k r :=
    matEq_trans hVFacA (matEq_symm hVFacB)
  have hUniv := latticeInter_universal p A B C1 C2 k r hp hANz hBNz hVA hVB hC1C2
  let F := latticeInterFactor p A B C1 C2 k r
  have hFInt := hUniv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hC1AFW := hUniv.andE₂.andE₂.andE₂.andE₂.andE₂
  have hNoether := latticeInter_val_add_sum_eq p A B r hp hANz hBNz
  have hWNz := hNoether.andE₁
  have hWSub := latticeInter_integral_and_subadd p A B r hp hAInt hBInt hANz hBNz
  have hWInt := hWSub.andE₁
  have hVWinv : Γ ⊢[PRAAx] matEq (matMul V (localSmithInv p W r) k r r) F k r := by
    have q1 := matMul_congr_left (localSmithInv p W r) k r r (matEq_trans (matEq_symm hVFacA) hC1AFW)
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc F W (localSmithInv p W r) k r r r
    have q3 := matMul_congr_right F k r r (localSmithInv_mul_right p W r hp hWInt hWNz)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matMul_id_right F k r)))
  exact integralRect_congr_matEq p _ F k r hp (wellFormedRect_matMul V _ k r r) hVWinv hFInt

theorem isModLattice_interModLattice (p A B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    let W := interModLattice p A B r
    Γ ⊢[PRAAx] isModLattice p W r e ⋏ subModLattice p W A r ⋏ subModLattice p W B r := by
  intro W
  have hBase := latticeInter_integral_and_subadd p A B r hp hA.andE₁ hB.andE₁ hA.andE₂.andE₁ hB.andE₂.andE₁
  have hWInt := hBase.andE₁
  have hWRA := hBase.andE₂.andE₁
  have hWRB := hBase.andE₂.andE₂.andE₁
  have hWNz := hBase.andE₂.andE₂.andE₂.andE₁
  have hInvA := matEq_ratSmithInv_localSmithInv p A r hp hA.andE₁ hA.andE₂.andE₁
  have hInvB := matEq_ratSmithInv_localSmithInv p B r hp hB.andE₁ hB.andE₂.andE₁
  have hSubA : Γ ⊢[PRAAx] subModLattice p W A r :=
    integralRect_congr_matEq p (matMul W (localSmithInv p A r) r r r)
      (matMul W (ratSmithInv p A r) r r r) r r hp (wellFormedRect_matMul _ _ r r r)
      (matMul_congr_right W r r r (matEq_symm hInvA)) hWRA
  have hSubB : Γ ⊢[PRAAx] subModLattice p W B r :=
    integralRect_congr_matEq p (matMul W (localSmithInv p B r) r r r)
      (matMul W (ratSmithInv p B r) r r r) r r hp (wellFormedRect_matMul _ _ r r r)
      (matMul_congr_right W r r r (matEq_symm hInvB)) hWRB
  let P := scaleMat (pPow p e) (identityMat r) r r
  have hPA : Γ ⊢[PRAAx] integralRect p (matMul P (localSmithInv p A r) r r r) r r :=
    subModLattice_of_scale_id hp hA
  have hPB : Γ ⊢[PRAAx] integralRect p (matMul P (localSmithInv p B r) r r r) r r :=
    subModLattice_of_scale_id hp hB
  have hPW := interModLattice_rect_universal p A B P r r hp hA.andE₁ hA.andE₂.andE₁
    hB.andE₁ hB.andE₂.andE₁ hPA hPB
  have hWInvEq : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p W r) r r)
      (matMul P (localSmithInv p W r) r r r) r r :=
    matEq_symm (matEq_trans (scaleMat_mul_right (pPow p e) (identityMat r) (localSmithInv p W r) r r r)
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_left (localSmithInv p W r) r r)))
  have hWInvInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e) (localSmithInv p W r) r r) r r :=
    integralRect_congr_matEq p _ _ r r hp (wellFormedRect_scaleMat _ _ r r) hWInvEq hPW
  exact .andI (.andI hWInt (.andI hWNz hWInvInt)) (.andI hSubA hSubB)

theorem interModLattice_universal (p A B C r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAInt : Γ ⊢[PRAAx] integralRect p A r r) (hANz : Γ ⊢[PRAAx] nonzero (determinant A r))
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r))
    (hCA : Γ ⊢[PRAAx] subModLattice p C A r) (hCB : Γ ⊢[PRAAx] subModLattice p C B r) :
    Γ ⊢[PRAAx] subModLattice p C (interModLattice p A B r) r :=
  interModLattice_rect_universal p A B C r r hp hAInt hANz hBInt hBNz hCA hCB

/-- **Noether's Second Isomorphism Theorem** for module lengths:
`len(A ∩ B) + len(A + B) = len(A) + len(B)`. -/
theorem modLen_inter_add_sum (p A B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] modLen p (interModLattice p A B r) r e + modLen p (sumModLattice p A B r) r e ≐
      modLen p A r e + modLen p B r e := by
  let W := interModLattice p A B r
  let SumL := sumModLattice p A B r
  have hW := (isModLattice_interModLattice p A B r e hp hA hB).andE₁
  have hSum := isModLattice_sumModLattice p A B r e hp hA hB.andE₁
  have hNoether := latticeInter_val_add_sum_eq p A B r hp hA.andE₂.andE₁ hB.andE₂.andE₁
  let S := vcatMat A B r r r
  have hSDet := rowBasis_det_val p S (r + r) r hp (ipra_le_add_right r r) hNoether.andE₂.andE₁
  have hLW := toZ_modLen p W r e hp hW
  have hLSum := toZ_modLen p SumL r e hp hSum
  have hLA := toZ_modLen p A r e hp hA
  have hLB := toZ_modLen p B r e hp hB
  refine eq_of_zt_ofNat (ZT.derive ?_)
  have eW := ZT.toZ_eq hLW
  have eSum := ZT.toZ_eq hLSum
  have eA := ZT.toZ_eq hLA
  have eB := ZT.toZ_eq hLB
  have eN := ZT.toZ_eq hNoether.andE₂.andE₂
  have eSD := ZT.toZ_eq hSDet.andE₂
  dsimp only [W, SumL, S, interModLattice, sumModLattice] at eW eSum eN eSD ⊢
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat, Q.mk_add, map_add] at eW eSum eA eB eN ⊢
  linear_combination eW + eSum - eA - eB - eN - eSD

/-- Relative length `len(A / (A ∩ B)) = len(A) ∸ len(A ∩ B)` in `(ℤ_(p)/p^e)^r`. -/
def relLen (p A B r e : PTm n) : PTm n :=
  PTm.monus (modLen p A r e) (modLen p (interModLattice p A B r) r e)

ipra_subst relLen [PTm.subst_monus, subst_modLen, subst_interModLattice]

theorem relLen_add_inter (p A B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] relLen p A B r e + modLen p (interModLattice p A B r) r e ≐ modLen p A r e := by
  have hInter := isModLattice_interModLattice p A B r e hp hA hB
  have hLe := modLen_le_of_subModLattice p _ A r e hp hInter.andE₁ hA hInter.andE₂.andE₁
  exact (add_comm (relLen p A B r e) _).eqTrans (eq_add_of_le hLe).eqSymm

theorem relLen_eq_sum_sub (p A B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] relLen p A B r e + modLen p B r e ≐ modLen p (sumModLattice p A B r) r e := by
  have h1 := relLen_add_inter p A B r e hp hA hB
  have h2 := modLen_inter_add_sum p A B r e hp hA hB
  refine eq_of_zt_ofNat (ZT.derive ?_)
  have e1 := natEq h1
  have e2 := natEq h2
  simp only [ZT.toZ_ofNat, ZT.toZ_add, Q.mk_add, map_add] at e1 e2 ⊢
  linear_combination e1 - e2

theorem relLen_eq_sub_of_sub (p A B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p B A r) :
    Γ ⊢[PRAAx] relLen p A B r e + modLen p B r e ≐ modLen p A r e := by
  have hInter := isModLattice_interModLattice p A B r e hp hA hB
  have hW := hInter.andE₁
  have hWB := hInter.andE₂.andE₂
  have hBW : Γ ⊢[PRAAx] subModLattice p B (interModLattice p A B r) r :=
    interModLattice_universal p A B B r hp hA.andE₁ hA.andE₂.andE₁ hB.andE₁ hB.andE₂.andE₁
      hsub (subModLattice_refl hp hB.andE₁ hB.andE₂.andE₁)
  have hL1 := modLen_le_of_subModLattice p _ B r e hp hW hB hWB
  have hL2 := modLen_le_of_subModLattice p B _ r e hp hB hW hBW
  have hLen := le_antisymm hL1 hL2
  have hAdd := relLen_add_inter p A B r e hp hA hB
  exact (congrAdd (.eqRefl _) hLen.eqSymm).eqTrans hAdd

theorem relLen_eq_zero_of_sub {p A B r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p A B r) :
    Γ ⊢[PRAAx] relLen p A B r e ≐ zero := by
  have hInter := isModLattice_interModLattice p A B r e hp hA hB
  have hW := hInter.andE₁
  have hWA := hInter.andE₂.andE₁
  have hAW : Γ ⊢[PRAAx] subModLattice p A (interModLattice p A B r) r :=
    interModLattice_universal p A B A r hp hA.andE₁ hA.andE₂.andE₁ hB.andE₁ hB.andE₂.andE₁
      (subModLattice_refl hp hA.andE₁ hA.andE₂.andE₁) hsub
  have hL1 := modLen_le_of_subModLattice p _ A r e hp hW hA hWA
  have hL2 := modLen_le_of_subModLattice p A _ r e hp hA hW hAW
  have hLen := le_antisymm hL1 hL2
  have hAdd := relLen_add_inter p A B r e hp hA hB
  refine eq_of_zt_ofNat (ZT.derive ?_)
  have eAdd := natEq hAdd
  have eLen := natEq hLen
  simp only [ZT.toZ_ofNat, Q.mk_add, Q.mk_zero, map_add, map_zero] at eAdd eLen ⊢
  linear_combination eAdd - eLen

theorem subModLattice_of_relLen_eq_zero {p A B r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hz : Γ ⊢[PRAAx] relLen p A B r e ≐ zero) :
    Γ ⊢[PRAAx] subModLattice p A B r := by
  have hW := isModLattice_interModLattice p A B r e hp hA hB
  have hEq : Γ ⊢[PRAAx] modLen p (interModLattice p A B r) r e ≐ modLen p A r e :=
    (zero_add _).eqSymm.eqTrans ((congrAdd hz.eqSymm (.eqRefl _)).eqTrans (relLen_add_inter p A B r e hp hA hB))
  have hAW := subModLattice_rev_of_modLen_eq hp hW.andE₁ hA hW.andE₂.andE₁ hEq
  exact subModLattice_trans hp hW.andE₁.andE₁ hW.andE₁.andE₂.andE₁ hAW hW.andE₂.andE₂

theorem relLen_mono {p A₁ A₂ B₁ B₂ r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA₁ : Γ ⊢[PRAAx] isModLattice p A₁ r e) (hA₂ : Γ ⊢[PRAAx] isModLattice p A₂ r e)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r e)
    (hA : Γ ⊢[PRAAx] subModLattice p A₁ A₂ r) (hB : Γ ⊢[PRAAx] subModLattice p B₂ B₁ r) :
    Γ ⊢[PRAAx] le (relLen p A₁ B₁ r e) (relLen p A₂ B₂ r e) := by
  have hStepA : Γ ⊢[PRAAx] le (relLen p A₁ B₁ r e) (relLen p A₂ B₁ r e) := by
    let S₁ := sumModLattice p A₁ B₁ r
    let S₂ := sumModLattice p A₂ B₁ r
    have hS₁ := isModLattice_sumModLattice p A₁ B₁ r e hp hA₁ hB₁.andE₁
    have hS₂ := isModLattice_sumModLattice p A₂ B₁ r e hp hA₂ hB₁.andE₁
    have hSub₁₂ : Γ ⊢[PRAAx] subModLattice p S₁ S₂ r :=
      sumModLattice_universal p A₁ B₁ S₂ r hp hS₂.andE₁ hS₂.andE₂.andE₁
        (subModLattice_trans hp hA₂.andE₁ hA₂.andE₂.andE₁ hA
          (subModLattice_sum_left p A₂ B₁ r e hp hA₂ hB₁.andE₁))
        (subModLattice_sum_right p A₂ B₁ r e hp hA₂ hB₁.andE₁)
    have hLenS := modLen_le_of_subModLattice p S₁ S₂ r e hp hS₁ hS₂ hSub₁₂
    have hLeAdd := le_congr (relLen_eq_sum_sub p A₁ B₁ r e hp hA₁ hB₁).eqSymm
      (relLen_eq_sum_sub p A₂ B₁ r e hp hA₂ hB₁).eqSymm hLenS
    exact ipra_le_of_add_le_add_right hLeAdd
  have hStepB : Γ ⊢[PRAAx] le (relLen p A₂ B₁ r e) (relLen p A₂ B₂ r e) := by
    let W₁ := interModLattice p A₂ B₁ r
    let W₂ := interModLattice p A₂ B₂ r
    have hW₁ := isModLattice_interModLattice p A₂ B₁ r e hp hA₂ hB₁
    have hW₂ := isModLattice_interModLattice p A₂ B₂ r e hp hA₂ hB₂
    have hSub₂₁ : Γ ⊢[PRAAx] subModLattice p W₂ W₁ r :=
      interModLattice_universal p A₂ B₁ W₂ r hp hA₂.andE₁ hA₂.andE₂.andE₁ hB₁.andE₁ hB₁.andE₂.andE₁
        hW₂.andE₂.andE₁ (subModLattice_trans hp hB₂.andE₁ hB₂.andE₂.andE₁ hW₂.andE₂.andE₂ hB)
    have hLenW := modLen_le_of_subModLattice p W₂ W₁ r e hp hW₂.andE₁ hW₁.andE₁ hSub₂₁
    have e1 := relLen_add_inter p A₂ B₁ r e hp hA₂ hB₁
    have e2 := relLen_add_inter p A₂ B₂ r e hp hA₂ hB₂
    have hLeAdd := le_congr (.eqRefl _) (e1.eqTrans e2.eqSymm)
      (add_le_add_left (relLen p A₂ B₁ r e) hLenW)
    exact ipra_le_of_add_le_add_right hLeAdd
  exact le_trans hStepA hStepB

theorem relLen_trans (p A B C r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hC : Γ ⊢[PRAAx] isModLattice p C r e) :
    Γ ⊢[PRAAx] le (relLen p A C r e) (relLen p A B r e + relLen p B C r e) := by
  let S_AC := sumModLattice p A C r
  let S_BC := sumModLattice p B C r
  let S_ABC := sumModLattice p A S_BC r
  have hSAC := isModLattice_sumModLattice p A C r e hp hA hC.andE₁
  have hSBC := isModLattice_sumModLattice p B C r e hp hB hC.andE₁
  have hSABC := isModLattice_sumModLattice p A S_BC r e hp hA hSBC.andE₁
  have hSub : Γ ⊢[PRAAx] subModLattice p S_AC S_ABC r :=
    sumModLattice_universal p A C S_ABC r hp hSABC.andE₁ hSABC.andE₂.andE₁
      (subModLattice_sum_left p A S_BC r e hp hA hSBC.andE₁)
      (subModLattice_trans hp hSBC.andE₁ hSBC.andE₂.andE₁
        (subModLattice_sum_right p B C r e hp hB hC.andE₁)
        (subModLattice_sum_right p A S_BC r e hp hA hSBC.andE₁))
  have hLenS := modLen_le_of_subModLattice p S_AC S_ABC r e hp hSAC hSABC hSub
  have hMono : Γ ⊢[PRAAx] le (relLen p A S_BC r e) (relLen p A B r e) :=
    relLen_mono hp hA hA hSBC hB (subModLattice_refl hp hA.andE₁ hA.andE₂.andE₁)
      (subModLattice_sum_left p B C r e hp hB hC.andE₁)
  have eAC := relLen_eq_sum_sub p A C r e hp hA hC
  have eBC := relLen_eq_sum_sub p B C r e hp hB hC
  have eABC := relLen_eq_sum_sub p A S_BC r e hp hA hSBC
  have hStep1 : Γ ⊢[PRAAx] le (relLen p A C r e + modLen p C r e)
      (relLen p A S_BC r e + modLen p S_BC r e) :=
    le_congr eAC.eqSymm eABC.eqSymm hLenS
  have hStep2 : Γ ⊢[PRAAx] le (relLen p A S_BC r e + modLen p S_BC r e)
      ((relLen p A B r e + relLen p B C r e) + modLen p C r e) :=
    le_congr (.eqRefl _) (add_assoc (relLen p A B r e) (relLen p B C r e) (modLen p C r e)).eqSymm
      (add_le_add₂ hMono (le_of_eq_ipra eBC.eqSymm))
  exact ipra_le_of_add_le_add_right (le_trans hStep1 hStep2)

theorem relLen_inter_le (p A B₁ B₂ r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e)
    (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r e) :
    Γ ⊢[PRAAx] le (relLen p A (interModLattice p B₁ B₂ r) r e)
      (relLen p A B₁ r e + relLen p A B₂ r e) := by
  let W₁ := interModLattice p A B₁ r
  let B₁₂ := interModLattice p B₁ B₂ r
  let W₁₂ := interModLattice p A B₁₂ r
  let W := interModLattice p W₁ B₂ r
  have hW₁ := isModLattice_interModLattice p A B₁ r e hp hA hB₁
  have hB₁₂ := isModLattice_interModLattice p B₁ B₂ r e hp hB₁ hB₂
  have hW₁₂ := isModLattice_interModLattice p A B₁₂ r e hp hA hB₁₂.andE₁
  have hW := isModLattice_interModLattice p W₁ B₂ r e hp hW₁.andE₁ hB₂
  have hSubW : Γ ⊢[PRAAx] subModLattice p W W₁₂ r := by
    have hWA := subModLattice_trans hp hW₁.andE₁.andE₁ hW₁.andE₁.andE₂.andE₁
      hW.andE₂.andE₁ hW₁.andE₂.andE₁
    have hWB₁ := subModLattice_trans hp hW₁.andE₁.andE₁ hW₁.andE₁.andE₂.andE₁
      hW.andE₂.andE₁ hW₁.andE₂.andE₂
    have hWB₁₂ := interModLattice_universal p B₁ B₂ W r hp hB₁.andE₁ hB₁.andE₂.andE₁
      hB₂.andE₁ hB₂.andE₂.andE₁ hWB₁ hW.andE₂.andE₂
    exact interModLattice_universal p A B₁₂ W r hp hA.andE₁ hA.andE₂.andE₁
      hB₁₂.andE₁.andE₁ hB₁₂.andE₁.andE₂.andE₁ hWA hWB₁₂
  have hLenW := modLen_le_of_subModLattice p W W₁₂ r e hp hW.andE₁ hW₁₂.andE₁ hSubW
  have hMono : Γ ⊢[PRAAx] le (relLen p W₁ B₂ r e) (relLen p A B₂ r e) :=
    relLen_mono hp hW₁.andE₁ hA hB₂ hB₂ hW₁.andE₂.andE₁
      (subModLattice_refl hp hB₂.andE₁ hB₂.andE₂.andE₁)
  have e1 := relLen_add_inter p A B₁ r e hp hA hB₁
  have e2 := relLen_add_inter p W₁ B₂ r e hp hW₁.andE₁ hB₂
  have e12 := relLen_add_inter p A B₁₂ r e hp hA hB₁₂.andE₁
  have hEqL : Γ ⊢[PRAAx] relLen p A B₁₂ r e + modLen p W₁₂ r e ≐
      relLen p A B₁ r e + (relLen p W₁ B₂ r e + modLen p W r e) :=
    e12.eqTrans (e1.eqSymm.eqTrans (congrAdd (.eqRefl _) e2.eqSymm))
  have hStepR : Γ ⊢[PRAAx] le (relLen p A B₁ r e + (relLen p W₁ B₂ r e + modLen p W r e))
      ((relLen p A B₁ r e + relLen p A B₂ r e) + modLen p W₁₂ r e) :=
    le_congr (.eqRefl _)
      (add_assoc (relLen p A B₁ r e) (relLen p A B₂ r e) (modLen p W₁₂ r e)).eqSymm
      (add_le_add_left (relLen p A B₁ r e) (add_le_add₂ hMono hLenW))
  exact ipra_le_of_add_le_add_right (le_congr hEqL.eqSymm (.eqRefl _) hStepR)

private def interModBase : PTm 1 :=
  identityMat (sndT (sndT (var 0)))

private def interModStep : PTm 3 :=
  interModLattice (fstT (var 2)) (var 1) (entry (fstT (sndT (var 2))) (var 0))
    (sndT (sndT (var 2)))

private def interModF : PR 2 := rec2 interModBase interModStep

/-- Bounded `k`-fold intersection of `r`-dimensional `p`-local module-lattices `entry seqMat j`
for `j < k` (base case `identityMat r`). -/
def interModLatticeSeq (p seqMat k r : PTm n) : PTm n :=
  ap2 interModF k (pairT p (pairT seqMat r))

ipra_subst interModLatticeSeq [subst_ap2, subst_pairT]

theorem interModLatticeSeq_zero (p seqMat r : PTm n) :
    Γ ⊢[PRAAx] interModLatticeSeq p seqMat zero r ≐ identityMat r := by
  have e := rec2_zero (Γ := Γ) interModBase interModStep (pairT p (pairT seqMat r))
  simp only [interModBase, subst_identityMat, subst_sndT, Syn.subst_var] at e
  have hr : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT seqMat r))) ≐ r :=
    (congrSnd (snd_pair p (pairT seqMat r))).eqTrans (snd_pair seqMat r)
  exact e.eqTrans (by ipra_congr (identityMat (var 0) : PTm 1) with [hr] using [subst_identityMat])

theorem interModLatticeSeq_succ (p seqMat j r : PTm n) :
    Γ ⊢[PRAAx] interModLatticeSeq p seqMat (succ j) r ≐
      interModLattice p (interModLatticeSeq p seqMat j r) (entry seqMat j) r := by
  have e := rec2_succ (Γ := Γ) interModBase interModStep j (pairT p (pairT seqMat r))
  simp only [interModStep, subst_interModLattice, subst_fstT, subst_sndT, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e
  change Γ ⊢[PRAAx] interModLatticeSeq p seqMat (succ j) r ≐
      interModLattice (fstT (pairT p (pairT seqMat r))) (interModLatticeSeq p seqMat j r)
        (entry (fstT (sndT (pairT p (pairT seqMat r)))) j)
        (sndT (sndT (pairT p (pairT seqMat r)))) at e
  have hp : Γ ⊢[PRAAx] fstT (pairT p (pairT seqMat r)) ≐ p := fst_pair _ _
  have hS : Γ ⊢[PRAAx] fstT (sndT (pairT p (pairT seqMat r))) ≐ seqMat :=
    (congrFst (snd_pair p (pairT seqMat r))).eqTrans (fst_pair seqMat r)
  have hr : Γ ⊢[PRAAx] sndT (sndT (pairT p (pairT seqMat r))) ≐ r :=
    (congrSnd (snd_pair p (pairT seqMat r))).eqTrans (snd_pair seqMat r)
  have hs : Γ ⊢[PRAAx] entry (fstT (sndT (pairT p (pairT seqMat r)))) j ≐ entry seqMat j := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [hS, .eqRefl j] using [subst_entry]
  exact e.eqTrans (by
    ipra_congr (interModLattice (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [hp, .eqRefl (interModLatticeSeq p seqMat j r), hs, hr] using [subst_interModLattice])

private def relLenSeqBody : PTm 2 :=
  let param := var 1
  let j := var 0
  let p := fstT (fstT param)
  let seqMat := sndT (fstT param)
  let A := fstT (sndT param)
  let r := fstT (sndT (sndT param))
  let e := sndT (sndT (sndT param))
  relLen p A (entry seqMat j) r e

private theorem relLenSeqBody_at (p seqMat A r e j : PTm n) :
    Γ ⊢[PRAAx] inst2 relLenSeqBody j (pairT (pairT p seqMat) (pairT A (pairT r e))) ≐
      relLen p A (entry seqMat j) r e := by
  have hsub : inst2 relLenSeqBody j (pairT (pairT p seqMat) (pairT A (pairT r e))) =
      relLen (fstT (fstT (pairT (pairT p seqMat) (pairT A (pairT r e)))))
        (fstT (sndT (pairT (pairT p seqMat) (pairT A (pairT r e)))))
        (entry (sndT (fstT (pairT (pairT p seqMat) (pairT A (pairT r e))))) j)
        (fstT (sndT (sndT (pairT (pairT p seqMat) (pairT A (pairT r e))))))
        (sndT (sndT (sndT (pairT (pairT p seqMat) (pairT A (pairT r e)))))) := by
    simp only [relLenSeqBody, inst2, subst_relLen, subst_entry, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsub]
  let q := pairT (pairT p seqMat) (pairT A (pairT r e))
  have hp : Γ ⊢[PRAAx] fstT (fstT q) ≐ p :=
    (congrFst (fst_pair (pairT p seqMat) (pairT A (pairT r e)))).eqTrans (fst_pair p seqMat)
  have hS : Γ ⊢[PRAAx] sndT (fstT q) ≐ seqMat :=
    (congrSnd (fst_pair (pairT p seqMat) (pairT A (pairT r e)))).eqTrans (snd_pair p seqMat)
  have hA : Γ ⊢[PRAAx] fstT (sndT q) ≐ A :=
    (congrFst (snd_pair (pairT p seqMat) (pairT A (pairT r e)))).eqTrans (fst_pair A (pairT r e))
  have hr : Γ ⊢[PRAAx] fstT (sndT (sndT q)) ≐ r :=
    (congrFst (congrSnd (snd_pair (pairT p seqMat) (pairT A (pairT r e))))).eqTrans
      ((congrFst (snd_pair A (pairT r e))).eqTrans (fst_pair r e))
  have he : Γ ⊢[PRAAx] sndT (sndT (sndT q)) ≐ e :=
    (congrSnd (congrSnd (snd_pair (pairT p seqMat) (pairT A (pairT r e))))).eqTrans
      ((congrSnd (snd_pair A (pairT r e))).eqTrans (snd_pair r e))
  have hE : Γ ⊢[PRAAx] entry (sndT (fstT q)) j ≐ entry seqMat j := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [hS, .eqRefl j] using [subst_entry]
  ipra_congr (relLen (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, hA, hE, hr, he] using [subst_relLen]

private theorem isModLattice_interModLatticeSeq_prefix (p seqMat A k t r e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t k)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      isModLattice (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift r) (Syn.shift e))) :
    Γ ⊢[PRAAx] isModLattice p (interModLatticeSeq p seqMat t r) r e ⋏
      le (relLen p A (interModLatticeSeq p seqMat t r) r e)
        (ap2 (sumF relLenSeqBody) t (pairT (pairT p seqMat) (pairT A (pairT r e)))) := by
  let p₁ := Syn.shift p; let S₁ := Syn.shift seqMat; let A₁ := Syn.shift A
  let k₁ := Syn.shift k; let r₁ := Syn.shift r; let e₁ := Syn.shift e
  let W₁ (x : PTm (n + 1)) := interModLatticeSeq p₁ S₁ x r₁
  let param₁ := pairT (pairT p₁ S₁) (pairT A₁ (pairT r₁ e₁))
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) k₁)
      (.and (isModLatticeB p₁ (W₁ (var 0)) r₁ e₁)
        (BFm.le (relLen p₁ A₁ (W₁ (var 0)) r₁ e₁) (ap2 (sumF relLenSeqBody) (var 0) param₁)))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) k₁ ⟶
      isModLattice p₁ (W₁ (var 0)) r₁ e₁ ⋏
      le (relLen p₁ A₁ (W₁ (var 0)) r₁ e₁) (ap2 (sumF relLenSeqBody) (var 0) param₁)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      have hp0 : (le zero k :: Γ) ⊢[PRAAx] prime p := hp.wk
      have hA0 : (le zero k :: Γ) ⊢[PRAAx] isModLattice p A r e := hA.wk
      have h0 := interModLatticeSeq_zero (Γ := le zero k :: Γ) p seqMat r
      have hId := isModLattice_id (Γ := le zero k :: Γ) p r e hp0
      have hW0 : (le zero k :: Γ) ⊢[PRAAx] isModLattice p (interModLatticeSeq p seqMat zero r) r e := by
        ipra_eqSubsts (isModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
          with [.eqRefl p, h0.eqSymm, .eqRefl r, .eqRefl e] from hId using [subst_isModLattice]
      have hRel0 : (le zero k :: Γ) ⊢[PRAAx] relLen p A (interModLatticeSeq p seqMat zero r) r e ≐ zero :=
        relLen_eq_zero_of_sub hp0 hA0 hW0
          (subModLattice_congr_matEq hp0 hId.andE₁ hId.andE₂.andE₁ hW0.andE₁ hW0.andE₂.andE₁
            (matEq_refl A r r) (matEq_of_eq h0.eqSymm) (subModLattice_to_id hp0 hA0.andE₁))
      have hSum0 := sum_zero (Γ := le zero k :: Γ) relLenSeqBody
        (pairT (pairT p seqMat) (pairT A (pairT r e)))
      have hLe0 := le_congr hRel0.eqSymm hSum0.eqSymm (le_refl zero)
      simpa only [invFm, W₁, param₁, p₁, S₁, A₁, k₁, r₁, e₁, Fm.subst_imp, Fm.subst_and, subst_le,
        subst_isModLattice, subst_interModLatticeSeq, subst_relLen, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using Prf.andI hW0 hLe0
    · refine .impI ?_
      let Δ := le (succ (var 0)) k₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) k₁ := Prf.hyp0
      have hih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hA₁ : Δ ⊢[PRAAx] isModLattice p₁ A₁ r₁ e₁ := by
        simpa only [Δ, p₁, A₁, r₁, e₁, Fm.shift, List.map_map, Function.comp_apply, subst_isModLattice,
          Syn.shift] using hA.shift.wk.wk
      have hAll₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₁) ⟶
          isModLattice (Syn.shift p₁) (entry (Syn.shift S₁) (var 0)) (Syn.shift r₁) (Syn.shift e₁)) := by
        simpa only [Δ, p₁, S₁, k₁, r₁, e₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_isModLattice, subst_entry, Syn.subst_var,
          Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAll.shift.wk.wk
      have hAi : Δ ⊢[PRAAx] isModLattice p₁ (entry S₁ (var 0)) r₁ e₁ := by
        have eInst : Δ ⊢[PRAAx] lt (var 0) k₁ ⟶ isModLattice p₁ (entry S₁ (var 0)) r₁ e₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_isModLattice, subst_entry,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAll₁.allE (var 0)
        exact Prf.impE eInst hlt
      have hInter := isModLattice_interModLattice p₁ (W₁ (var 0)) (entry S₁ (var 0)) r₁ e₁
        hp₁ hih.andE₁ hAi
      have hSucc := interModLatticeSeq_succ (Γ := Δ) p₁ S₁ (var 0) r₁
      have hWSucc : Δ ⊢[PRAAx] isModLattice p₁ (W₁ (succ (var 0))) r₁ e₁ := by
        ipra_eqSubsts (isModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
          with [.eqRefl p₁, hSucc.eqSymm, .eqRefl r₁, .eqRefl e₁] from hInter.andE₁
          using [subst_isModLattice]
      have hRLInter := relLen_inter_le p₁ A₁ (W₁ (var 0)) (entry S₁ (var 0)) r₁ e₁
        hp₁ hA₁ hih.andE₁ hAi
      have hRLSucc : Δ ⊢[PRAAx] le (relLen p₁ A₁ (W₁ (succ (var 0))) r₁ e₁)
          (relLen p₁ A₁ (W₁ (var 0)) r₁ e₁ + relLen p₁ A₁ (entry S₁ (var 0)) r₁ e₁) := by
        refine le_congr ?_ (.eqRefl _) hRLInter
        ipra_congr (relLen (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl p₁, .eqRefl A₁, hSucc.eqSymm, .eqRefl r₁, .eqRefl e₁] using [subst_relLen]
      have hSumStep : Δ ⊢[PRAAx]
          ap2 (sumF relLenSeqBody) (var 0) param₁ + relLen p₁ A₁ (entry S₁ (var 0)) r₁ e₁ ≐
            ap2 (sumF relLenSeqBody) (succ (var 0)) param₁ :=
        (congrAdd (.eqRefl _) (relLenSeqBody_at p₁ S₁ A₁ r₁ e₁ (var 0)).eqSymm).eqTrans
          (sum_succ' relLenSeqBody (var 0) param₁).eqSymm
      have hLeSucc : Δ ⊢[PRAAx] le (relLen p₁ A₁ (W₁ (succ (var 0))) r₁ e₁)
          (ap2 (sumF relLenSeqBody) (succ (var 0)) param₁) :=
        le_trans hRLSucc (le_congr (.eqRefl _) hSumStep
          (LeanProofs.IPRA.add_le_add₂ hih.andE₂ (le_refl _)))
      simpa only [invFm, W₁, param₁, p₁, S₁, A₁, k₁, r₁, e₁, Fm.subst_imp, Fm.subst_and, subst_le,
        subst_isModLattice, subst_interModLatticeSeq, subst_relLen, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ] using Prf.andI hWSucc hLeSucc
  have hi : Γ ⊢[PRAAx] le t k ⟶
      isModLattice p (interModLatticeSeq p seqMat t r) r e ⋏
      le (relLen p A (interModLatticeSeq p seqMat t r) r e)
        (ap2 (sumF relLenSeqBody) t (pairT (pairT p seqMat) (pairT A (pairT r e)))) := by
    simpa only [invFm, W₁, param₁, p₁, S₁, A₁, k₁, r₁, e₁, Fm.subst_imp, Fm.subst_and, subst_le,
      subst_isModLattice, subst_interModLatticeSeq, subst_relLen, subst_ap2, subst_pairT,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE t
  exact Prf.impE hi ht

theorem isModLattice_interModLatticeSeq (p seqMat k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      isModLattice (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift r) (Syn.shift e))) :
    Γ ⊢[PRAAx] isModLattice p (interModLatticeSeq p seqMat k r) r e :=
  (isModLattice_interModLatticeSeq_prefix p seqMat (identityMat r) k k r e hp (le_refl k)
    (isModLattice_id p r e hp) hAll).andE₁

theorem relLen_interSeq_le (p seqMat A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      isModLattice (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift r) (Syn.shift e))) :
    Γ ⊢[PRAAx] le (relLen p A (interModLatticeSeq p seqMat k r) r e)
      (ap2 (sumF relLenSeqBody) k (pairT (pairT p seqMat) (pairT A (pairT r e)))) :=
  (isModLattice_interModLatticeSeq_prefix p seqMat A k k r e hp (le_refl k) hA hAll).andE₂

theorem subModLattice_interModLatticeSeq_at (p seqMat k j r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j k)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      isModLattice (Syn.shift p) (entry (Syn.shift seqMat) (var 0)) (Syn.shift r) (Syn.shift e))) :
    Γ ⊢[PRAAx] subModLattice p (interModLatticeSeq p seqMat k r) (entry seqMat j) r := by
  let p₁ := Syn.shift p; let S₁ := Syn.shift seqMat; let k₁ := Syn.shift k
  let j₁ := Syn.shift j; let r₁ := Syn.shift r; let e₁ := Syn.shift e
  let invB : BFm (n + 1) :=
    .imp (.and (BFm.le (var 0) k₁) (BFm.lt j₁ (var 0)))
      (integralRectB p₁ (matMul (interModLatticeSeq p₁ S₁ (var 0) r₁)
        (localSmithInv p₁ (entry S₁ j₁) r₁) r₁ r₁ r₁) r₁ r₁)
  let invFm : Fm PTm (n + 1) :=
    (le (var 0) k₁ ⋏ lt j₁ (var 0)) ⟶
      subModLattice p₁ (interModLatticeSeq p₁ S₁ (var 0) r₁) (entry S₁ j₁) r₁
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · have hbase : ((le zero k ⋏ lt j zero) :: Γ) ⊢[PRAAx]
          subModLattice p (interModLatticeSeq p seqMat zero r) (entry seqMat j) r :=
        .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le j) (Prf.hyp0.andE₂)))
      simpa only [invFm, p₁, S₁, k₁, j₁, r₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_lt,
        subst_subModLattice, subst_interModLatticeSeq, subst_entry, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, PTm.subst_zero] using Prf.impI hbase
    · let Δ := (le (succ (var 0)) k₁ ⋏ lt j₁ (succ (var 0))) :: invFm :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have htk : Δ ⊢[PRAAx] lt (var 0) k₁ := Prf.hyp0.andE₁
      have hj₁ : Δ ⊢[PRAAx] lt j₁ k₁ := by
        simpa only [Δ, j₁, k₁, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
          hj.shift.wk.wk
      have hAll₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k₁) ⟶
          isModLattice (Syn.shift p₁) (entry (Syn.shift S₁) (var 0)) (Syn.shift r₁) (Syn.shift e₁)) := by
        simpa only [Δ, p₁, S₁, k₁, r₁, e₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_isModLattice, subst_entry, Syn.subst_var,
          Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAll.shift.wk.wk
      have hWt := (isModLattice_interModLatticeSeq_prefix p₁ S₁ (identityMat r₁) k₁ (var 0) r₁
        e₁ hp₁ (le_of_lt htk) (isModLattice_id p₁ r₁ e₁ hp₁) hAll₁).andE₁
      have hAt : Δ ⊢[PRAAx] isModLattice p₁ (entry S₁ (var 0)) r₁ e₁ := by
        have eInst : Δ ⊢[PRAAx] lt (var 0) k₁ ⟶ isModLattice p₁ (entry S₁ (var 0)) r₁ e₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_isModLattice, subst_entry,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAll₁.allE (var 0)
        exact Prf.impE eInst htk
      have hAjMod : Δ ⊢[PRAAx] isModLattice p₁ (entry S₁ j₁) r₁ e₁ := by
        have eInst : Δ ⊢[PRAAx] lt j₁ k₁ ⟶ isModLattice p₁ (entry S₁ j₁) r₁ e₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_isModLattice, subst_entry,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAll₁.allE j₁
        exact Prf.impE eInst hj₁
      have hInter := isModLattice_interModLattice p₁ (interModLatticeSeq p₁ S₁ (var 0) r₁)
        (entry S₁ (var 0)) r₁ e₁ hp₁ hWt hAt
      have hSucc := interModLatticeSeq_succ (Γ := Δ) p₁ S₁ (var 0) r₁
      have hstep : Δ ⊢[PRAAx]
          subModLattice p₁ (interModLatticeSeq p₁ S₁ (succ (var 0)) r₁) (entry S₁ j₁) r₁ := by
        refine .orE (Order.lt_succ_cases (Prf.hyp0.andE₂ : Δ ⊢[PRAAx] lt j₁ (succ (var 0)))) ?_ ?_
        · have hPrev := Prf.impE (Prf.hyp1.wk : (lt j₁ (var 0) :: Δ) ⊢[PRAAx] invFm)
            (.andI (le_of_lt htk.wk) Prf.hyp0)
          have hSub : (lt j₁ (var 0) :: Δ) ⊢[PRAAx]
              subModLattice p₁ (interModLattice p₁ (interModLatticeSeq p₁ S₁ (var 0) r₁) (entry S₁ (var 0)) r₁)
                (entry S₁ j₁) r₁ :=
            subModLattice_trans hp₁.wk hWt.wk.andE₁ hWt.wk.andE₂.andE₁ hInter.wk.andE₂.andE₁ hPrev
          exact subModLattice_congr_matEq hp₁.wk hAjMod.wk.andE₁ hAjMod.wk.andE₂.andE₁
            hAjMod.wk.andE₁ hAjMod.wk.andE₂.andE₁ (matEq_of_eq hSucc.wk.eqSymm)
            (matEq_refl (entry S₁ j₁) r₁ r₁) hSub
        · have hAj : ((j₁ ≐ var 0) :: Δ) ⊢[PRAAx] entry S₁ (var 0) ≐ entry S₁ j₁ := by
            ipra_congr (entry (var 0) (var 1) : PTm 2) with [.eqRefl S₁, Prf.hyp0.eqSymm] using [subst_entry]
          have hSub1 : ((j₁ ≐ var 0) :: Δ) ⊢[PRAAx]
              subModLattice p₁ (interModLatticeSeq p₁ S₁ (succ (var 0)) r₁) (entry S₁ (var 0)) r₁ :=
            subModLattice_congr_matEq hp₁.wk hAt.wk.andE₁ hAt.wk.andE₂.andE₁
              hAt.wk.andE₁ hAt.wk.andE₂.andE₁ (matEq_of_eq hSucc.wk.eqSymm)
              (matEq_refl (entry S₁ (var 0)) r₁ r₁) hInter.wk.andE₂.andE₂
          exact subModLattice_congr_matEq hp₁.wk hAt.wk.andE₁ hAt.wk.andE₂.andE₁
            hAjMod.wk.andE₁ hAjMod.wk.andE₂.andE₁
            (matEq_refl (interModLatticeSeq p₁ S₁ (succ (var 0)) r₁) r₁ r₁)
            (matEq_of_eq hAj) hSub1
      simpa only [invFm, p₁, S₁, k₁, j₁, r₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_lt,
        subst_subModLattice, subst_interModLatticeSeq, subst_entry, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, PTm.subst_succ] using Prf.impI hstep
  have hi : Γ ⊢[PRAAx] (le k k ⋏ lt j k) ⟶
      subModLattice p (interModLatticeSeq p seqMat k r) (entry seqMat j) r := by
    simpa only [invFm, p₁, S₁, k₁, j₁, r₁, Fm.subst_imp, Fm.subst_and, subst_le, subst_lt,
      subst_subModLattice, subst_interModLatticeSeq, subst_entry, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE k
  exact Prf.impE hi (.andI (le_refl k) hj)

/-! ### Kernel, Preimage, and Map-Transport Relative Length -/

theorem relLen_ker_eq_im (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] relLen p B (kerLattice p B Φ r m e) r e ≐ modLen p (imLattice p B Φ r m e) m e := by
  let K := kerLattice p B Φ r m e
  let I := imLattice p B Φ r m e
  have hK := isModLattice_kerLattice p B Φ r m e hp hB hΦ
  have hKsub := subModLattice_kerLattice p B Φ r m e hp hB.andE₁ hB.andE₂.andE₁ hΦ
  have e1 := natEq (relLen_eq_sub_of_sub p B K r e hp hB hK hKsub)
  have e2 := natEq (modLen_ker_add_im p B Φ r m e hp hB hΦ)
  refine eq_of_zt_ofNat (ZT.derive ?_)
  simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at e1 e2 ⊢
  linear_combination e1 - e2

/-- Pullback of a `p`-local submodule `T` along an integral linear map `Φ`: vectors in `B` mapped
into `T` modulo `p^e`. -/
def preimageModLattice (p B Φ T r m e : PTm n) : PTm n :=
  kerLattice p B (preimageMap p Φ T r m e) r m e

ipra_subst preimageModLattice [subst_kerLattice, subst_preimageMap]

theorem isModLattice_preimageModLattice (p B Φ T r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hT : Γ ⊢[PRAAx] isModLattice p T m e)
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] isModLattice p (preimageModLattice p B Φ T r m e) r e ⋏
      subModLattice p (preimageModLattice p B Φ T r m e) B r := by
  have hPInt := integralRect_preimageMap p Φ T r m e hp hT hΦ
  have hK := isModLattice_kerLattice p B (preimageMap p Φ T r m e) r m e hp hB hPInt
  exact .andI hK (subModLattice_kerLattice p B _ r m e hp hB.andE₁ hB.andE₂.andE₁ hPInt)

theorem preimageModLattice_maps_into (p B Φ T r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hT : Γ ⊢[PRAAx] isModLattice p T m e)
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul (preimageModLattice p B Φ T r m e) Φ r r m) (localSmithInv p T m) r m m) r m := by
  let K := preimageModLattice p B Φ T r m e
  have hPInt := integralRect_preimageMap p Φ T r m e hp hT hΦ
  have hAnn := kerLattice_annihilates p B (preimageMap p Φ T r m e) r m e hp hB.andE₁ hPInt
  let M := matMul (matMul K Φ r r m) (localSmithInv p T m) r m m
  have hEq : Γ ⊢[PRAAx] matEq M (scaleMat (pInvPow p e) (matMul K (preimageMap p Φ T r m e) r r m) r m) r m := by
    let Pmap := scaleMat (pPow p e) (localSmithInv p T m) m m
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc K Φ Pmap r r m m)
    have s2 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pPow p e) (matMul K Φ r r m) (localSmithInv p T m) r m m
    have s3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e)) (matEq_trans s1 s2)
    have s4 : Γ ⊢[PRAAx] _ := scaleMat_pInvPow_pPow p e M r m hp
    exact matEq_symm (matEq_trans s3 s4)
  exact integralRect_congr_matEq p M _ r m hp (wellFormedRect_matMul _ _ r m m) hEq hAnn

theorem preimageModLattice_universal (p B C Φ T k r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hT : Γ ⊢[PRAAx] isModLattice p T m e)
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m)
    (hCInt : Γ ⊢[PRAAx] integralRect p C k r)
    (hCB : Γ ⊢[PRAAx] integralRect p (matMul C (localSmithInv p B r) k r r) k r)
    (hMap : Γ ⊢[PRAAx] integralRect p (matMul (matMul C Φ k r m) (localSmithInv p T m) k m m) k m) :
    Γ ⊢[PRAAx] integralRect p (matMul C (localSmithInv p (preimageModLattice p B Φ T r m e) r) k r r) k r :=
  kerLattice_universal p B (preimageMap p Φ T r m e) C k r m e hp hB
    (integralRect_preimageMap p Φ T r m e hp hT hΦ) hCInt hCB
    (peDivRect_preimageMap_of_in_lattice p C Φ T k r m e hp hMap)

theorem relLen_preimage_eq (p B Φ T r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hT : Γ ⊢[PRAAx] isModLattice p T m e)
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] relLen p B (preimageModLattice p B Φ T r m e) r e ≐
      relLen p (imLattice p B Φ r m e) T m e := by
  let Pmap := preimageMap p Φ T r m e
  let Qmap := scaleMat (pPow p e) (localSmithInv p T m) m m
  let I := imLattice p B Φ r m e
  let Im1 := imLattice p B Pmap r m e
  let Im2 := imLattice p I Qmap m m e
  let K1 := preimageModLattice p B Φ T r m e
  let K2 := kerLattice p I Qmap m m e
  let IT := interModLattice p I T m
  have hPInt : Γ ⊢[PRAAx] integralRect p Pmap r m := integralRect_preimageMap p Φ T r m e hp hT hΦ
  have hQInt : Γ ⊢[PRAAx] integralRect p Qmap m m := hT.andE₂.andE₂
  have hI := isModLattice_imLattice p B Φ r m e hp hB.andE₁ hΦ
  have hIm1 := isModLattice_imLattice p B Pmap r m e hp hB.andE₁ hPInt
  have hIm2 := isModLattice_imLattice p I Qmap m m e hp hI.andE₁ hQInt
  have hK1 := (isModLattice_preimageModLattice p B Φ T r m e hp hB hT hΦ).andE₁
  have hK2 := isModLattice_kerLattice p I Qmap m m e hp hI hQInt
  have hIT := isModLattice_interModLattice p I T m e hp hI hT
  have hIm12 : Γ ⊢[PRAAx] subModLattice p Im1 Im2 m := by
    have hBI := imLattice_contains_image p B Φ r m e hp hB.andE₁ hΦ
    let R1 := matMul (matMul B Φ r r m) (localSmithInv p I m) r m m
    have hBΦEq : Γ ⊢[PRAAx] matEq (matMul B Φ r r m) (matMul R1 I r m m) r m := by
      have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul B Φ r r m) r m)
      have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul B Φ r r m) r m m
        (matEq_symm (localSmithInv_mul_left p I m hp hI.andE₁ hI.andE₂.andE₁))
      have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul B Φ r r m) (localSmithInv p I m) I r m m m)
      exact matEq_trans q1 (matEq_trans q2 q3)
    have hIm2C := imLattice_contains_image p I Qmap m m e hp hI.andE₁ hQInt
    have hEq : Γ ⊢[PRAAx] matEq (matMul (matMul B Pmap r r m) (localSmithInv p Im2 m) r m m)
        (matMul R1 (matMul (matMul I Qmap m m m) (localSmithInv p Im2 m) m m m) r m m) r m := by
      have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im2 m) r m m
        (matEq_symm (matMul_assoc B Φ Qmap r r m m))
      have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im2 m) r m m
        (matMul_congr_left Qmap r m m hBΦEq)
      have s3 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im2 m) r m m
        (matMul_assoc R1 I Qmap r m m m)
      have s4 : Γ ⊢[PRAAx] _ := matMul_assoc R1 (matMul I Qmap m m m) (localSmithInv p Im2 m) r m m m
      exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))
    have hMap := integralRect_congr_matEq p _ _ r m hp (wellFormedRect_matMul _ _ r m m) hEq
      (integralRect_matMul p R1 _ r m m hp hBI hIm2C)
    exact imLattice_universal p B Pmap Im2 r m e hp hIm2 hMap
  have hIm21 : Γ ⊢[PRAAx] subModLattice p Im2 Im1 m := by
    have hLift := imLattice_lift_coord p B Φ r m e hp
    let C1 := imLiftCoord p B Φ r m e
    let D := matSub I (matMul (matMul C1 B m r r) Φ m r m) m m
    let E := scaleMat (pInvPow p e) D m m
    have hDE : Γ ⊢[PRAAx] matEq D (scaleMat (pPow p e) E m m) m m :=
      matEq_symm (scaleMat_pPow_pInvPow p e D m m hp)
    have hIEq : Γ ⊢[PRAAx] matEq I (matAdd (matMul (matMul C1 B m r r) Φ m r m) D m m) m m :=
      matEq_symm (matAdd_sub_right (matMul (matMul C1 B m r r) Φ m r m) I m m)
    have hIm1C := imLattice_contains_image p B Pmap r m e hp hB.andE₁ hPInt
    have hPart1 : Γ ⊢[PRAAx] integralRect p
        (matMul (matMul (matMul (matMul C1 B m r r) Φ m r m) Qmap m m m) (localSmithInv p Im1 m) m m m) m m := by
      have s0 : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul C1 B m r r) Φ m r m) Qmap m m m)
          (matMul C1 (matMul B Pmap r r m) m r m) m m :=
        matEq_trans (matMul_assoc (matMul C1 B m r r) Φ Qmap m r m m)
          (matMul_assoc C1 B Pmap m r r m)
      have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im1 m) m m m s0
      have s2 : Γ ⊢[PRAAx] _ := matMul_assoc C1 (matMul B Pmap r r m) (localSmithInv p Im1 m) m r m m
      exact integralRect_congr_matEq p _ _ m m hp (wellFormedRect_matMul _ _ m m m)
        (matEq_trans s1 s2) (integralRect_matMul p C1 _ m r m hp hLift.andE₁ hIm1C)
    have hPart2 : Γ ⊢[PRAAx] integralRect p
        (matMul (matMul D Qmap m m m) (localSmithInv p Im1 m) m m m) m m := by
      have hEQ := integralRect_matMul p E Qmap m m m hp hLift.andE₂ hQInt
      have hIm1InvInt := hIm1.andE₂.andE₂
      have s1 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im1 m) m m m
        (matMul_congr_left Qmap m m m hDE)
      have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im1 m) m m m
        (scaleMat_mul_right (pPow p e) E Qmap m m m)
      have s3 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (pPow p e) (matMul E Qmap m m m)
        (localSmithInv p Im1 m) m m m
      have s4 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_left (pPow p e) (matMul E Qmap m m m)
        (localSmithInv p Im1 m) m m m)
      have qEq : Γ ⊢[PRAAx] matEq (matMul (matMul D Qmap m m m) (localSmithInv p Im1 m) m m m)
          (matMul (matMul E Qmap m m m) (scaleMat (pPow p e) (localSmithInv p Im1 m) m m) m m m) m m :=
        matEq_trans s1 (matEq_trans s2 (matEq_trans s3 s4))
      exact integralRect_congr_matEq p _ _ m m hp (wellFormedRect_matMul _ _ m m m) qEq
        (integralRect_matMul p _ _ m m m hp hEQ hIm1InvInt)
    have hSumEq : Γ ⊢[PRAAx] matEq (matMul (matMul I Qmap m m m) (localSmithInv p Im1 m) m m m)
        (matAdd (matMul (matMul (matMul (matMul C1 B m r r) Φ m r m) Qmap m m m) (localSmithInv p Im1 m) m m m)
          (matMul (matMul D Qmap m m m) (localSmithInv p Im1 m) m m m) m m) m m := by
      have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p Im1 m) m m m
        (matEq_trans (matMul_congr_left Qmap m m m hIEq)
          (matMul_add_left (matMul (matMul C1 B m r r) Φ m r m) D Qmap m m m))
      have p2 : Γ ⊢[PRAAx] _ := matMul_add_left
        (matMul (matMul (matMul C1 B m r r) Φ m r m) Qmap m m m)
        (matMul D Qmap m m m) (localSmithInv p Im1 m) m m m
      exact matEq_trans p1 p2
    have hMap := integralRect_congr_matEq p _ _ m m hp (wellFormedRect_matMul _ _ m m m) hSumEq
      (integralRect_matAdd p _ _ m m hp hPart1 hPart2)
    exact imLattice_universal p I Qmap Im1 m m e hp hIm1 hMap
  have hLenIm12 := le_antisymm
    (modLen_le_of_subModLattice p Im1 Im2 m e hp hIm1 hIm2 hIm12)
    (modLen_le_of_subModLattice p Im2 Im1 m e hp hIm2 hIm1 hIm21)
  have hITK2 : Γ ⊢[PRAAx] subModLattice p IT K2 m := by
    refine kerLattice_universal p I Qmap IT m m m e hp hI hQInt hIT.andE₁.andE₁ hIT.andE₂.andE₁ ?_
    have hEq : Γ ⊢[PRAAx] matEq (matMul IT Qmap m m m)
        (scaleMat (pPow p e) (matMul IT (localSmithInv p T m) m m m) m m) m m :=
      scaleMat_mul_left (pPow p e) IT (localSmithInv p T m) m m m
    exact peDivRect_congr_matEq hp hEq (peDivRect_scale_pPow hp hIT.andE₂.andE₂)
  have hK2IT : Γ ⊢[PRAAx] subModLattice p K2 IT m := by
    have hK2I := subModLattice_kerLattice p I Qmap m m e hp hI.andE₁ hI.andE₂.andE₁ hQInt
    have hAnn := kerLattice_annihilates p I Qmap m m e hp hI.andE₁ hQInt
    have hEq : Γ ⊢[PRAAx] matEq (matMul K2 (localSmithInv p T m) m m m)
        (scaleMat (pInvPow p e) (matMul K2 Qmap m m m) m m) m m := by
      have s1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e))
        (scaleMat_mul_left (pPow p e) K2 (localSmithInv p T m) m m m)
      have s2 : Γ ⊢[PRAAx] _ := scaleMat_pInvPow_pPow p e (matMul K2 (localSmithInv p T m) m m m) m m hp
      exact matEq_symm (matEq_trans s1 s2)
    have hK2T : Γ ⊢[PRAAx] subModLattice p K2 T m :=
      integralRect_congr_matEq p _ _ m m hp (wellFormedRect_matMul _ _ m m m) hEq hAnn
    exact interModLattice_universal p I T K2 m hp hI.andE₁ hI.andE₂.andE₁ hT.andE₁ hT.andE₂.andE₁
      hK2I hK2T
  have hLenK2IT := le_antisymm
    (modLen_le_of_subModLattice p K2 IT m e hp hK2 hIT.andE₁ hK2IT)
    (modLen_le_of_subModLattice p IT K2 m e hp hIT.andE₁ hK2 hITK2)
  have eRK1 := natEq (relLen_ker_eq_im p B Pmap r m e hp hB hPInt)
  have eAdd2 := natEq (modLen_ker_add_im p I Qmap m m e hp hI hQInt)
  have eIT := natEq (relLen_add_inter p I T m e hp hI hT)
  have eIm := natEq hLenIm12
  have eK := natEq hLenK2IT
  refine eq_of_zt_ofNat (ZT.derive ?_)
  dsimp only [Pmap, Qmap, I, Im1, Im2, K1, K2, IT, preimageModLattice] at eRK1 eAdd2 eIT eIm eK ⊢
  simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at eRK1 eAdd2 eIT eIm eK ⊢
  linear_combination eRK1 + eIm + eAdd2 - eK - eIT

theorem relLen_le_of_mapsTo (p A T A' T' Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hT : Γ ⊢[PRAAx] isModLattice p T r e)
    (hA' : Γ ⊢[PRAAx] isModLattice p A' m e) (hT' : Γ ⊢[PRAAx] isModLattice p T' m e)
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m)
    (hMaps : Γ ⊢[PRAAx] subModLattice p (imLattice p A Φ r m e) A' m)
    (hBack : Γ ⊢[PRAAx] subModLattice p (preimageModLattice p A Φ T' r m e) T r) :
    Γ ⊢[PRAAx] le (relLen p A T r e) (relLen p A' T' m e) := by
  let I := imLattice p A Φ r m e
  let K := preimageModLattice p A Φ T' r m e
  have hI := isModLattice_imLattice p A Φ r m e hp hA.andE₁ hΦ
  have hK := (isModLattice_preimageModLattice p A Φ T' r m e hp hA hT' hΦ).andE₁
  have h1 := relLen_mono hp hA hA hT hK (subModLattice_refl hp hA.andE₁ hA.andE₂.andE₁) hBack
  have h2 := relLen_preimage_eq p A Φ T' r m e hp hA hT' hΦ
  have h3 := relLen_mono hp hI hA' hT' hT' hMaps (subModLattice_refl hp hT'.andE₁ hT'.andE₂.andE₁)
  exact le_trans h1 (le_trans (le_of_eq_ipra h2) h3)

/-! ## Section 2: Exact Orthogonal / Pontryagin Duality over `ℤ_(p)/p^e` -/

/-- Orthogonal / Pontryagin dual lattice `L^⊥ := (p^e · L⁻¹)ᵀ` over `ℤ_(p)/p^e`. -/
def dualModLattice (p L r e : PTm n) : PTm n :=
  transpose (scaleMat (pPow p e) (localSmithInv p L r) r r) r r

ipra_subst dualModLattice [subst_transpose, subst_scaleMat, subst_pPow, subst_localSmithInv]

theorem dualModLattice_mul_right (p L r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L r e) :
    Γ ⊢[PRAAx] matEq (matMul L (transpose (dualModLattice p L r e) r r) r r r)
      (scaleMat (pPow p e) (identityMat r) r r) r r := by
  have ht : Γ ⊢[PRAAx] _ := transpose_transpose (scaleMat (pPow p e) (localSmithInv p L r) r r) r r
  have s1 := matMul_congr_right L r r r ht
  have s2 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pPow p e) L (localSmithInv p L r) r r r
  have s3 := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
    (localSmithInv_mul_right p L r hp hL.andE₁ hL.andE₂.andE₁)
  exact matEq_trans s1 (matEq_trans s2 s3)

theorem dualModLattice_det_val (p L r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L r e) :
    Γ ⊢[PRAAx] nonzero (determinant (dualModLattice p L r e) r) ⋏
      ZT.eq (value p (determinant (dualModLattice p L r e) r)) (ZT.ofNat (modLen p L r e)) := by
  let D := dualModLattice p L r e
  let C := scaleMat (pPow p e) (localSmithInv p L r) r r
  have hCL : Γ ⊢[PRAAx] matEq (matMul C L r r r) (scaleMat (pPow p e) (identityMat r) r r) r r :=
    matEq_trans (scaleMat_mul_right (pPow p e) (localSmithInv p L r) L r r r)
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e))
        (localSmithInv_mul_left p L r hp hL.andE₁ hL.andE₂.andE₁))
  have hIdUni := RationalMatrixAlgebra.unimodular_identity p r hp
  have hIdNz := (unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni).andE₁
  have hIdDet := (unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni).andE₂
  have hScVal := RationalLocalLattice.determinant_scaleMat_ratio_val p (identityMat r) r e zero hp hIdNz
  have hCLNz := (det_val_of_matEq hp hCL hScVal.andE₁).andE₁
  have hCLEq := (det_val_of_matEq hp hCL hScVal.andE₁).andE₂
  have hSplit := det_val_split_mul hp (matEq_refl (matMul C L r r r) r r) hCLNz
  have hDetT := congr_value p (determinant D r) (determinant C r) hp hSplit.andE₁
    (RationalBlockTriangular.determinant_transpose C r)
  have hLLen := toZ_modLen p L r e hp hL
  refine .andI hDetT.andE₁ (ZT.derive ?_)
  have ed := ZT.toZ_eq hDetT.andE₂
  have es := ZT.toZ_eq hSplit.andE₂.andE₂
  have ec := ZT.toZ_eq hCLEq
  have ev := ZT.toZ_eq hScVal.andE₂
  have ei := ZT.toZ_eq hIdDet
  have el := ZT.toZ_eq hLLen
  have ePair : ZT.toZ Γ (⟨e, zero⟩ : ZT n) = Groth.ι (Q.mk Γ e) := by
    simp only [ZT.toZ, Q.mk_zero, map_zero, _root_.sub_zero]
  have eZ0 : ZT.toZ Γ (ZT.ofNat (zero : PTm n)) = 0 := by
    simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero]
  dsimp only [D, C, pPow] at ed es ec ev ei el ⊢
  rw [ZT.toZ_add] at es
  rw [ZT.toZ_add, ZT.toZ_mul, ePair, ZT.toZ_ofNat] at ev
  rw [eZ0] at ei
  rw [ZT.toZ_sub, ZT.toZ_ofNat, ZT.toZ_ofNat, Q.mk_mul, map_mul] at el
  rw [ZT.toZ_ofNat]
  linear_combination ed - es + ec + ev + ei - el

theorem dualModLattice_inv (p L r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L r e) :
    Γ ⊢[PRAAx] matEq (localSmithInv p (dualModLattice p L r e) r)
      (scaleMat (pInvPow p e) (transpose L r r) r r) r r := by
  let D := dualModLattice p L r e
  let Tgt := scaleMat (pInvPow p e) (transpose L r r) r r
  have hDInt : Γ ⊢[PRAAx] integralRect p D r r := integralRect_transpose p _ r r hL.andE₂.andE₂
  have hDNz := (dualModLattice_det_val p L r e hp hL).andE₁
  have hDT : Γ ⊢[PRAAx] matEq (matMul D Tgt r r r) (identityMat r) r r := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_matMul D Tgt r r r
    have hTgtT : Γ ⊢[PRAAx] matEq (transpose Tgt r r) (scaleMat (pInvPow p e) L r r) r r :=
      matEq_trans (scaleMat_transpose (pInvPow p e) (transpose L r r) r r)
        (scaleMat_congr_matEq (rationalEq_refl _) (transpose_transpose L r r))
    have hDT_T : Γ ⊢[PRAAx] matEq (transpose D r r) (scaleMat (pPow p e) (localSmithInv p L r) r r) r r :=
      transpose_transpose (scaleMat (pPow p e) (localSmithInv p L r) r r) r r
    have s1 := matEq_trans t1 (matMul_congr_matEq hTgtT hDT_T)
    have s2 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (pInvPow p e) L (scaleMat (pPow p e) (localSmithInv p L r) r r) r r r
    have s3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e))
      (scaleMat_mul_left (pPow p e) L (localSmithInv p L r) r r r)
    have s4 : Γ ⊢[PRAAx] _ := scaleMat_pInvPow_pPow p e (matMul L (localSmithInv p L r) r r r) r r hp
    have sProd : Γ ⊢[PRAAx] matEq (transpose (matMul D Tgt r r r) r r) (identityMat r) r r :=
      matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4
        (localSmithInv_mul_right p L r hp hL.andE₁ hL.andE₂.andE₁))))
    exact matEq_trans (matEq_symm (transpose_transpose (matMul D Tgt r r r) r r))
      (matEq_trans (transpose_congr_matEq sProd) (transpose_identityMat r))
  exact matInv_unique D (localSmithInv p D r) Tgt r (localSmithInv_mul_left p D r hp hDInt hDNz) hDT

theorem isModLattice_dualModLattice (p L r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L r e) :
    Γ ⊢[PRAAx] isModLattice p (dualModLattice p L r e) r e := by
  let D := dualModLattice p L r e
  have hDInt : Γ ⊢[PRAAx] integralRect p D r r := integralRect_transpose p _ r r hL.andE₂.andE₂
  have hDNz := (dualModLattice_det_val p L r e hp hL).andE₁
  have hInv := dualModLattice_inv p L r e hp hL
  have hSc : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p D r) r r) (transpose L r r) r r :=
    matEq_trans (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) hInv)
      (scaleMat_pPow_pInvPow p e (transpose L r r) r r hp)
  have hDInvInt := integralRect_congr_matEq p _ (transpose L r r) r r hp
    (wellFormedRect_scaleMat _ _ r r) hSc (integralRect_transpose p L r r hL.andE₁)
  exact .andI hDInt (.andI hDNz hDInvInt)

theorem modLen_dualModLattice (p L r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L r e) :
    Γ ⊢[PRAAx] modLen p (dualModLattice p L r e) r e ≐ natVal p (determinant L r) ⋏
      ZT.eq (ZT.ofNat (modLen p (dualModLattice p L r e) r e)) (value p (determinant L r)) := by
  let D := dualModLattice p L r e
  have hD := isModLattice_dualModLattice p L r e hp hL
  have hLD := toZ_modLen p D r e hp hD
  have hDD := (dualModLattice_det_val p L r e hp hL).andE₂
  have hLL := toZ_modLen p L r e hp hL
  have hDetLInt := determinant_integral p L r hp (integralMatrix_of_integralRect hL.andE₁)
  have hNatL := natVal_eq_value p (determinant L r) hp hDetLInt hL.andE₂.andE₁
  have hZeq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (modLen p D r e)) (value p (determinant L r)) := by
    refine ZT.derive ?_
    have eLD := ZT.toZ_eq hLD
    have eDD := ZT.toZ_eq hDD
    have eLL := ZT.toZ_eq hLL
    simp only [ZT.toZ_sub] at eLD eLL
    linear_combination eLD - eDD - eLL
  have hNeq : Γ ⊢[PRAAx] modLen p D r e ≐ natVal p (determinant L r) :=
    eq_of_zt_ofNat (zt_eq_trans hZeq (zt_eq_symm hNatL))
  exact .andI hNeq hZeq

theorem dualModLattice_invol (p L r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L r e) :
    Γ ⊢[PRAAx] matEq (dualModLattice p (dualModLattice p L r e) r e) L r r := by
  let D := dualModLattice p L r e
  have hInv := dualModLattice_inv p L r e hp hL
  have hSc : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p D r) r r) (transpose L r r) r r :=
    matEq_trans (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) hInv)
      (scaleMat_pPow_pInvPow p e (transpose L r r) r r hp)
  exact matEq_trans (transpose_congr_matEq hSc) (transpose_transpose L r r)

private theorem dualModLattice_sub_of_sub {p L₁ L₂ r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h₁ : Γ ⊢[PRAAx] isModLattice p L₁ r e) (_h₂ : Γ ⊢[PRAAx] isModLattice p L₂ r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p L₁ L₂ r) :
    Γ ⊢[PRAAx] subModLattice p (dualModLattice p L₂ r e) (dualModLattice p L₁ r e) r := by
  let D₁ := dualModLattice p L₁ r e
  let D₂ := dualModLattice p L₂ r e
  have hInv₁ := dualModLattice_inv p L₁ r e hp h₁
  have hT : Γ ⊢[PRAAx] matEq (matMul D₂ (localSmithInv p D₁ r) r r r)
      (transpose (matMul L₁ (localSmithInv p L₂ r) r r r) r r) r r := by
    have s1 := matMul_congr_right D₂ r r r hInv₁
    have s2 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pInvPow p e) D₂ (transpose L₁ r r) r r r
    have s3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e))
      (matEq_symm (transpose_matMul L₁ (scaleMat (pPow p e) (localSmithInv p L₂ r) r r) r r r))
    have s4 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_transpose (pInvPow p e)
      (matMul L₁ (scaleMat (pPow p e) (localSmithInv p L₂ r) r r) r r r) r r)
    have s5 : Γ ⊢[PRAAx] _ := transpose_congr_matEq (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (pInvPow p e))
        (scaleMat_mul_left (pPow p e) L₁ (localSmithInv p L₂ r) r r r))
      (scaleMat_pInvPow_pPow p e (matMul L₁ (localSmithInv p L₂ r) r r r) r r hp))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 s5)))
  exact integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r) hT
    (integralRect_transpose p _ r r hsub)

theorem dualModLattice_anti (p L₁ L₂ r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₁ : Γ ⊢[PRAAx] isModLattice p L₁ r e) (h₂ : Γ ⊢[PRAAx] isModLattice p L₂ r e) :
    (Γ ⊢[PRAAx] subModLattice p L₁ L₂ r) ↔
      (Γ ⊢[PRAAx] subModLattice p (dualModLattice p L₂ r e) (dualModLattice p L₁ r e) r) := by
  constructor
  · exact dualModLattice_sub_of_sub hp h₁ h₂
  · intro hDsub
    have hD₁ := isModLattice_dualModLattice p L₁ r e hp h₁
    have hD₂ := isModLattice_dualModLattice p L₂ r e hp h₂
    have hDD₂ := isModLattice_dualModLattice p (dualModLattice p L₂ r e) r e hp hD₂
    have hRev := dualModLattice_sub_of_sub hp hD₂ hD₁ hDsub
    exact subModLattice_congr_matEq hp hDD₂.andE₁ hDD₂.andE₂.andE₁ h₂.andE₁ h₂.andE₂.andE₁
      (dualModLattice_invol p L₁ r e hp h₁) (dualModLattice_invol p L₂ r e hp h₂) hRev

theorem dualModLattice_orth_iff (p L V k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    (Γ ⊢[PRAAx] integralRect p (matMul V (localSmithInv p L r) k r r) k r) ↔
      (Γ ⊢[PRAAx] peDivRect p e (matMul V (transpose (dualModLattice p L r e) r r) k r r) k r) := by
  have hDT : Γ ⊢[PRAAx] _ := transpose_transpose (scaleMat (pPow p e) (localSmithInv p L r) r r) r r
  have hEq : Γ ⊢[PRAAx] matEq (matMul V (localSmithInv p L r) k r r)
      (scaleMat (pInvPow p e) (matMul V (transpose (dualModLattice p L r e) r r) k r r) k r) k r := by
    have s1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e))
      (matEq_trans (matMul_congr_right V k r r hDT)
        (scaleMat_mul_left (pPow p e) V (localSmithInv p L r) k r r))
    have s2 : Γ ⊢[PRAAx] _ := scaleMat_pInvPow_pPow p e (matMul V (localSmithInv p L r) k r r) k r hp
    exact matEq_symm (matEq_trans s1 s2)
  exact ⟨fun h => integralRect_congr_matEq p _ _ k r hp (wellFormedRect_scaleMat _ _ k r)
      (matEq_symm hEq) h,
    fun h => integralRect_congr_matEq p _ _ k r hp (wellFormedRect_matMul V _ k r r) hEq h⟩

theorem kerLattice_transpose_eq_dual_span (p A k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A k r) :
    let L := spanModLattice p A k r e
    let K := kerLattice p (identityMat r) (transpose A k r) r k e
    let D := dualModLattice p L r e
    Γ ⊢[PRAAx] subModLattice p K D r ⋏ subModLattice p D K r ⋏
      modLen p K r e ≐ natVal p (determinant L r) ⋏
      ZT.eq (ZT.ofNat (modLen p K r e)) (value p (determinant L r)) := by
  intro L K D
  have hL := isModLattice_spanModLattice p A k r e hp hA
  have hId := isModLattice_id (Γ := Γ) p r e hp
  have hATInt : Γ ⊢[PRAAx] integralRect p (transpose A k r) r k := integralRect_transpose p A k r hA
  have hK := isModLattice_kerLattice p (identityMat r) (transpose A k r) r k e hp hId hATInt
  have hD := isModLattice_dualModLattice p L r e hp hL
  have hSubDK : Γ ⊢[PRAAx] subModLattice p D K r := by
    refine kerLattice_universal p (identityMat r) (transpose A k r) D r r k e hp hId hATInt
      hD.andE₁ (subModLattice_to_id hp hD.andE₁) ?_
    have hSpan := spanModLattice_contains_rows p A k r e hp
    let P := scaleMat (pPow p e) (identityMat r) r r
    let V := vcatMat A P k r r
    let R1 := subMat (rowBasisSpan p V (k + r) r) zero zero k r
    have hMulT : Γ ⊢[PRAAx] matEq (matMul A (transpose D r r) k r r) (scaleMat (pPow p e) R1 k r) k r := by
      have s1 : Γ ⊢[PRAAx] _ := matMul_congr_right A k r r
        (transpose_transpose (scaleMat (pPow p e) (localSmithInv p L r) r r) r r)
      have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left (scaleMat (pPow p e) (localSmithInv p L r) r r) k r r hSpan.andE₂
      have s3 : Γ ⊢[PRAAx] _ := matMul_assoc R1 L (scaleMat (pPow p e) (localSmithInv p L r) r r) k r r r
      have s4 : Γ ⊢[PRAAx] _ := matMul_congr_right R1 k r r (matEq_trans
        (scaleMat_mul_left (pPow p e) L (localSmithInv p L r) r r r)
        (scaleMat_congr_matEq (rationalEq_refl (pPow p e))
          (localSmithInv_mul_right p L r hp hL.andE₁ hL.andE₂.andE₁)))
      have s5 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pPow p e) R1 (identityMat r) k r r
      have s6 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_right R1 k r)
      exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 (matEq_trans s5 s6))))
    have hPeA : Γ ⊢[PRAAx] peDivRect p e (matMul A (transpose D r r) k r r) k r :=
      peDivRect_congr_matEq hp hMulT (peDivRect_scale_pPow hp hSpan.andE₁)
    have hPeT := peDivRect_transpose hp hPeA
    have hRevEq : Γ ⊢[PRAAx] matEq (matMul D (transpose A k r) r r k)
        (transpose (matMul A (transpose D r r) k r r) k r) r k :=
      matEq_symm (matEq_trans (transpose_matMul A (transpose D r r) k r r)
        (matMul_congr_left (transpose A k r) r r k (transpose_transpose D r r)))
    exact peDivRect_congr_matEq hp hRevEq hPeT
  have hSubKD : Γ ⊢[PRAAx] subModLattice p K D r := by
    let P := scaleMat (pPow p e) (identityMat r) r r
    let V := vcatMat A P k r r
    let C := rowBasisCoord p V (k + r) r
    let C1 := subMat C zero zero r k
    let C2 := subMat C zero k r r
    have hrk : Γ ⊢[PRAAx] le r (k + r) := ipra_le_add_left r k
    have hCInt := rowBasisCoord_integral p V (k + r) r hp hrk
    have hC1Int : Γ ⊢[PRAAx] integralRect p C1 r k :=
      integralRect_subMat_zero p C r k r (k + r) (le_refl r) (ipra_le_add_right k r) hCInt
    have hC2Int : Γ ⊢[PRAAx] integralRect p C2 r r :=
      integralRect_subMat p C zero k r r r (k + r)
        (le_congr (ipra_zero_add r).eqSymm (.eqRefl _) (le_refl r)) (le_refl (k + r)) hCInt
    have hCsplit : Γ ⊢[PRAAx] matEq C (hcatMat C1 C2 r k r) r (k + r) := matEq_hcat_subMat C r k r
    have hLsplit : Γ ⊢[PRAAx] matEq L (matAdd (matMul C1 A r k r) (scaleMat (pPow p e) C2 r r) r r) r r := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left V r (k + r) r hCsplit
      have q2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat C1 C2 A P r k r r
      have q3 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_left (pPow p e) C2 (identityMat r) r r r)
        (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_right C2 r r))
      exact matEq_trans q1 (matEq_trans q2 (matAdd_congr_matEq (matEq_refl (matMul C1 A r k r) r r) q3))
    have hAnn := kerLattice_annihilates p (identityMat r) (transpose A k r) r k e hp
      (integralRect_identityMat p r hp) hATInt
    have hPeAK : Γ ⊢[PRAAx] peDivRect p e (matMul A (transpose K r r) k r r) k r := by
      have t1 : Γ ⊢[PRAAx] _ := matMul_congr_left (transpose K r r) k r r
        (matEq_symm (transpose_transpose A k r))
      have t2 : Γ ⊢[PRAAx] _ := matEq_symm (transpose_matMul K (transpose A k r) r r k)
      exact peDivRect_congr_matEq hp (matEq_trans t1 t2) (peDivRect_transpose hp hAnn)
    have hPe1 : Γ ⊢[PRAAx] peDivRect p e (matMul (matMul C1 A r k r) (transpose K r r) r r r) r r :=
      peDivRect_congr_matEq hp (matMul_assoc C1 A (transpose K r r) r k r r)
        (peDivRect_matMul_left hp hC1Int hPeAK)
    have hPe2 : Γ ⊢[PRAAx] peDivRect p e (matMul (scaleMat (pPow p e) C2 r r) (transpose K r r) r r r) r r :=
      peDivRect_congr_matEq hp (scaleMat_mul_right (pPow p e) C2 (transpose K r r) r r r)
        (peDivRect_scale_pPow hp (integralRect_matMul p C2 (transpose K r r) r r r hp hC2Int
          (integralRect_transpose p K r r hK.andE₁)))
    have hPeLK : Γ ⊢[PRAAx] peDivRect p e (matMul L (transpose K r r) r r r) r r := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left (transpose K r r) r r r hLsplit
      have q2 : Γ ⊢[PRAAx] _ := matMul_add_left (matMul C1 A r k r) (scaleMat (pPow p e) C2 r r) (transpose K r r) r r r
      exact peDivRect_congr_matEq hp (matEq_trans q1 q2) (peDivRect_matAdd hp hPe1 hPe2)
    have hPeKL : Γ ⊢[PRAAx] peDivRect p e (matMul K (transpose L r r) r r r) r r := by
      have t1 : Γ ⊢[PRAAx] _ := transpose_matMul L (transpose K r r) r r r
      have t2 : Γ ⊢[PRAAx] _ := matMul_congr_left (transpose L r r) r r r (transpose_transpose K r r)
      exact peDivRect_congr_matEq hp (matEq_symm (matEq_trans t1 t2)) (peDivRect_transpose hp hPeLK)
    have hInvD := dualModLattice_inv p L r e hp hL
    have hFinalEq : Γ ⊢[PRAAx] matEq (matMul K (localSmithInv p D r) r r r)
        (scaleMat (pInvPow p e) (matMul K (transpose L r r) r r r) r r) r r :=
      matEq_trans (matMul_congr_right K r r r hInvD)
        (scaleMat_mul_left (pInvPow p e) K (transpose L r r) r r r)
    exact integralRect_congr_matEq p (matMul K (localSmithInv p D r) r r r)
      (scaleMat (pInvPow p e) (matMul K (transpose L r r) r r r) r r) r r hp
      (wellFormedRect_matMul K (localSmithInv p D r) r r r) hFinalEq hPeKL
  have hLenEq : Γ ⊢[PRAAx] modLen p K r e ≐ modLen p D r e :=
    le_antisymm
      (modLen_le_of_subModLattice p K D r e hp hK hD hSubKD)
      (modLen_le_of_subModLattice p D K r e hp hD hK hSubDK)
  have hModD := modLen_dualModLattice p L r e hp hL
  have hNatEq := hLenEq.eqTrans hModD.andE₁
  have hZeq := zt_eq_trans (zt_eq_ofNat_of_eq hLenEq) hModD.andE₂
  exact .andI hSubKD (.andI hSubDK (.andI hNatEq hZeq))

theorem modLen_ker_le_det_val (p M r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] integralRect p M r r) (hNz : Γ ⊢[PRAAx] nonzero (determinant M r)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (modLen p (kerLattice p (identityMat r) (transpose M r r) r r e) r e))
      (value p (determinant M r)) := by
  let L := spanModLattice p M r r e
  have hKD := kerLattice_transpose_eq_dual_span p M r r e hp hM
  have hSpan := spanModLattice_contains_rows p M r r e hp
  have hSplit := det_val_split_mul hp hSpan.andE₂ hNz
  have hR1Nonneg := RationalDeterminantPrimeFloor.integral_nonnegative p _ r hp
    (integralMatrix_of_integralRect hSpan.andE₁)
  have hZ0L : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant L r))
      (ZT.ofNat (modLen p (kerLattice p (identityMat r) (transpose M r r) r r e) r e)) := by
    refine ZT.derive ?_
    have eK := ZT.toZ_eq hKD.andE₂.andE₂.andE₂
    simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add] at eK ⊢
    exact eK.symm
  exact zle_congr hZ0L (zt_eq_symm hSplit.andE₂.andE₂)
    (zle_add hR1Nonneg (zle_refl (value p (determinant L r))))

private theorem kerLattice_congr_phi (p B Φ₁ Φ₂ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hΦ₁ : Γ ⊢[PRAAx] integralRect p Φ₁ r m) (hΦ₂ : Γ ⊢[PRAAx] integralRect p Φ₂ r m)
    (hEq : Γ ⊢[PRAAx] matEq Φ₁ Φ₂ r m) :
    Γ ⊢[PRAAx] subModLattice p (kerLattice p B Φ₁ r m e) (kerLattice p B Φ₂ r m e) r ⋏
      subModLattice p (kerLattice p B Φ₂ r m e) (kerLattice p B Φ₁ r m e) r := by
  let K₁ := kerLattice p B Φ₁ r m e
  let K₂ := kerLattice p B Φ₂ r m e
  have h12 : Γ ⊢[PRAAx] subModLattice p K₁ K₂ r :=
    kerLattice_universal p B Φ₂ K₁ r r m e hp hB hΦ₂ (kerLattice_integral p B Φ₁ r m e hp hB.andE₁ hΦ₁)
      (subModLattice_kerLattice p B Φ₁ r m e hp hB.andE₁ hB.andE₂.andE₁ hΦ₁)
      (peDivRect_congr_matEq hp (matMul_congr_right K₁ r r m (matEq_symm hEq))
        (kerLattice_annihilates p B Φ₁ r m e hp hB.andE₁ hΦ₁))
  have h21 : Γ ⊢[PRAAx] subModLattice p K₂ K₁ r :=
    kerLattice_universal p B Φ₁ K₂ r r m e hp hB hΦ₁ (kerLattice_integral p B Φ₂ r m e hp hB.andE₁ hΦ₂)
      (subModLattice_kerLattice p B Φ₂ r m e hp hB.andE₁ hB.andE₂.andE₁ hΦ₂)
      (peDivRect_congr_matEq hp (matMul_congr_right K₂ r r m hEq)
        (kerLattice_annihilates p B Φ₂ r m e hp hB.andE₁ hΦ₂))
  exact .andI h12 h21

theorem modLen_ker_right_le_det_val (p M r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] integralRect p M r r) (hNz : Γ ⊢[PRAAx] nonzero (determinant M r)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (modLen p (kerLattice p (identityMat r) M r r e) r e))
      (value p (determinant M r)) := by
  let Mt := transpose M r r
  have hMtInt : Γ ⊢[PRAAx] integralRect p Mt r r := integralRect_transpose p M r r hM
  have hMtNz := congr_value p (determinant Mt r) (determinant M r) hp hNz
    (RationalBlockTriangular.determinant_transpose M r)
  have hLeT := modLen_ker_le_det_val p Mt r e hp hMtInt hMtNz.andE₁
  have hId := isModLattice_id (Γ := Γ) p r e hp
  have hMttInt : Γ ⊢[PRAAx] integralRect p (transpose Mt r r) r r := integralRect_transpose p Mt r r hMtInt
  have hCongr := kerLattice_congr_phi p (identityMat r) (transpose Mt r r) M r r e hp hId hMttInt hM
    (transpose_transpose M r r)
  have hK1 := isModLattice_kerLattice p (identityMat r) (transpose Mt r r) r r e hp hId hMttInt
  have hK2 := isModLattice_kerLattice p (identityMat r) M r r e hp hId hM
  have hLenEq := le_antisymm
    (modLen_le_of_subModLattice p _ _ r e hp hK1 hK2 hCongr.andE₁)
    (modLen_le_of_subModLattice p _ _ r e hp hK2 hK1 hCongr.andE₂)
  exact zle_congr (zt_eq_ofNat_of_eq hLenEq) hMtNz.andE₂ hLeT

/-! ## Section 3: Prime-Power Torsion Filtration, `0/1` Smith Witness, and Torsion Bounds -/

/-! ### Section 3a: Prime-Power Torsion Preimage (`pPowTorsionPreimage`) -/

private theorem pPow_zero (p : PTm n) : Γ ⊢[PRAAx] pPow p zero ≐ scalarOne := by
  have hpw0 : Γ ⊢[PRAAx] pw p zero ≐ one := pw_zero p
  have hDen : Γ ⊢[PRAAx] le one (pw p zero) :=
    le_congr (.eqRefl one) hpw0.eqSymm (le_refl one)
  have hWFL : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (pPow p zero) :=
    normalize_well_formed (ZT.ofNat (pw p zero)) (pw p zero) hDen
  have hWFR : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (scalarOne : PTm n) :=
    normalize_well_formed (ZT.ofNat one) one (le_refl one)
  have hRepL : Γ ⊢[PRAAx] RationalArithmetic.represents (pPow p zero)
      (ZT.ofNat (pw p zero)) (pw p zero) :=
    normalize_preserves_value (ZT.ofNat (pw p zero)) (pw p zero) hDen
  have hRepR : Γ ⊢[PRAAx] RationalArithmetic.represents (scalarOne : PTm n)
      (ZT.ofNat one) one :=
    normalize_preserves_value (ZT.ofNat one) one (le_refl one)
  refine well_formed_unique (pPow p zero) scalarOne hWFL hWFR (ZT.derive ?_)
  have eL := ZT.toZ_eq hRepL
  have eR := ZT.toZ_eq hRepR
  have ePw : Groth.ι (Q.mk Γ (pw p zero)) = Groth.ι (Q.mk Γ one) := natEq hpw0
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_one, map_one] at eL eR ePw ⊢
  rw [ePw] at eL
  linear_combination
    (Groth.ι (Q.mk Γ (denominatorOf (scalarOne : PTm n))) * (-eL) +
      Groth.ι (Q.mk Γ (denominatorOf (pPow p zero))) * eR)

private theorem pPow_add (p a b : PTm n) :
    Γ ⊢[PRAAx] multiply (pPow p a) (pPow p b) ≐ pPow p (a + b) := by
  have hpw0 : Γ ⊢[PRAAx] pw p zero ≐ one := pw_zero p
  have hDen : Γ ⊢[PRAAx] le one (pw p zero) :=
    le_congr (.eqRefl one) hpw0.eqSymm (le_refl one)
  have hWFM : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (multiply (pPow p a) (pPow p b)) :=
    normalize_well_formed _ _ (product_denominator_positive (pPow p a) (pPow p b))
  have hWFR : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (pPow p (a + b)) :=
    normalize_well_formed (ZT.ofNat (pw p (a + b))) (pw p zero) hDen
  have hRepA : Γ ⊢[PRAAx] RationalArithmetic.represents (pPow p a)
      (ZT.ofNat (pw p a)) (pw p zero) :=
    normalize_preserves_value (ZT.ofNat (pw p a)) (pw p zero) hDen
  have hRepB : Γ ⊢[PRAAx] RationalArithmetic.represents (pPow p b)
      (ZT.ofNat (pw p b)) (pw p zero) :=
    normalize_preserves_value (ZT.ofNat (pw p b)) (pw p zero) hDen
  have hRepM := represents_multiply (pPow p a) (pPow p b)
    (ZT.ofNat (pw p a)) (ZT.ofNat (pw p b)) (pw p zero) (pw p zero) hRepA hRepB
  have hRepAB : Γ ⊢[PRAAx] RationalArithmetic.represents (pPow p (a + b))
      (ZT.ofNat (pw p (a + b))) (pw p zero) :=
    normalize_preserves_value (ZT.ofNat (pw p (a + b))) (pw p zero) hDen
  refine well_formed_unique (multiply (pPow p a) (pPow p b)) (pPow p (a + b)) hWFM hWFR
    (ZT.derive ?_)
  have eM := ZT.toZ_eq hRepM
  have eR := ZT.toZ_eq hRepAB
  have ePw0 : Groth.ι (Q.mk Γ (pw p zero)) = Groth.ι (Q.mk Γ one) := natEq hpw0
  have eAdd := natEq (pw_add p a b (Γ := Γ))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, Q.mk_one, map_mul, map_one] at eM eR ePw0 eAdd ⊢
  rw [ePw0] at eM eR
  rw [eAdd] at eR
  linear_combination
    (Groth.ι (Q.mk Γ (denominatorOf (pPow p (a + b)))) * (-eM) +
      Groth.ι (Q.mk Γ (denominatorOf (multiply (pPow p a) (pPow p b)))) * eR)

private theorem pPow_congr {p p' e e' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (he : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] pPow p e ≐ pPow p' e' := by
  ipra_congr (pPow (var 0) (var 1) : PTm 2) with [hp, he] using [subst_pPow]

private theorem scaleMat_mul_pPow_one {p C k r : PTm n} (_hp : Γ ⊢[PRAAx] prime p)
    {a : PTm n} (b : PTm n) (hEq : Γ ⊢[PRAAx] a + b ≐ succ a) :
    Γ ⊢[PRAAx] matEq (scaleMat (pPow p (succ a)) C k r)
      (scaleMat (pPow p b) (scaleMat (pPow p a) C k r) k r) k r := by
  have hMul : Γ ⊢[PRAAx] multiply (pPow p b) (pPow p a) ≐ pPow p (succ a) :=
    (pPow_add p b a).eqTrans (pPow_congr (.eqRefl p) ((add_comm b a).eqTrans hEq))
  exact matEq_trans
    (scaleMat_congr_matEq (rationalEq_of_eq hMul.eqSymm) (matEq_refl C k r))
    (matEq_symm (scaleMat_scaleMat (pPow p b) (pPow p a) C k r))

/-- Constructive `p^t`-torsion preimage inside `A` relative to `B`:
the basis matrix of `{ x ∈ A | p^t · x ∈ B } (mod p^e)`. -/
def pPowTorsionPreimage (p A B t r e : PTm n) : PTm n :=
  preimageModLattice p A (scaleMat (pPow p t) (identityMat r) r r) B r r e

ipra_subst pPowTorsionPreimage [subst_preimageModLattice, subst_scaleMat, subst_pPow, subst_identityMat]

theorem isModLattice_pPowTorsionPreimage (p A B t r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] isModLattice p (pPowTorsionPreimage p A B t r e) r e ⋏
      subModLattice p (pPowTorsionPreimage p A B t r e) A r := by
  have hPhi : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p t) (identityMat r) r r) r r :=
    integralRect_scaleMat p (pPow p t) (identityMat r) r r hp
      (pPow_props p t hp).andE₁ (integralRect_identityMat p r hp)
  exact isModLattice_preimageModLattice p A (scaleMat (pPow p t) (identityMat r) r r) B r r e
    hp hA hB hPhi

theorem pPowTorsionPreimage_maps_into (p A B t r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p t) (pPowTorsionPreimage p A B t r e) r r) B r := by
  let T := pPowTorsionPreimage p A B t r e
  have hPhi : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p t) (identityMat r) r r) r r :=
    integralRect_scaleMat p (pPow p t) (identityMat r) r r hp
      (pPow_props p t hp).andE₁ (integralRect_identityMat p r hp)
  have hMaps := preimageModLattice_maps_into p A (scaleMat (pPow p t) (identityMat r) r r) B r r e
    hp hA hB hPhi
  have hEqL : Γ ⊢[PRAAx] matEq (scaleMat (pPow p t) T r r)
      (matMul T (scaleMat (pPow p t) (identityMat r) r r) r r r) r r :=
    matEq_symm (matEq_trans (scaleMat_mul_left (pPow p t) T (identityMat r) r r r)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right T r r)))
  exact integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
    (matMul_congr_left (localSmithInv p B r) r r r hEqL) hMaps

theorem pPowTorsionPreimage_universal (p A B C t k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hCInt : Γ ⊢[PRAAx] integralRect p C k r)
    (hCA : Γ ⊢[PRAAx] integralRect p (matMul C (localSmithInv p A r) k r r) k r)
    (hCB : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (pPow p t) C k r) (localSmithInv p B r) k r r) k r) :
    Γ ⊢[PRAAx] integralRect p (matMul C (localSmithInv p (pPowTorsionPreimage p A B t r e) r) k r r) k r := by
  have hPhi : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p t) (identityMat r) r r) r r :=
    integralRect_scaleMat p (pPow p t) (identityMat r) r r hp
      (pPow_props p t hp).andE₁ (integralRect_identityMat p r hp)
  have hEq : Γ ⊢[PRAAx] matEq (matMul C (scaleMat (pPow p t) (identityMat r) r r) k r r)
      (scaleMat (pPow p t) C k r) k r :=
    matEq_trans (scaleMat_mul_left (pPow p t) C (identityMat r) k r r)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right C k r))
  have hMap : Γ ⊢[PRAAx] integralRect p (matMul (matMul C (scaleMat (pPow p t) (identityMat r) r r) k r r)
      (localSmithInv p B r) k r r) k r :=
    integralRect_congr_matEq p _ _ k r hp (wellFormedRect_matMul _ _ k r r)
      (matMul_congr_left (localSmithInv p B r) k r r hEq) hCB
  exact preimageModLattice_universal p A C (scaleMat (pPow p t) (identityMat r) r r) B k r r e
    hp hA hB hPhi hCInt hCA hMap

theorem pPowTorsionPreimage_zero (p A B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] subModLattice p (pPowTorsionPreimage p A B zero r e) B r ⋏
      subModLattice p (interModLattice p A B r) (pPowTorsionPreimage p A B zero r e) r := by
  let T0 := pPowTorsionPreimage p A B zero r e
  have hMaps := pPowTorsionPreimage_maps_into p A B zero r e hp hA hB
  have hp0 : Γ ⊢[PRAAx] rationalEq (pPow p zero) scalarOne := rationalEq_of_eq (pPow_zero p)
  have hEq1 : Γ ⊢[PRAAx] matEq T0 (scaleMat (pPow p zero) T0 r r) r r :=
    matEq_symm (matEq_trans (scaleMat_congr_matEq hp0 (matEq_refl T0 r r)) (scaleMat_one T0 r r))
  have hSub1 : Γ ⊢[PRAAx] subModLattice p T0 B r :=
    integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
      (matMul_congr_left (localSmithInv p B r) r r r hEq1) hMaps
  let W := interModLattice p A B r
  have hW := isModLattice_interModLattice p A B r e hp hA hB
  have hEq2 : Γ ⊢[PRAAx] matEq (scaleMat (pPow p zero) W r r) W r r :=
    matEq_trans (scaleMat_congr_matEq hp0 (matEq_refl W r r)) (scaleMat_one W r r)
  have hWB' : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (pPow p zero) W r r) (localSmithInv p B r) r r r) r r :=
    integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
      (matMul_congr_left (localSmithInv p B r) r r r hEq2) hW.andE₂.andE₂
  have hSub2 : Γ ⊢[PRAAx] subModLattice p W T0 r :=
    pPowTorsionPreimage_universal p A B W zero r r e hp hA hB hW.andE₁.andE₁ hW.andE₂.andE₁ hWB'
  exact .andI hSub1 hSub2

theorem pPowTorsionPreimage_step_sub (p A B t r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] subModLattice p (pPowTorsionPreimage p A B t r e)
        (pPowTorsionPreimage p A B (succ t) r e) r ⋏
      subModLattice p (scaleMat (pPow p one) (pPowTorsionPreimage p A B (succ t) r e) r r)
        (pPowTorsionPreimage p A B t r e) r := by
  let Tt := pPowTorsionPreimage p A B t r e
  let Ts := pPowTorsionPreimage p A B (succ t) r e
  have hTt := isModLattice_pPowTorsionPreimage p A B t r e hp hA hB
  have hTs := isModLattice_pPowTorsionPreimage p A B (succ t) r e hp hA hB
  have hp1 : Γ ⊢[PRAAx] integral p (pPow p one) := (pPow_props p one hp).andE₁
  have ht1 : Γ ⊢[PRAAx] t + one ≐ succ t := (add_succ t zero).eqTrans (congrSucc (add_zero t))
  have hStep : Γ ⊢[PRAAx] subModLattice p Tt Ts r := by
    have hMaps := pPowTorsionPreimage_maps_into p A B t r e hp hA hB
    have hScaled : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p one)
        (matMul (scaleMat (pPow p t) Tt r r) (localSmithInv p B r) r r r) r r) r r :=
      integralRect_scaleMat p (pPow p one) _ r r hp hp1 hMaps
    have hEqA : Γ ⊢[PRAAx] matEq
        (matMul (scaleMat (pPow p (succ t)) Tt r r) (localSmithInv p B r) r r r)
        (scaleMat (pPow p one) (matMul (scaleMat (pPow p t) Tt r r) (localSmithInv p B r) r r r) r r) r r :=
      matEq_trans
        (matMul_congr_left (localSmithInv p B r) r r r (scaleMat_mul_pPow_one hp one ht1))
        (scaleMat_mul_right (pPow p one) (scaleMat (pPow p t) Tt r r) (localSmithInv p B r) r r r)
    exact pPowTorsionPreimage_universal p A B Tt (succ t) r r e hp hA hB
      hTt.andE₁.andE₁ hTt.andE₂
      (integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r) hEqA hScaled)
  have hDown : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p one) Ts r r) Tt r := by
    let P1Ts := scaleMat (pPow p one) Ts r r
    have hP1Int : Γ ⊢[PRAAx] integralRect p P1Ts r r :=
      integralRect_scaleMat p (pPow p one) Ts r r hp hp1 hTs.andE₁.andE₁
    have hP1A : Γ ⊢[PRAAx] integralRect p (matMul P1Ts (localSmithInv p A r) r r r) r r :=
      integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
        (scaleMat_mul_right (pPow p one) Ts (localSmithInv p A r) r r r)
        (integralRect_scaleMat p (pPow p one) _ r r hp hp1 hTs.andE₂)
    have hMapsS := pPowTorsionPreimage_maps_into p A B (succ t) r e hp hA hB
    have hMul : Γ ⊢[PRAAx] multiply (pPow p t) (pPow p one) ≐ pPow p (succ t) :=
      (pPow_add p t one).eqTrans (pPow_congr (.eqRefl p) ht1)
    have hEqB : Γ ⊢[PRAAx] matEq
        (matMul (scaleMat (pPow p t) P1Ts r r) (localSmithInv p B r) r r r)
        (matMul (scaleMat (pPow p (succ t)) Ts r r) (localSmithInv p B r) r r r) r r :=
      matMul_congr_left (localSmithInv p B r) r r r
        (matEq_trans (scaleMat_scaleMat (pPow p t) (pPow p one) Ts r r)
          (scaleMat_congr_matEq (rationalEq_of_eq hMul) (matEq_refl Ts r r)))
    exact pPowTorsionPreimage_universal p A B P1Ts t r r e hp hA hB
      hP1Int hP1A
      (integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r) hEqB hMapsS)
  exact .andI hStep hDown

theorem pPowTorsionPreimage_top (p A B t r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hKill : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p t) A r r) B r) :
    Γ ⊢[PRAAx] subModLattice p A (pPowTorsionPreimage p A B t r e) r :=
  pPowTorsionPreimage_universal p A B A t r r e hp hA hB
    hA.andE₁ (subModLattice_refl hp hA.andE₁ hA.andE₂.andE₁) hKill

theorem relLen_pPowTorsionPreimage_step (p A B t r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] le (relLen p (pPowTorsionPreimage p A B (succ t) r e)
        (pPowTorsionPreimage p A B t r e) r e)
      (relLen p (pPowTorsionPreimage p A B one r e) B r e) := by
  let Ts := pPowTorsionPreimage p A B (succ t) r e
  let Tt := pPowTorsionPreimage p A B t r e
  let T1 := pPowTorsionPreimage p A B one r e
  let Φ := scaleMat (pPow p t) (identityMat r) r r
  have hTs := isModLattice_pPowTorsionPreimage p A B (succ t) r e hp hA hB
  have hTt := isModLattice_pPowTorsionPreimage p A B t r e hp hA hB
  have hT1 := isModLattice_pPowTorsionPreimage p A B one r e hp hA hB
  have hPhi : Γ ⊢[PRAAx] integralRect p Φ r r :=
    integralRect_scaleMat p (pPow p t) (identityMat r) r r hp
      (pPow_props p t hp).andE₁ (integralRect_identityMat p r hp)
  have hMaps : Γ ⊢[PRAAx] subModLattice p (imLattice p Ts Φ r r e) T1 r := by
    refine imLattice_universal p Ts Φ T1 r r e hp hT1.andE₁ ?_
    have hTsPhi : Γ ⊢[PRAAx] matEq (matMul Ts Φ r r r) (scaleMat (pPow p t) Ts r r) r r :=
      matEq_trans (scaleMat_mul_left (pPow p t) Ts (identityMat r) r r r)
        (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right Ts r r))
    have hPtTsInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p t) Ts r r) r r :=
      integralRect_scaleMat p (pPow p t) Ts r r hp (pPow_props p t hp).andE₁ hTs.andE₁.andE₁
    have hPtTsA : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (pPow p t) Ts r r) (localSmithInv p A r) r r r) r r :=
      integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
        (scaleMat_mul_right (pPow p t) Ts (localSmithInv p A r) r r r)
        (integralRect_scaleMat p (pPow p t) _ r r hp (pPow_props p t hp).andE₁ hTs.andE₂)
    have ht1 : Γ ⊢[PRAAx] t + one ≐ succ t := (add_succ t zero).eqTrans (congrSucc (add_zero t))
    have hPtTsB : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (pPow p one) (scaleMat (pPow p t) Ts r r) r r)
        (localSmithInv p B r) r r r) r r :=
      integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
        (matMul_congr_left (localSmithInv p B r) r r r (matEq_symm (scaleMat_mul_pPow_one hp one ht1)))
        (pPowTorsionPreimage_maps_into p A B (succ t) r e hp hA hB)
    have hToT1 := pPowTorsionPreimage_universal p A B (scaleMat (pPow p t) Ts r r) one r r e
      hp hA hB hPtTsInt hPtTsA hPtTsB
    exact integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
      (matMul_congr_left (localSmithInv p T1 r) r r r hTsPhi) hToT1
  have hBack : Γ ⊢[PRAAx] subModLattice p (preimageModLattice p Ts Φ B r r e) Tt r := by
    let P := preimageModLattice p Ts Φ B r r e
    have hP := isModLattice_preimageModLattice p Ts Φ B r r e hp hTs.andE₁ hB hPhi
    have hMapsP := preimageModLattice_maps_into p Ts Φ B r r e hp hTs.andE₁ hB hPhi
    have hPA : Γ ⊢[PRAAx] subModLattice p P A r :=
      subModLattice_trans hp hTs.andE₁.andE₁ hTs.andE₁.andE₂.andE₁ hP.andE₂ hTs.andE₂
    have hPPhi : Γ ⊢[PRAAx] matEq (scaleMat (pPow p t) P r r) (matMul P Φ r r r) r r :=
      matEq_symm (matEq_trans (scaleMat_mul_left (pPow p t) P (identityMat r) r r r)
        (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right P r r)))
    have hPB : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (pPow p t) P r r) (localSmithInv p B r) r r r) r r :=
      integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r)
        (matMul_congr_left (localSmithInv p B r) r r r hPPhi) hMapsP
    exact pPowTorsionPreimage_universal p A B P t r r e hp hA hB hP.andE₁.andE₁ hPA hPB
  exact relLen_le_of_mapsTo p Ts Tt T1 B Φ r r e hp hTs.andE₁ hTt.andE₁ hT1.andE₁ hB hPhi hMaps hBack

theorem relLen_pPowTorsionPreimage_le (p A B t r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] le (relLen p (pPowTorsionPreimage p A B t r e) B r e)
      (t * relLen p (pPowTorsionPreimage p A B one r e) B r e) := by
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let B₁ := Syn.shift B
  let r₁ := Syn.shift r; let e₁ := Syn.shift e
  let T1₁ := pPowTorsionPreimage p₁ A₁ B₁ one r₁ e₁
  let invB : BFm (n + 1) :=
    BFm.le (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁) B₁ r₁ e₁)
      ((var 0) * relLen p₁ T1₁ B₁ r₁ e₁)
  have hForm : formula invB =
      le (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁) B₁ r₁ e₁)
        ((var 0) * relLen p₁ T1₁ B₁ r₁ e₁) := rfl
  have hall : Γ ⊢[PRAAx] .all (formula invB) := by
    refine induction_of_formula invB hForm ?_ ?_
    · have h0 := pPowTorsionPreimage_zero p A B r e hp hA hB
      have hT0 := (isModLattice_pPowTorsionPreimage p A B zero r e hp hA hB).andE₁
      have hLen0 := relLen_eq_zero_of_sub hp hT0 hB h0.andE₁
      have hLe0 : Γ ⊢[PRAAx] le (relLen p (pPowTorsionPreimage p A B zero r e) B r e)
          (zero * relLen p (pPowTorsionPreimage p A B one r e) B r e) :=
        le_congr hLen0.eqSymm (zero_mul _).eqSymm (zero_le zero)
      simpa only [hForm, p₁, A₁, B₁, r₁, e₁, T1₁, subst_le, subst_relLen,
        subst_pPowTorsionPreimage, subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        PTm.subst_zero, PTm.subst_mul] using hLe0
    · let Δ := le (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁) B₁ r₁ e₁)
          ((var 0) * relLen p₁ T1₁ B₁ r₁ e₁) :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
      have hA₁ : Δ ⊢[PRAAx] isModLattice p₁ A₁ r₁ e₁ := by
        simpa only [p₁, A₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hA.shift.wk
      have hB₁ : Δ ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
        simpa only [p₁, B₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hB.shift.wk
      have hT0 := (isModLattice_pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁ hp₁ hA₁ hB₁).andE₁
      have hTs := (isModLattice_pPowTorsionPreimage p₁ A₁ B₁ (succ (var 0)) r₁ e₁ hp₁ hA₁ hB₁).andE₁
      have hTri : Δ ⊢[PRAAx] le (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (succ (var 0)) r₁ e₁) B₁ r₁ e₁)
          (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (succ (var 0)) r₁ e₁)
            (pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁) r₁ e₁ +
           relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁) B₁ r₁ e₁) :=
        relLen_trans p₁ _ _ B₁ r₁ e₁ hp₁ hTs hT0 hB₁
      have hStep := relLen_pPowTorsionPreimage_step p₁ A₁ B₁ (var 0) r₁ e₁ hp₁ hA₁ hB₁
      have hIH : Δ ⊢[PRAAx] le (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (var 0) r₁ e₁) B₁ r₁ e₁)
          ((var 0) * relLen p₁ T1₁ B₁ r₁ e₁) := Prf.hyp0
      have hAdd := add_le_add₂ hStep hIH
      have hMul : Δ ⊢[PRAAx] relLen p₁ T1₁ B₁ r₁ e₁ + (var 0) * relLen p₁ T1₁ B₁ r₁ e₁ ≐
          succ (var 0) * relLen p₁ T1₁ B₁ r₁ e₁ :=
        (add_comm _ _).eqTrans (succ_mul (var 0) (relLen p₁ T1₁ B₁ r₁ e₁)).eqSymm
      have hRes : Δ ⊢[PRAAx] le (relLen p₁ (pPowTorsionPreimage p₁ A₁ B₁ (succ (var 0)) r₁ e₁) B₁ r₁ e₁)
          (succ (var 0) * relLen p₁ T1₁ B₁ r₁ e₁) :=
        le_trans hTri (le_congr (.eqRefl _) hMul hAdd)
      simpa only [Δ, hForm, p₁, A₁, B₁, r₁, e₁, T1₁, subst_le, subst_relLen,
        subst_pPowTorsionPreimage, subst_one, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        PTm.subst_zero, PTm.subst_succ, PTm.subst_mul] using hRes
  simpa only [hForm, p₁, A₁, B₁, r₁, e₁, T1₁, subst_le, subst_relLen,
    subst_pPowTorsionPreimage, subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    PTm.subst_zero, PTm.subst_succ, PTm.subst_mul] using hall.allE t

/-! ### Section 3b: Constructive `0/1` Smith Diagonal Witness (`pTorsionWitnessMat`) -/

private def smithOneBitBody : PTm 2 :=
  isEq (natVal (fstT (var 1)) (cell (sndT (var 1)) (var 0) (var 0))) one

/-- `0/1` bit indicator testing `natVal p (cell S i i) = 1`. -/
def smithOneBit (p S i : PTm n) : PTm n :=
  isEq (natVal p (cell S i i)) one

ipra_subst smithOneBit [subst_isEq, subst_natVal, subst_cell, subst_one]

private theorem natVal_congr {p p' x x' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hx : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] natVal p x ≐ natVal p' x' := by
  ipra_congr (natVal (var 0) (var 1) : PTm 2) with [hp, hx] using [subst_natVal]

private theorem nthBitPos_congr (B : PTm 2) {param param' N N' idx idx' : PTm n}
    (hp : Γ ⊢[PRAAx] param ≐ param') (hN : Γ ⊢[PRAAx] N ≐ N') (hi : Γ ⊢[PRAAx] idx ≐ idx') :
    Γ ⊢[PRAAx] nthBitPos B param N idx ≐ nthBitPos B param' N' idx' := by
  ipra_congr (nthBitPos B (var 0) (var 1) (var 2) : PTm 3) with [hp, hN, hi] using [subst_nthBitPos]

private theorem inst2_smithOneBitBody (i p S : PTm n) :
    Γ ⊢[PRAAx] inst2 smithOneBitBody i (pairT p S) ≐ smithOneBit p S i := by
  simp only [smithOneBitBody, smithOneBit, inst2, subst_isEq, subst_natVal, subst_fstT,
    subst_sndT, subst_cell, subst_one, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact isEq_congr
    (natVal_congr (fst_pair p S) (cell_congr (snd_pair p S) (.eqRefl i) (.eqRefl i)))
    (.eqRefl one)

/-- Number of diagonal invariant factors of `(T ∩ B) · T⁻¹` with `natVal = 1`. -/
def pTorsionRank (p T B r : PTm n) : PTm n :=
  let W := interModLattice p T B r
  let M := matMul W (localSmithInv p T r) r r r
  bitSum smithOneBitBody (pairT p (smithS p M r r)) r

ipra_subst pTorsionRank
  [subst_bitSum, subst_pairT, subst_smithS, subst_matMul, subst_interModLattice, subst_localSmithInv]

private def pTorsionSelBody : PTm 3 :=
  let row := var 0; let col := var 1
  let param := fstT (var 2); let r := sndT (var 2)
  condVal (isEq col (nthBitPos smithOneBitBody param r row)) scalarOne scalarZero

/-- Constructive `(pTorsionRank × r)` `0/1` selector matrix picking rows where `natVal p S_{i,i} = 1`. -/
def pTorsionSelMat (p T B r : PTm n) : PTm n :=
  let W := interModLattice p T B r
  let M := matMul W (localSmithInv p T r) r r r
  let S := smithS p M r r
  table pTorsionSelBody (pTorsionRank p T B r) r (pairT (pairT p S) r)

ipra_subst pTorsionSelMat
  [subst_table, subst_pTorsionRank, subst_pairT, subst_smithS, subst_matMul, subst_interModLattice,
   subst_localSmithInv]

/-- Constructive `(pTorsionRank × r)` matrix of witness rows in `T` generating the `𝔽_p`-basis of
`T / (T ∩ B)` when `p · T ⊆ B`. -/
def pTorsionWitnessMat (p T B r : PTm n) : PTm n :=
  let W := interModLattice p T B r
  let M := matMul W (localSmithInv p T r) r r r
  matMul (pTorsionSelMat p T B r) (matMul (smithRinv p M r r) T r r r) (pTorsionRank p T B r) r r

ipra_subst pTorsionWitnessMat
  [subst_matMul, subst_pTorsionSelMat, subst_smithRinv, subst_localSmithInv,
   subst_interModLattice, subst_pTorsionRank]

private theorem smithOneBitBody_cases (p S N : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 smithOneBitBody (var 0) (Syn.shift (pairT p S)) ≐ zero) ⋎
      (inst2 smithOneBitBody (var 0) (Syn.shift (pairT p S)) ≐ one)) := by
  refine .allI (.impI ?_)
  let p₁ := Syn.shift p; let S₁ := Syn.shift S
  have hEq : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 smithOneBitBody (var 0) (Syn.shift (pairT p S)) ≐ smithOneBit p₁ S₁ (var 0) := by
    simpa only [p₁, S₁, Syn.shift, subst_pairT] using
      inst2_smithOneBitBody (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (var 0) p₁ S₁
  refine .orE (isEq_cases (natVal p₁ (cell S₁ (var 0) (var 0))) one) ?_ ?_
  · exact .orI₁ (hEq.wk.eqTrans Prf.hyp0)
  · exact .orI₂ (hEq.wk.eqTrans Prf.hyp0)

private theorem natVal_zero_or_one_of_le_one {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hxInt : Γ ⊢[PRAAx] integral p x) (hxNz : Γ ⊢[PRAAx] nonzero x)
    (hLe : Γ ⊢[PRAAx] zle (value p x) (ZT.ofNat one)) :
    Γ ⊢[PRAAx] (natVal p x ≐ zero) ⋎ (natVal p x ≐ one) := by
  have hnv := natVal_eq_value p x hp hxInt hxNz
  have hLeN : Γ ⊢[PRAAx] le (natVal p x) one :=
    le_of_zle_ofNat (zle_congr (zt_eq_symm hnv) (zt_eq_refl (ZT.ofNat one)) hLe)
  refine .orE (zero_or_succ (natVal p x)) (.orI₁ Prf.hyp0) ?_
  let Δ := (natVal p x ≐ succ (PTm.pred (natVal p x))) :: Γ
  have hkLe : Δ ⊢[PRAAx] le (succ (PTm.pred (natVal p x))) (succ zero) :=
    le_congr Prf.hyp0 (.eqRefl one) hLeN.wk
  have hp0 : Δ ⊢[PRAAx] PTm.pred (natVal p x) ≐ zero :=
    le_antisymm (by ipra_le sl hkLe) (zero_le _)
  exact .orI₂ (Prf.hyp0.eqTrans (congrSucc hp0))

private theorem pTorsionSelMat_integral (p T B r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (pTorsionSelMat p T B r) (pTorsionRank p T B r) r := by
  let d := pTorsionRank p T B r
  let Wm := interModLattice p T B r
  let M := matMul Wm (localSmithInv p T r) r r r
  let S := smithS p M r r
  let E := pTorsionSelMat p T B r
  refine integralRect_intro p E d r ?_
  let Δ := lt (var 0) (Syn.shift (Syn.shift r)) :: lt (var 1) (Syn.shift (Syn.shift d)) ::
    Γ.map (Fm.shift ∘ Fm.shift)
  let p₂ := Syn.shift (Syn.shift p)
  let T₂ := Syn.shift (Syn.shift T)
  let B₂ := Syn.shift (Syn.shift B)
  let S₂ := Syn.shift (Syn.shift S)
  let d₂ := Syn.shift (Syn.shift d)
  let r₂ := Syn.shift (Syn.shift r)
  let E₂ := Syn.shift (Syn.shift E)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_def, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hE_def : E₂ = table pTorsionSelBody d₂ r₂ (pairT (pairT p₂ S₂) r₂) := by
    simp only [E₂, E, d₂, d, r₂, p₂, T₂, B₂, S₂, M, Wm, S, Syn.shift, subst_pTorsionSelMat,
      subst_pTorsionRank, subst_smithS, subst_matMul, subst_interModLattice, subst_localSmithInv]
    rfl
  have hLook := table_lookup (Γ := Δ) pTorsionSelBody d₂ r₂ (pairT (pairT p₂ S₂) r₂)
    (var 1) (var 0) Prf.hyp1 Prf.hyp0
  rw [← hE_def] at hLook
  let pos := nthBitPos smithOneBitBody (pairT p₂ S₂) r₂ (var 1)
  have hCellEq : Δ ⊢[PRAAx] cell E₂ (var 1) (var 0) ≐
      condVal (isEq (var 0) pos) scalarOne scalarZero := by
    refine hLook.eqTrans ?_
    simp only [pTorsionSelBody, Syn.subst_var, subst_condVal, subst_isEq, subst_nthBitPos,
      subst_fstT, subst_sndT, subst_scalarOne, subst_scalarZero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact condVal_congr
      (isEq_congr (.eqRefl (var 0))
        (nthBitPos_congr smithOneBitBody (fst_pair _ _) (snd_pair _ _) (.eqRefl (var 1))))
      (.eqRefl scalarOne) (.eqRefl scalarZero)
  refine .orE (isEq_cases (var 0) pos) ?_ ?_
  · exact integral_congr (.eqRefl p₂) (hCellEq.wk.eqTrans (condVal_zero Prf.hyp0)).eqSymm
      (integral_zero p₂ hp₂.wk)
  · exact integral_congr (.eqRefl p₂) (hCellEq.wk.eqTrans (condVal_one Prf.hyp0)).eqSymm
      (integral_one p₂ hp₂.wk)

private theorem pTorsion_smith_diag_01 (p T B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hT : Γ ⊢[PRAAx] isModLattice p T r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hKill : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p one) T r r) B r) :
    let W := interModLattice p T B r
    let M := matMul W (localSmithInv p T r) r r r
    let S := smithS p M r r
    Γ ⊢[PRAAx] integralRect p M r r ⋏ nonzero (determinant M r) ⋏
      ZT.eq (value p (determinant M r)) (ZT.ofNat (relLen p T B r e)) ⋏
      .all (lt (var 0) (Syn.shift r) ⟶
        (natVal (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0)) ≐ zero) ⋎
        (natVal (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0)) ≐ one)) := by
  let W := interModLattice p T B r
  let M := matMul W (localSmithInv p T r) r r r
  let S := smithS p M r r
  have hW := isModLattice_interModLattice p T B r e hp hT hB
  have hMInt : Γ ⊢[PRAAx] integralRect p M r r := hW.andE₂.andE₁
  have hWT : Γ ⊢[PRAAx] matEq W (matMul M T r r r) r r :=
    subModLattice_factor hp hT.andE₁ hT.andE₂.andE₁
  have hDetW := congr_value p (determinant (matMul M T r r r) r) (determinant W r)
    hp hW.andE₁.andE₂.andE₁ (determinant_congr_matEq _ _ r (matEq_symm hWT))
  have hDetProd := congr_value p (multiply (determinant M r) (determinant T r))
    (determinant (matMul M T r r r) r) hp hDetW.andE₁ (rationalEq_symm (determinant_matMul M T r))
  have hMNz : Γ ⊢[PRAAx] nonzero (determinant M r) :=
    ((nonzero_multiply_iff (determinant M r) (determinant T r)).iffMp hDetProd.andE₁).andE₁
  have hDetMT := value_multiply p (determinant M r) (determinant T r) hp hMNz hT.andE₂.andE₁
  have hDetEq : Γ ⊢[PRAAx] ZT.eq (value p (determinant M r)) (ZT.ofNat (relLen p T B r e)) := by
    have hvL_T := toZ_modLen p T r e hp hT
    have hvL_W := toZ_modLen p W r e hp hW.andE₁
    have hvRel := natEq (relLen_add_inter p T B r e hp hT hB)
    refine ZT.derive ?_
    have eMT := ZT.toZ_eq hDetMT.andE₂
    have eProd := ZT.toZ_eq hDetProd.andE₂
    have eDetW := ZT.toZ_eq hDetW.andE₂
    have eLT := ZT.toZ_eq hvL_T
    have eLW := ZT.toZ_eq hvL_W
    rw [ZT.toZ_add] at eMT
    rw [Q.mk_add, map_add] at hvRel
    rw [ZT.toZ_ofNat]
    simp only [ZT.toZ_sub, ZT.toZ_ofNat] at eLT eLW
    dsimp only [W] at eDetW eLW hvRel
    linear_combination -eMT + eProd + eDetW - eLT + eLW - hvRel
  have hPTW : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p one) T r r) W r := by
    refine interModLattice_universal p T B (scaleMat (pPow p one) T r r) r hp
      hT.andE₁ hT.andE₂.andE₁ hB.andE₁ hB.andE₂.andE₁ ?_ hKill
    have hEqT : Γ ⊢[PRAAx] matEq (matMul (scaleMat (pPow p one) T r r) (localSmithInv p T r) r r r)
        (scaleMat (pPow p one) (identityMat r) r r) r r :=
      matEq_trans (scaleMat_mul_right (pPow p one) T (localSmithInv p T r) r r r)
        (scaleMat_congr_matEq (rationalEq_refl _)
          (localSmithInv_mul_right p T r hp hT.andE₁ hT.andE₂.andE₁))
    exact integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r) hEqT
      (integralRect_scaleMat p (pPow p one) (identityMat r) r r hp
        (pPow_props p one hp).andE₁ (integralRect_identityMat p r hp))
  let Q := matMul (scaleMat (pPow p one) T r r) (localSmithInv p W r) r r r
  let Q' := matMul (matMul (smithRinv p M r r) Q r r r) (smithLinv p M r r) r r r
  have hUL := local_smith_unimodular_left p M r r hp hMInt
  have hUR := local_smith_unimodular_right p M r r hp hMInt
  have hQ'Int : Γ ⊢[PRAAx] integralRect p Q' r r :=
    integralRect_matMul p _ (smithLinv p M r r) r r r hp
      (integralRect_matMul p (smithRinv p M r r) Q r r r hp hUR.andE₂.andE₁ hPTW)
      hUL.andE₂.andE₁
  have hQ'SEq : Γ ⊢[PRAAx] matEq (matMul Q' S r r r) (scaleMat (pPow p one) (identityMat r) r r) r r := by
    have hQM_eq : Γ ⊢[PRAAx] matEq (matMul Q M r r r) (scaleMat (pPow p one) (identityMat r) r r) r r := by
      have hQWT : Γ ⊢[PRAAx] matEq (matMul (matMul Q M r r r) T r r r)
          (matMul (scaleMat (pPow p one) (identityMat r) r r) T r r r) r r := by
        have h1 : Γ ⊢[PRAAx] matEq (matMul (matMul Q M r r r) T r r r) (matMul Q W r r r) r r :=
          matEq_trans (matMul_assoc Q M T r r r r) (matMul_congr_right Q r r r (matEq_symm hWT))
        have h2 : Γ ⊢[PRAAx] matEq (matMul Q W r r r) (scaleMat (pPow p one) T r r) r r :=
          matEq_symm (subModLattice_factor hp hW.andE₁.andE₁ hW.andE₁.andE₂.andE₁)
        have h3 : Γ ⊢[PRAAx] matEq (scaleMat (pPow p one) T r r)
            (matMul (scaleMat (pPow p one) (identityMat r) r r) T r r r) r r :=
          matEq_symm (matEq_trans (scaleMat_mul_right (pPow p one) (identityMat r) T r r r)
            (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left T r r)))
        exact matEq_trans h1 (matEq_trans h2 h3)
      have hMulTinv := matMul_congr_left (localSmithInv p T r) r r r hQWT
      have hTTinv := localSmithInv_mul_right p T r hp hT.andE₁ hT.andE₂.andE₁
      have hL : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul Q M r r r) T r r r) (localSmithInv p T r) r r r)
          (matMul Q M r r r) r r :=
        matEq_trans (matMul_assoc (matMul Q M r r r) T (localSmithInv p T r) r r r r)
          (matEq_trans (matMul_congr_right (matMul Q M r r r) r r r hTTinv) (matMul_id_right _ r r))
      have hR : Γ ⊢[PRAAx] matEq (matMul (matMul (scaleMat (pPow p one) (identityMat r) r r) T r r r)
            (localSmithInv p T r) r r r)
          (scaleMat (pPow p one) (identityMat r) r r) r r :=
        matEq_trans (matMul_assoc _ T (localSmithInv p T r) r r r r)
          (matEq_trans (matMul_congr_right _ r r r hTTinv) (matMul_id_right _ r r))
      exact matEq_trans (matEq_symm hL) (matEq_trans hMulTinv hR)
    have hFact := local_smith_factorization p M r r hp hMInt
    have hLinvL : Γ ⊢[PRAAx] matEq (matMul (smithLinv p M r r) (smithL p M r r) r r r) (identityMat r) r r :=
      hUL.andE₂.andE₂.andE₂
    have hRinvR : Γ ⊢[PRAAx] matEq (matMul (smithRinv p M r r) (smithR p M r r) r r r) (identityMat r) r r :=
      hUR.andE₂.andE₂.andE₂
    have hLinvS : Γ ⊢[PRAAx] matEq (matMul (smithLinv p M r r) S r r r) (matMul M (smithR p M r r) r r r) r r :=
      matEq_trans (matMul_congr_right (smithLinv p M r r) r r r hFact)
        (matEq_trans (matEq_symm (matMul_assoc (smithLinv p M r r)
            (matMul (smithL p M r r) M r r r) (smithR p M r r) r r r r))
          (matMul_congr_left (smithR p M r r) r r r
            (matEq_trans (matEq_symm (matMul_assoc (smithLinv p M r r) (smithL p M r r) M r r r r))
              (matEq_trans (matMul_congr_left M r r r hLinvL) (matMul_id_left M r r)))))
    have hStep1 : Γ ⊢[PRAAx] matEq (matMul Q' S r r r)
        (matMul (matMul (smithRinv p M r r) (matMul Q M r r r) r r r) (smithR p M r r) r r r) r r :=
      matEq_trans (matMul_assoc (matMul (smithRinv p M r r) Q r r r) (smithLinv p M r r) S r r r r)
        (matEq_trans (matMul_congr_right _ r r r hLinvS)
          (matEq_trans (matEq_symm (matMul_assoc (matMul (smithRinv p M r r) Q r r r) M (smithR p M r r) r r r r))
            (matMul_congr_left (smithR p M r r) r r r
              (matMul_assoc (smithRinv p M r r) Q M r r r r))))
    have hStep2 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (smithRinv p M r r) (matMul Q M r r r) r r r) (smithR p M r r) r r r)
        (scaleMat (pPow p one) (identityMat r) r r) r r :=
      matEq_trans
        (matMul_congr_left (smithR p M r r) r r r
          (matEq_trans (matMul_congr_right (smithRinv p M r r) r r r hQM_eq)
            (matEq_trans (scaleMat_mul_left (pPow p one) (smithRinv p M r r) (identityMat r) r r r)
              (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right (smithRinv p M r r) r r)))))
        (matEq_trans (scaleMat_mul_right (pPow p one) (smithRinv p M r r) (smithR p M r r) r r r)
          (scaleMat_congr_matEq (rationalEq_refl _) hRinvR))
    exact matEq_trans hStep1 hStep2
  have hSDiag : Γ ⊢[PRAAx] isRectDiagMat S r r := isDiagMat_smithS p M r hp hMInt
  have hSInt : Γ ⊢[PRAAx] integralRect p S r r := local_smith_integral p M r r hp hMInt
  have hSNzAll := (local_smith_square_nonzero_iff p M r hp hMInt).iffMp hMNz
  refine .andI hMInt (.andI hMNz (.andI hDetEq (.allI (.impI ?_))))
  let Δ := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  let i : PTm (n + 1) := var 0
  have hp₁ : Δ ⊢[PRAAx] prime (Syn.shift p) := by
    simpa only [Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hS₁ : Δ ⊢[PRAAx] integralRect (Syn.shift p) (Syn.shift S) (Syn.shift r) (Syn.shift r) := by
    simpa only [Fm.shift, subst_integralRect, Syn.shift] using hSInt.shift.wk
  have hQ'₁ : Δ ⊢[PRAAx] integralRect (Syn.shift p) (Syn.shift Q') (Syn.shift r) (Syn.shift r) := by
    simpa only [Fm.shift, subst_integralRect, Syn.shift] using hQ'Int.shift.wk
  have hSDiag₁ : Δ ⊢[PRAAx] isRectDiagMat (Syn.shift S) (Syn.shift r) (Syn.shift r) := by
    simpa only [Fm.shift, subst_isRectDiagMat, Syn.shift] using hSDiag.shift.wk
  have hQ'S₁ : Δ ⊢[PRAAx] matEq (matMul (Syn.shift Q') (Syn.shift S) (Syn.shift r) (Syn.shift r) (Syn.shift r))
      (scaleMat (pPow (Syn.shift p) one) (identityMat (Syn.shift r)) (Syn.shift r) (Syn.shift r))
      (Syn.shift r) (Syn.shift r) := by
    simpa only [Fm.shift, subst_matEq, subst_matMul, subst_scaleMat, subst_pPow,
      subst_identityMat, subst_one, Syn.shift] using hQ'SEq.shift.wk
  have hSNz₁ : Δ ⊢[PRAAx] nonzero (cell (Syn.shift S) i i) := by
    have hall_s : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
        nonzero (cell (Syn.shift (Syn.shift S)) (var 0) (var 0))) := by
      simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell,
        Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hSNzAll.shift.wk
    have hi_in : Δ ⊢[PRAAx] lt i (Syn.shift r) := Prf.hyp0
    have hinst := hall_s.allE i
    have hinst' : Δ ⊢[PRAAx] lt i (Syn.shift r) ⟶ nonzero (cell (Syn.shift S) i i) := by
      simpa only [i, Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using hinst
    exact Prf.impE hinst' hi_in
  have hS_cell_int : Δ ⊢[PRAAx] integral (Syn.shift p) (cell (Syn.shift S) i i) :=
    integralRect_at hS₁ Prf.hyp0 Prf.hyp0
  have hQ'_cell_int : Δ ⊢[PRAAx] integral (Syn.shift p) (cell (Syn.shift Q') i i) :=
    integralRect_at hQ'₁ Prf.hyp0 Prf.hyp0
  have hProdDiag := matMul_rectDiag_right_lt (Syn.shift Q') (Syn.shift S)
    (Syn.shift r) (Syn.shift r) (Syn.shift r) i i hSDiag₁ Prf.hyp0 Prf.hyp0 Prf.hyp0
  have hQ'S_at := matEq_at hQ'S₁ Prf.hyp0 Prf.hyp0
  have hId_at := RationalMatrixAlgebra.identityMat_at (Γ := Δ) (Syn.shift r) i i Prf.hyp0 Prf.hyp0
  have hSc_at := scaleMat_at (Γ := Δ) (pPow (Syn.shift p) one) (identityMat (Syn.shift r))
    (Syn.shift r) (Syn.shift r) i i Prf.hyp0 Prf.hyp0
  have hP1Eq : Δ ⊢[PRAAx] rationalEq (cell (scaleMat (pPow (Syn.shift p) one)
      (identityMat (Syn.shift r)) (Syn.shift r) (Syn.shift r)) i i) (pPow (Syn.shift p) one) :=
    rationalEq_trans (rationalEq_of_eq hSc_at)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
        (rationalEq_of_eq (hId_at.eqTrans (condVal_one (isEq_self i)))))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right (pPow (Syn.shift p) one)))
          (RationalArithmetic.recode_equal (pPow (Syn.shift p) one))))
  have hProdP1 : Δ ⊢[PRAAx] rationalEq
      (multiply (cell (Syn.shift Q') i i) (cell (Syn.shift S) i i)) (pPow (Syn.shift p) one) :=
    rationalEq_trans (rationalEq_symm hProdDiag) (rationalEq_trans hQ'S_at hP1Eq)
  have hpp := pPow_props (Syn.shift p) one hp₁
  have hcProd := congr_value (Syn.shift p)
    (multiply (cell (Syn.shift Q') i i) (cell (Syn.shift S) i i))
    (pPow (Syn.shift p) one) hp₁
    hpp.andE₂.andE₁ hProdP1
  have hQ'Nz := ((nonzero_multiply_iff _ _).iffMp hcProd.andE₁).andE₁
  have hMulVal := value_multiply (Syn.shift p) (cell (Syn.shift Q') i i) (cell (Syn.shift S) i i)
    hp₁ hQ'Nz hSNz₁
  have hQ'Val0 := atLeast_zero_of_integral hp₁ hQ'_cell_int
  have hSLe1 : Δ ⊢[PRAAx] zle (value (Syn.shift p) (cell (Syn.shift S) i i)) (ZT.ofNat one) := by
    have hvQ0 : Δ ⊢[PRAAx] zle (ZT.ofNat zero) (value (Syn.shift p) (cell (Syn.shift Q') i i)) :=
      Prf.impE hQ'Val0 hQ'Nz
    have hVSum : Δ ⊢[PRAAx] ZT.eq
        (value (Syn.shift p) (cell (Syn.shift Q') i i) + value (Syn.shift p) (cell (Syn.shift S) i i))
        (ZT.ofNat one) := by
      refine ZT.derive ?_
      have e1 := ZT.toZ_eq hMulVal.andE₂
      have e2 := ZT.toZ_eq hcProd.andE₂
      have e3 := ZT.toZ_eq hpp.andE₂.andE₂
      rw [ZT.toZ_add] at e1 ⊢
      linear_combination -e1 + e2 + e3
    have h0Add : Δ ⊢[PRAAx] zle (ZT.ofNat zero + value (Syn.shift p) (cell (Syn.shift S) i i))
        (ZT.ofNat one) :=
      zle_congr (zt_eq_refl _) hVSum (zle_add hvQ0 (zle_refl _))
    exact zle_congr (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, IPRA.Q.mk_zero, map_zero]; ring))
      (zt_eq_refl _) h0Add
  exact natVal_zero_or_one_of_le_one hp₁ hS_cell_int hSNz₁ hSLe1

theorem pTorsion_smith_witness (p T B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hT : Γ ⊢[PRAAx] isModLattice p T r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hKill : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p one) T r r) B r) :
    let d := pTorsionRank p T B r
    let W := pTorsionWitnessMat p T B r
    Γ ⊢[PRAAx] d ≐ relLen p T B r e ⋏
      integralRect p W d r ⋏
      integralRect p (matMul W (localSmithInv p T r) d r r) d r ⋏
      integralRect p (matMul (scaleMat (pPow p one) W d r) (localSmithInv p B r) d r r) d r := by
  let d := pTorsionRank p T B r
  let Wm := interModLattice p T B r
  let M := matMul Wm (localSmithInv p T r) r r r
  let S := smithS p M r r
  let E := pTorsionSelMat p T B r
  let Wmat := pTorsionWitnessMat p T B r
  have hDiag := pTorsion_smith_diag_01 p T B r e hp hT hB hKill
  have hMInt : Γ ⊢[PRAAx] integralRect p M r r := hDiag.andE₁
  have hMNz : Γ ⊢[PRAAx] nonzero (determinant M r) := hDiag.andE₂.andE₁
  have hDetRel : Γ ⊢[PRAAx] ZT.eq (value p (determinant M r)) (ZT.ofNat (relLen p T B r e)) :=
    hDiag.andE₂.andE₂.andE₁
  have hS01 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      (natVal (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0)) ≐ zero) ⋎
      (natVal (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0)) ≐ one)) := hDiag.andE₂.andE₂.andE₂
  have hSInt : Γ ⊢[PRAAx] integralRect p S r r := local_smith_integral p M r r hp hMInt
  have hSNzAll := (local_smith_square_nonzero_iff p M r hp hMInt).iffMp hMNz
  have hSumDet := (local_smith_square_det_val p M r hp hMInt hMNz).andE₂
  have hDiagSumEq : Γ ⊢[PRAAx] ZT.eq (diagValSum p S r) (ZT.ofNat d) := by
    let p₁ := Syn.shift p; let S₁ := Syn.shift S; let r₁ := Syn.shift r
    have hStepVal : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (pm Sm rm km : PTm m),
        (Δ ⊢[PRAAx] prime pm) → (Δ ⊢[PRAAx] integralRect pm Sm rm rm) →
        (Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift rm) ⟶ nonzero (cell (Syn.shift Sm) (var 0) (var 0)))) →
        (Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift rm) ⟶
          (natVal (Syn.shift pm) (cell (Syn.shift Sm) (var 0) (var 0)) ≐ zero) ⋎
          (natVal (Syn.shift pm) (cell (Syn.shift Sm) (var 0) (var 0)) ≐ one))) →
        (Δ ⊢[PRAAx] lt km rm) →
        (Δ ⊢[PRAAx] ZT.eq (value pm (cell Sm km km))
          (ZT.ofNat (inst2 smithOneBitBody km (pairT pm Sm)))) := by
      intro m Δ pm Sm rm km hpm hSm hNz h01 hlt
      have hNz_k : Δ ⊢[PRAAx] nonzero (cell Sm km km) := by
        have ha := hNz.allE km
        have ha' : Δ ⊢[PRAAx] lt km rm ⟶ nonzero (cell Sm km km) := by
          simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
            Syn.inst_zero, Syn.subst_inst_shift] using ha
        exact Prf.impE ha' hlt
      have hInt_k : Δ ⊢[PRAAx] integral pm (cell Sm km km) := integralRect_at hSm hlt hlt
      have h01_k : Δ ⊢[PRAAx] (natVal pm (cell Sm km km) ≐ zero) ⋎
          (natVal pm (cell Sm km km) ≐ one) := by
        have ha := h01.allE km
        have ha' : Δ ⊢[PRAAx] lt km rm ⟶
            (natVal pm (cell Sm km km) ≐ zero) ⋎ (natVal pm (cell Sm km km) ≐ one) := by
          simpa only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_natVal,
            subst_cell, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero,
            subst_one] using ha
        exact Prf.impE ha' hlt
      have hBitEq : Δ ⊢[PRAAx] inst2 smithOneBitBody km (pairT pm Sm) ≐ natVal pm (cell Sm km km) := by
        have hI := inst2_smithOneBitBody km pm Sm (Γ := Δ)
        refine .orE h01_k ?_ ?_
        · exact hI.wk.eqTrans ((isEq_congr Prf.hyp0 (.eqRefl one)).eqTrans
            ((isEq_of_ne (.impI (succ_ne_zero Prf.hyp0.eqSymm))).eqTrans Prf.hyp0.eqSymm))
        · exact hI.wk.eqTrans ((isEq_congr Prf.hyp0 (.eqRefl one)).eqTrans
            ((isEq_self one).eqTrans Prf.hyp0.eqSymm))
      exact zt_eq_trans (zt_eq_symm (natVal_eq_value pm (cell Sm km km) hpm hInt_k hNz_k))
        (ZT.derive (by simp only [ZT.toZ_ofNat]; rw [natEq hBitEq]))
    let indB : BFm (n + 1) :=
      BFm.imp (BFm.le (var 0) r₁)
        (BFm.eq ((diagValSum p₁ S₁ (var 0)).pos + zero)
          (bitSum smithOneBitBody (pairT p₁ S₁) (var 0) + (diagValSum p₁ S₁ (var 0)).neg))
    have hIndForm : formula indB =
        (le (var 0) r₁ ⟶ ZT.eq (diagValSum p₁ S₁ (var 0))
          (ZT.ofNat (bitSum smithOneBitBody (pairT p₁ S₁) (var 0)))) := rfl
    have hSubstEq : ∀ {m l : ℕ} (σ : Fin m → PTm l) (u v : ZT m),
        (ZT.eq u v).subst σ = ZT.eq (ZT.subst σ u) (ZT.subst σ v) := fun _ _ _ => by simp only [ZT.eq, ZT.subst, Fm.subst_eq, PTm.subst_add]
    have hall_ind : Γ ⊢[PRAAx] .all (formula indB) := by
      refine induction_of_formula indB hIndForm ?_ ?_
      · simp only [hIndForm, p₁, S₁, r₁, Fm.subst_imp, subst_le, hSubstEq, subst_diagValSum,
          ZT.subst_ofNat, subst_bitSum, subst_pairT, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, PTm.subst_zero]
        refine .impI ?_
        refine ZT.derive ?_
        rw [toZ_diagValSum_zero, ZT.toZ_ofNat, natEq (bitSum_zero smithOneBitBody (pairT p S)),
          Q.mk_zero, map_zero]
      · simp only [hIndForm, Fm.subst_imp, subst_le, hSubstEq, subst_diagValSum,
          ZT.subst_ofNat, subst_bitSum, subst_pairT, Syn.subst_var, Syn.repl_zero,
          PTm.subst_succ]
        simp only [p₁, S₁, r₁, subst_repl_shift]
        refine .impI ?_
        let Δ := le (succ (var 0)) (Syn.shift r) ::
          (le (var 0) (Syn.shift r) ⟶ ZT.eq (diagValSum (Syn.shift p) (Syn.shift S) (var 0))
            (ZT.ofNat (bitSum smithOneBitBody (pairT (Syn.shift p) (Syn.shift S)) (var 0)))) :: Γ.map Fm.shift
        have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift r) := Prf.hyp0
        have hle : Δ ⊢[PRAAx] le (var 0) (Syn.shift r) := le_of_lt hlt
        have hIH : Δ ⊢[PRAAx] ZT.eq (diagValSum (Syn.shift p) (Syn.shift S) (var 0))
            (ZT.ofNat (bitSum smithOneBitBody (pairT (Syn.shift p) (Syn.shift S)) (var 0))) :=
          Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) hle
        have hp₁ : Δ ⊢[PRAAx] prime (Syn.shift p) := by
          simpa only [Δ, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
        have hS₁ : Δ ⊢[PRAAx] integralRect (Syn.shift p) (Syn.shift S) (Syn.shift r) (Syn.shift r) := by
          simpa only [Δ, Fm.shift, subst_integralRect, Syn.shift] using hSInt.shift.wk.wk
        have hNz₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
            nonzero (cell (Syn.shift (Syn.shift S)) (var 0) (var 0))) := by
          simpa only [Δ, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_nonzero,
            subst_cell, Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using
            hSNzAll.shift.wk.wk
        have h01₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (Syn.shift r)) ⟶
            (natVal (Syn.shift (Syn.shift p)) (cell (Syn.shift (Syn.shift S)) (var 0) (var 0)) ≐ zero) ⋎
            (natVal (Syn.shift (Syn.shift p)) (cell (Syn.shift (Syn.shift S)) (var 0) (var 0)) ≐ one)) := by
          simpa only [Δ, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
            subst_lt, subst_natVal, subst_cell, Syn.subst_var, Syn.up_zero, subst_up_shift,
            subst_succ_eq_shift, PTm.subst_zero, subst_one] using hS01.shift.wk.wk
        have hStep := hStepVal (Syn.shift p) (Syn.shift S) (Syn.shift r) (var 0) hp₁ hS₁ hNz₁ h01₁ hlt
        refine ZT.derive ?_
        have eIH := ZT.toZ_eq hIH
        have eSt := ZT.toZ_eq hStep
        have eBit := natEq (bitSum_succ smithOneBitBody (pairT (Syn.shift p) (Syn.shift S)) (var 0) (Γ := Δ))
        rw [toZ_diagValSum_succ, ZT.toZ_ofNat, eBit]
        simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at eIH eSt ⊢
        linear_combination eIH + eSt
    have hInst : Γ ⊢[PRAAx] le r r ⟶
        ZT.eq (diagValSum p S r) (ZT.ofNat (bitSum smithOneBitBody (pairT p S) r)) := by
      simpa only [hIndForm, p₁, S₁, r₁, Fm.subst_imp, subst_le, hSubstEq, subst_diagValSum,
        ZT.subst_ofNat, subst_bitSum, subst_pairT, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hall_ind.allE r
    exact Prf.impE hInst (le_refl r)
  have hd_eq : Γ ⊢[PRAAx] d ≐ relLen p T B r e := by
    apply eq_of_zt_ofNat
    exact zt_eq_trans (zt_eq_symm hDiagSumEq) (zt_eq_trans (zt_eq_symm hSumDet) hDetRel)
  have hSelInt : Γ ⊢[PRAAx] integralRect p E d r := pTorsionSelMat_integral p T B r hp
  have hUR := local_smith_unimodular_right p M r r hp hMInt
  have hRinvInt : Γ ⊢[PRAAx] integralRect p (smithRinv p M r r) r r := hUR.andE₂.andE₁
  have hWmatInt : Γ ⊢[PRAAx] integralRect p Wmat d r :=
    integralRect_matMul p E (matMul (smithRinv p M r r) T r r r) d r r hp hSelInt
      (integralRect_matMul p (smithRinv p M r r) T r r r hp hRinvInt hT.andE₁)
  have hWT_eq : Γ ⊢[PRAAx] matEq (matMul Wmat (localSmithInv p T r) d r r)
      (matMul E (smithRinv p M r r) d r r) d r := by
    have hTTinv := localSmithInv_mul_right p T r hp hT.andE₁ hT.andE₂.andE₁
    exact matEq_trans
      (matMul_assoc E (matMul (smithRinv p M r r) T r r r) (localSmithInv p T r) d r r r)
      (matMul_congr_right E d r r
        (matEq_trans (matMul_assoc (smithRinv p M r r) T (localSmithInv p T r) r r r r)
          (matEq_trans (matMul_congr_right (smithRinv p M r r) r r r hTTinv)
            (matMul_id_right (smithRinv p M r r) r r))))
  have hWTInt : Γ ⊢[PRAAx] integralRect p (matMul Wmat (localSmithInv p T r) d r r) d r :=
    integralRect_congr_matEq p _ _ d r hp (wellFormedRect_matMul _ _ d r r) hWT_eq
      (integralRect_matMul p E (smithRinv p M r r) d r r hp hSelInt hRinvInt)
  have hWB_eq : Γ ⊢[PRAAx] matEq
      (matMul (scaleMat (pPow p one) Wmat d r) (localSmithInv p B r) d r r)
      (matMul (matMul Wmat (localSmithInv p T r) d r r)
        (matMul (scaleMat (pPow p one) T r r) (localSmithInv p B r) r r r) d r r) d r := by
    have hW_factor : Γ ⊢[PRAAx] matEq Wmat (matMul (matMul Wmat (localSmithInv p T r) d r r) T d r r) d r :=
      matEq_symm (matEq_trans (matMul_assoc Wmat (localSmithInv p T r) T d r r r)
        (matEq_trans (matMul_congr_right Wmat d r r
            (localSmithInv_mul_left p T r hp hT.andE₁ hT.andE₂.andE₁))
          (matMul_id_right Wmat d r)))
    have hpW : Γ ⊢[PRAAx] matEq (scaleMat (pPow p one) Wmat d r)
        (matMul (matMul Wmat (localSmithInv p T r) d r r) (scaleMat (pPow p one) T r r) d r r) d r :=
      matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) hW_factor)
        (matEq_symm (scaleMat_mul_left (pPow p one) (matMul Wmat (localSmithInv p T r) d r r) T d r r))
    exact matEq_trans (matMul_congr_left (localSmithInv p B r) d r r hpW)
      (matMul_assoc (matMul Wmat (localSmithInv p T r) d r r) (scaleMat (pPow p one) T r r)
        (localSmithInv p B r) d r r r)
  have hWBInt : Γ ⊢[PRAAx] integralRect p
      (matMul (scaleMat (pPow p one) Wmat d r) (localSmithInv p B r) d r r) d r :=
    integralRect_congr_matEq p _ _ d r hp (wellFormedRect_matMul _ _ d r r) hWB_eq
      (integralRect_matMul p _ _ d r r hp hWTInt hKill)
  exact .andI hd_eq (.andI hWmatInt (.andI hWTInt hWBInt))

theorem pTorsion_smith_witness_indep (p T B c r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hT : Γ ⊢[PRAAx] isModLattice p T r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hc : Γ ⊢[PRAAx] integralRect p c one (pTorsionRank p T B r))
    (hInB : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul c (pTorsionWitnessMat p T B r) one (pTorsionRank p T B r) r)
        (localSmithInv p B r) one r r) one r) :
    Γ ⊢[PRAAx] peDivRect p one c one (pTorsionRank p T B r) := by
  let d := pTorsionRank p T B r
  let Wm := interModLattice p T B r
  let M := matMul Wm (localSmithInv p T r) r r r
  let S := smithS p M r r
  let E := pTorsionSelMat p T B r
  let Wmat := pTorsionWitnessMat p T B r
  have hW := isModLattice_interModLattice p T B r e hp hT hB
  have hMInt : Γ ⊢[PRAAx] integralRect p M r r := hW.andE₂.andE₁
  have hWT : Γ ⊢[PRAAx] matEq Wm (matMul M T r r r) r r :=
    subModLattice_factor hp hT.andE₁ hT.andE₂.andE₁
  have hDetW := congr_value p (determinant (matMul M T r r r) r) (determinant Wm r)
    hp hW.andE₁.andE₂.andE₁ (determinant_congr_matEq _ _ r (matEq_symm hWT))
  have hDetProd := congr_value p (multiply (determinant M r) (determinant T r))
    (determinant (matMul M T r r r) r) hp hDetW.andE₁ (rationalEq_symm (determinant_matMul M T r))
  have hMNz : Γ ⊢[PRAAx] nonzero (determinant M r) :=
    ((nonzero_multiply_iff (determinant M r) (determinant T r)).iffMp hDetProd.andE₁).andE₁
  have hUL := local_smith_unimodular_left p M r r hp hMInt
  have hUR := local_smith_unimodular_right p M r r hp hMInt
  have hSInt : Γ ⊢[PRAAx] integralRect p S r r := local_smith_integral p M r r hp hMInt
  have hSDiag : Γ ⊢[PRAAx] isRectDiagMat S r r := isDiagMat_smithS p M r hp hMInt
  have hSNzAll := (local_smith_square_nonzero_iff p M r hp hMInt).iffMp hMNz
  have hSelInt : Γ ⊢[PRAAx] integralRect p E d r := pTorsionSelMat_integral p T B r hp
  have hWT_eq : Γ ⊢[PRAAx] matEq (matMul Wmat (localSmithInv p T r) d r r)
      (matMul E (smithRinv p M r r) d r r) d r := by
    have hTTinv := localSmithInv_mul_right p T r hp hT.andE₁ hT.andE₂.andE₁
    exact matEq_trans
      (matMul_assoc E (matMul (smithRinv p M r r) T r r r) (localSmithInv p T r) d r r r)
      (matMul_congr_right E d r r
        (matEq_trans (matMul_assoc (smithRinv p M r r) T (localSmithInv p T r) r r r r)
          (matEq_trans (matMul_congr_right (smithRinv p M r r) r r r hTTinv)
            (matMul_id_right (smithRinv p M r r) r r))))
  have hWTInt : Γ ⊢[PRAAx] integralRect p (matMul Wmat (localSmithInv p T r) d r r) d r :=
    integralRect_congr_matEq p _ _ d r hp (wellFormedRect_matMul _ _ d r r) hWT_eq
      (integralRect_matMul p E (smithRinv p M r r) d r r hp hSelInt hUR.andE₂.andE₁)
  have hInT : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul c Wmat one d r) (localSmithInv p T r) one r r) one r :=
    integralRect_congr_matEq p _ _ one r hp (wellFormedRect_matMul _ _ one r r)
      (matMul_assoc c Wmat (localSmithInv p T r) one d r r)
      (integralRect_matMul p c (matMul Wmat (localSmithInv p T r) d r r) one d r hp hc hWTInt)
  let u := matMul (matMul c Wmat one d r) (localSmithInv p Wm r) one r r
  have huInt : Γ ⊢[PRAAx] integralRect p u one r :=
    interModLattice_rect_universal p T B (matMul c Wmat one d r) one r hp
      hT.andE₁ hT.andE₂.andE₁ hB.andE₁ hB.andE₂.andE₁ hInT hInB
  let v := matMul u (smithLinv p M r r) one r r
  have hvInt : Γ ⊢[PRAAx] integralRect p v one r :=
    integralRect_matMul p u (smithLinv p M r r) one r r hp huInt hUL.andE₂.andE₁
  have hcEqvS : Γ ⊢[PRAAx] matEq (matMul c E one d r) (matMul v S one r r) one r := by
    have huW : Γ ⊢[PRAAx] matEq (matMul u Wm one r r) (matMul c Wmat one d r) one r :=
      matEq_trans (matMul_assoc (matMul c Wmat one d r) (localSmithInv p Wm r) Wm one r r r)
        (matEq_trans (matMul_congr_right (matMul c Wmat one d r) one r r
          (localSmithInv_mul_left p Wm r hp hW.andE₁.andE₁ hW.andE₁.andE₂.andE₁))
          (matMul_id_right (matMul c Wmat one d r) one r))
    let TR := matMul (localSmithInv p T r) (smithR p M r r) r r r
    have hMulTR := matMul_congr_left TR one r r huW
    have hLHS : Γ ⊢[PRAAx] matEq (matMul (matMul u Wm one r r) TR one r r) (matMul v S one r r) one r := by
      have hWTR : Γ ⊢[PRAAx] matEq (matMul Wm TR r r r) (matMul M (smithR p M r r) r r r) r r :=
        matEq_symm (matMul_assoc Wm (localSmithInv p T r) (smithR p M r r) r r r r)
      have hFact := local_smith_factorization p M r r hp hMInt
      have hLinvL := hUL.andE₂.andE₂.andE₂
      have hMR_S : Γ ⊢[PRAAx] matEq (matMul u (matMul M (smithR p M r r) r r r) one r r)
          (matMul v S one r r) one r := by
        have h1 : Γ ⊢[PRAAx] matEq (matMul u (matMul M (smithR p M r r) r r r) one r r)
            (matMul (matMul u (matMul (smithLinv p M r r) (smithL p M r r) r r r) one r r)
              (matMul M (smithR p M r r) r r r) one r r) one r :=
          matMul_congr_left _ one r r
            (matEq_trans (matEq_symm (matMul_id_right u one r))
              (matMul_congr_right u one r r (matEq_symm hLinvL)))
        have h2 : Γ ⊢[PRAAx] matEq
            (matMul (matMul u (matMul (smithLinv p M r r) (smithL p M r r) r r r) one r r)
              (matMul M (smithR p M r r) r r r) one r r)
            (matMul v (matMul (matMul (smithL p M r r) M r r r) (smithR p M r r) r r r) one r r) one r :=
          matEq_trans
            (matMul_congr_left _ one r r (matEq_symm (matMul_assoc u (smithLinv p M r r) (smithL p M r r) one r r r)))
            (matEq_trans (matMul_assoc v (smithL p M r r) (matMul M (smithR p M r r) r r r) one r r r)
              (matMul_congr_right v one r r
                (matEq_symm (matMul_assoc (smithL p M r r) M (smithR p M r r) r r r r))))
        exact matEq_trans h1 (matEq_trans h2 (matMul_congr_right v one r r (matEq_symm hFact)))
      exact matEq_trans (matMul_assoc u Wm TR one r r r)
        (matEq_trans (matMul_congr_right u one r r hWTR) hMR_S)
    have hRHS : Γ ⊢[PRAAx] matEq (matMul (matMul c Wmat one d r) TR one r r) (matMul c E one d r) one r := by
      have hTTinv := localSmithInv_mul_right p T r hp hT.andE₁ hT.andE₂.andE₁
      have hRinvR := hUR.andE₂.andE₂.andE₂
      have hBlock : Γ ⊢[PRAAx] matEq (matMul (matMul (smithRinv p M r r) T r r r) TR r r r)
          (identityMat r) r r :=
        matEq_trans (matMul_assoc (smithRinv p M r r) T TR r r r r)
          (matEq_trans (matMul_congr_right (smithRinv p M r r) r r r
              (matEq_trans (matEq_symm (matMul_assoc T (localSmithInv p T r) (smithR p M r r) r r r r))
                (matEq_trans (matMul_congr_left (smithR p M r r) r r r hTTinv)
                  (matMul_id_left (smithR p M r r) r r))))
            hRinvR)
      exact matEq_trans (matMul_assoc c Wmat TR one d r r)
        (matEq_trans (matMul_congr_right c one d r
            (matEq_trans (matMul_assoc E (matMul (smithRinv p M r r) T r r r) TR d r r r)
              (matEq_trans (matMul_congr_right E d r r hBlock) (matMul_id_right E d r))))
          (matEq_refl (matMul c E one d r) one r))
    exact matEq_trans (matEq_symm hRHS) (matEq_trans (matEq_symm hMulTR) hLHS)
  refine peDivRect_intro_atLeast p one c one d hp ?_
  let Δ := lt (var 0) (Syn.shift (Syn.shift d)) :: lt (var 1) (Syn.shift (Syn.shift one)) ::
    Γ.map (Fm.shift ∘ Fm.shift)
  let p₂ := Syn.shift (Syn.shift p)
  let T₂ := Syn.shift (Syn.shift T)
  let B₂ := Syn.shift (Syn.shift B)
  let d₂ := Syn.shift (Syn.shift d)
  let r₂ := Syn.shift (Syn.shift r)
  let M₂ := Syn.shift (Syn.shift M)
  let S₂ := Syn.shift (Syn.shift S)
  let E₂ := Syn.shift (Syn.shift E)
  let c₂ := Syn.shift (Syn.shift c)
  let v₂ := Syn.shift (Syn.shift v)
  let i : PTm (n + 2) := var 1
  let a : PTm (n + 2) := var 0
  have hiLt1 : Δ ⊢[PRAAx] lt i (succ zero) := by
    simpa only [Δ, i, Syn.shift, subst_one] using (Prf.hyp1 : Δ ⊢[PRAAx] lt i (Syn.shift (Syn.shift one)))
  have hi0 : Δ ⊢[PRAAx] i ≐ zero :=
    le_antisymm (by ipra_le sl hiLt1) (zero_le i)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_def, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hS₂ : Δ ⊢[PRAAx] integralRect p₂ S₂ r₂ r₂ := by
    simpa only [Δ, p₂, S₂, r₂, Fm.shift, List.map_map, Function.comp_def, subst_integralRect,
      Syn.shift] using hSInt.shift.shift.wk.wk
  have hSDiag₂ : Δ ⊢[PRAAx] isRectDiagMat S₂ r₂ r₂ := by
    simpa only [Δ, S₂, r₂, Fm.shift, List.map_map, Function.comp_def, subst_isRectDiagMat,
      Syn.shift] using hSDiag.shift.shift.wk.wk
  have hv₂ : Δ ⊢[PRAAx] integralRect p₂ v₂ one r₂ := by
    simpa only [Δ, p₂, v₂, r₂, Fm.shift, List.map_map, Function.comp_def, subst_integralRect,
      subst_one, Syn.shift] using hvInt.shift.shift.wk.wk
  have hcEqvS₂ : Δ ⊢[PRAAx] matEq (matMul c₂ E₂ one d₂ r₂) (matMul v₂ S₂ one r₂ r₂) one r₂ := by
    simpa only [Δ, c₂, E₂, d₂, r₂, v₂, S₂, Fm.shift, List.map_map, Function.comp_def, subst_matEq,
      subst_matMul, subst_one, Syn.shift] using hcEqvS.shift.shift.wk.wk
  have hSNz₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₂) ⟶
      nonzero (cell (Syn.shift S₂) (var 0) (var 0))) := by
    simpa only [Δ, S₂, r₂, Fm.shift, List.map_map, Function.comp_def, Fm.subst_all, Fm.subst_imp,
      subst_lt, subst_nonzero, subst_cell, Syn.subst_var, Syn.up_zero, subst_up_shift,
      subst_succ_eq_shift] using hSNzAll.shift.shift.wk.wk
  have hBits : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₂) ⟶
      (inst2 smithOneBitBody (var 0) (Syn.shift (pairT p₂ S₂)) ≐ zero) ⋎
      (inst2 smithOneBitBody (var 0) (Syn.shift (pairT p₂ S₂)) ≐ one)) :=
    smithOneBitBody_cases p₂ S₂ r₂
  have hd_def₂ : d₂ = bitSum smithOneBitBody (pairT p₂ S₂) r₂ := by
    simp only [d₂, d, p₂, T₂, B₂, S₂, M₂, M, Wm, S, r₂, Syn.shift, subst_pTorsionRank, subst_bitSum,
      subst_pairT, subst_smithS, subst_matMul, subst_interModLattice, subst_localSmithInv]
    rfl
  have haLtBit : Δ ⊢[PRAAx] lt a (bitSum smithOneBitBody (pairT p₂ S₂) r₂) := by
    rw [← hd_def₂]; exact Prf.hyp0
  have hPosSpec := nthBitPos_spec smithOneBitBody (pairT p₂ S₂) r₂ a hBits haLtBit
  let pos := nthBitPos smithOneBitBody (pairT p₂ S₂) r₂ a
  have hPosLt : Δ ⊢[PRAAx] lt pos r₂ := hPosSpec.andE₁
  have hBitOne : Δ ⊢[PRAAx] inst2 smithOneBitBody pos (pairT p₂ S₂) ≐ one := hPosSpec.andE₂.andE₂
  have hNatValOne : Δ ⊢[PRAAx] natVal p₂ (cell S₂ pos pos) ≐ one :=
    eq_of_isEq_one ((inst2_smithOneBitBody pos p₂ S₂).eqSymm.eqTrans hBitOne)
  have hSposInt : Δ ⊢[PRAAx] integral p₂ (cell S₂ pos pos) := integralRect_at hS₂ hPosLt hPosLt
  have hSposNz : Δ ⊢[PRAAx] nonzero (cell S₂ pos pos) := by
    have h1 := hSNz₂.allE pos
    have h2 : Δ ⊢[PRAAx] lt pos r₂ ⟶ nonzero (cell S₂ pos pos) := by
      simpa only [Fm.subst_imp, subst_lt, subst_nonzero, subst_cell, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using h1
    exact Prf.impE h2 hPosLt
  have hSposVal : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (cell S₂ pos pos) := by
    have hnv := natVal_eq_value p₂ (cell S₂ pos pos) hp₂ hSposInt hSposNz
    have hEq1 : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat one) (value p₂ (cell S₂ pos pos)) :=
      zt_eq_trans (ZT.derive (by simp only [ZT.toZ_ofNat]; rw [natEq hNatValOne.eqSymm])) hnv
    refine .impI ?_
    exact zle_congr (zt_eq_refl _) hEq1.wk (zle_refl _)
  have hvposAt0 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat zero) (cell v₂ zero pos) :=
    atLeast_zero_of_integral hp₂ (integralRect_at hv₂ (zero_lt_succ zero) hPosLt)
  have hProdAt1 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one)
      (multiply (cell v₂ zero pos) (cell S₂ pos pos)) := by
    have hm := atLeast_multiply hp₂ hvposAt0 hSposVal
    exact atLeast_mono (zle_congr (zt_eq_refl _)
      (zt_eq_symm (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring)))
      (zle_refl _)) hm
  have hvS_diag := matMul_rectDiag_right_lt v₂ S₂ one r₂ r₂ zero pos
    hSDiag₂ (zero_lt_succ zero) hPosLt hPosLt
  have hcEvS_at := matEq_at hcEqvS₂ (zero_lt_succ zero) hPosLt
  have hCE_at1 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (cell (matMul c₂ E₂ one d₂ r₂) zero pos) :=
    atLeast_of_rationalEq hp₂ (rationalEq_trans hcEvS_at hvS_diag) hProdAt1
  have hCE_c : Δ ⊢[PRAAx] rationalEq (cell (matMul c₂ E₂ one d₂ r₂) zero pos) (cell c₂ zero a) := by
    have hEmb := matMul_cell_embedding c₂ E₂ one d₂ r₂ zero pos (zero_lt_succ zero) hPosLt
    have hE_def₂ : E₂ = table pTorsionSelBody d₂ r₂ (pairT (pairT p₂ S₂) r₂) := by
      simp only [E₂, E, d₂, d, r₂, p₂, T₂, B₂, S₂, M, Wm, S, Syn.shift, subst_pTorsionSelMat,
        subst_pTorsionRank, subst_smithS, subst_matMul, subst_interModLattice, subst_localSmithInv]
      rfl
    have hSingle : Δ ⊢[PRAAx] GaussianRationalFiniteSum.sum scalarBody d₂ (scalarData (matrix c₂ one d₂) (matrix E₂ d₂ r₂) zero pos) ≐
        embed (cell c₂ zero a) := by
      refine qsum_single_term scalarBody d₂ a
        (scalarData (matrix c₂ one d₂) (matrix E₂ d₂ r₂) zero pos)
        (embed (cell c₂ zero a)) Prf.hyp0 (embed_canonical _) ?_ ?_
      · have hSBody := scalar_body_at (Γ := Δ) (matrix c₂ one d₂) (matrix E₂ d₂ r₂) zero pos a
        have hMc := matrix_lookup (Γ := Δ) c₂ one d₂ zero a (zero_lt_succ zero) Prf.hyp0
        have hME := matrix_lookup E₂ d₂ r₂ a pos Prf.hyp0 hPosLt
        have hLookE := table_lookup (Γ := Δ) pTorsionSelBody d₂ r₂ (pairT (pairT p₂ S₂) r₂)
          a pos Prf.hyp0 hPosLt
        rw [← hE_def₂] at hLookE
        have hEap : Δ ⊢[PRAAx] cell E₂ a pos ≐ scalarOne := by
          refine hLookE.eqTrans ?_
          simp only [pTorsionSelBody, Syn.subst_var, subst_condVal, subst_isEq, subst_nthBitPos,
            subst_fstT, subst_sndT, subst_scalarOne, subst_scalarZero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hPosEq : Δ ⊢[PRAAx] nthBitPos smithOneBitBody (fstT (pairT (pairT p₂ S₂) r₂))
              (sndT (pairT (pairT p₂ S₂) r₂)) a ≐ pos :=
            nthBitPos_congr smithOneBitBody (fst_pair _ _) (snd_pair _ _) (.eqRefl a)
          exact (condVal_congr (isEq_congr (.eqRefl pos) hPosEq) (.eqRefl scalarOne) (.eqRefl scalarZero)).eqTrans
            (condVal_one (isEq_self pos))
        have hEmbE : Δ ⊢[PRAAx] embed (cell E₂ a pos) ≐ GaussianRationalReciprocal.qone :=
          (embed_congr hEap).eqTrans embed_one
        exact hSBody.eqTrans ((qmul_congr hMc (hME.eqTrans hEmbE)).eqTrans
          (qmul_one_right (embed (cell c₂ zero a)) (embed_canonical _)))
      · refine .allI (.impI (.impI ?_))
        let Δ₁ := neg (var 0 ≐ Syn.shift a) :: lt (var 0) (Syn.shift d₂) :: Δ.map Fm.shift
        let b : PTm (n + 3) := var 0
        let a' := Syn.shift a; let d₃ := Syn.shift d₂; let r₃ := Syn.shift r₂
        let p₃ := Syn.shift p₂; let S₃ := Syn.shift S₂; let E₃ := Syn.shift E₂; let c₃ := Syn.shift c₂
        let pos' := Syn.shift pos
        have hpos' : pos' = nthBitPos smithOneBitBody (pairT p₃ S₃) r₃ a' := by
          simp only [pos', pos, a', p₃, S₃, r₃, Syn.shift, subst_nthBitPos, subst_pairT]
        let pos_b := nthBitPos smithOneBitBody (pairT p₃ S₃) r₃ b
        have hBits₃ : Δ₁ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₃) ⟶
            (inst2 smithOneBitBody (var 0) (Syn.shift (pairT p₃ S₃)) ≐ zero) ⋎
            (inst2 smithOneBitBody (var 0) (Syn.shift (pairT p₃ S₃)) ≐ one)) :=
          smithOneBitBody_cases p₃ S₃ r₃
        have haLtBit₃ : Δ₁ ⊢[PRAAx] lt a' (bitSum smithOneBitBody (pairT p₃ S₃) r₃) := by
          simpa only [a', p₃, S₃, r₃, Fm.shift, subst_lt, subst_bitSum, subst_pairT, Syn.shift] using
            haLtBit.shift.wk.wk
        have hbLtBit₃ : Δ₁ ⊢[PRAAx] lt b (bitSum smithOneBitBody (pairT p₃ S₃) r₃) := by
          have hd_def₃ : d₃ = bitSum smithOneBitBody (pairT p₃ S₃) r₃ := by
            simp only [d₃, hd_def₂, p₃, S₃, r₃, Syn.shift, subst_bitSum, subst_pairT]
          rw [← hd_def₃]; exact Prf.hyp1
        have hPosNe : Δ₁ ⊢[PRAAx] neg (pos' ≐ pos_b) := by
          have lt_of_le_ne : ∀ {m : ℕ} {Δ₀ : List (Fm PTm m)} {x y : PTm m},
              (Δ₀ ⊢[PRAAx] le x y) → (Δ₀ ⊢[PRAAx] neg (x ≐ y)) → (Δ₀ ⊢[PRAAx] lt x y) := by
            intro m Δ₀ x y hle hne
            have heqAdd := eq_add_of_le hle
            refine .orE (zero_or_succ (PTm.monus y x)) ?_ ?_
            · exact .botE _ (.impE hne.wk
                (heqAdd.wk.eqTrans ((congrAdd (.eqRefl x) Prf.hyp0).eqTrans (add_zero x))).eqSymm)
            · have hy_eq : ((PTm.monus y x ≐ succ (PTm.pred (PTm.monus y x))) :: Δ₀) ⊢[PRAAx]
                  y ≐ succ (x + PTm.pred (PTm.monus y x)) :=
                heqAdd.wk.eqTrans ((congrAdd (.eqRefl x) Prf.hyp0).eqTrans (add_succ x _))
              exact le_congr (.eqRefl (succ x)) ((succ_add x _).eqTrans hy_eq.eqSymm) (le_add_right (succ x) _)
          refine .orE (le_total b a') ?_ ?_
          · have hlt_ba : (le b a' :: Δ₁) ⊢[PRAAx] lt b a' :=
              lt_of_le_ne Prf.hyp0 (Prf.hyp1 : (le b a' :: Δ₁) ⊢[PRAAx] _)
            have hMono := nthBitPos_strict_mono smithOneBitBody (pairT p₃ S₃) r₃ b a'
              hBits₃.wk hlt_ba haLtBit₃.wk
            rw [← hpos'] at hMono
            exact .impI (lt_irrefl pos_b Fm.bot (lt_congr (.eqRefl pos_b) Prf.hyp0 hMono.wk))
          · have hne_ab : Δ₁ ⊢[PRAAx] neg (a' ≐ b) := .impI (.impE Prf.hyp1 Prf.hyp0.eqSymm)
            have hlt_ab : (le a' b :: Δ₁) ⊢[PRAAx] lt a' b := lt_of_le_ne Prf.hyp0 hne_ab.wk
            have hMono := nthBitPos_strict_mono smithOneBitBody (pairT p₃ S₃) r₃ a' b
              hBits₃.wk hlt_ab hbLtBit₃.wk
            rw [← hpos'] at hMono
            exact .impI (lt_irrefl pos_b Fm.bot (lt_congr Prf.hyp0 (.eqRefl pos_b) hMono.wk))
        have hPosLt₃ : Δ₁ ⊢[PRAAx] lt pos' r₃ := by
          simpa only [pos', r₃, Fm.shift, subst_lt, Syn.shift] using hPosLt.shift.wk.wk
        have hE_def₃ : E₃ = table pTorsionSelBody d₃ r₃ (pairT (pairT p₃ S₃) r₃) := by
          simp only [E₃, E₂, E, d₃, d₂, d, r₃, r₂, p₃, p₂, T₂, B₂, S₃, S₂, M, Wm, S, Syn.shift,
            subst_pTorsionSelMat, subst_pTorsionRank, subst_smithS, subst_matMul,
            subst_interModLattice, subst_localSmithInv]
          rfl
        have hLookE₃ := table_lookup (Γ := Δ₁) pTorsionSelBody d₃ r₃ (pairT (pairT p₃ S₃) r₃)
          b pos' Prf.hyp1 hPosLt₃
        rw [← hE_def₃] at hLookE₃
        have hEbp0 : Δ₁ ⊢[PRAAx] cell E₃ b pos' ≐ scalarZero := by
          refine hLookE₃.eqTrans ?_
          simp only [pTorsionSelBody, Syn.subst_var, subst_condVal, subst_isEq, subst_nthBitPos,
            subst_fstT, subst_sndT, subst_scalarOne, subst_scalarZero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hPosB : Δ₁ ⊢[PRAAx] nthBitPos smithOneBitBody (fstT (pairT (pairT p₃ S₃) r₃))
              (sndT (pairT (pairT p₃ S₃) r₃)) b ≐ pos_b :=
            nthBitPos_congr smithOneBitBody (fst_pair _ _) (snd_pair _ _) (.eqRefl b)
          have hBitZ : Δ₁ ⊢[PRAAx] isEq pos' (nthBitPos smithOneBitBody
              (fstT (pairT (pairT p₃ S₃) r₃)) (sndT (pairT (pairT p₃ S₃) r₃)) b) ≐ zero :=
            (isEq_congr (.eqRefl pos') hPosB).eqTrans (isEq_of_ne hPosNe)
          exact condVal_zero hBitZ
        have hSBody₃ := scalar_body_at (Γ := Δ₁) (matrix c₃ one d₃) (matrix E₃ d₃ r₃) zero pos' b
        have hMc₃ := matrix_lookup (Γ := Δ₁) c₃ one d₃ zero b (zero_lt_succ zero) Prf.hyp1
        have hME₃ := matrix_lookup E₃ d₃ r₃ b pos' Prf.hyp1 hPosLt₃
        have hEmb0 : Δ₁ ⊢[PRAAx] embed (cell E₃ b pos') ≐ qzero :=
          (embed_congr hEbp0).eqTrans embed_zero
        have hTerm0 : Δ₁ ⊢[PRAAx]
            inst2 scalarBody b (scalarData (matrix c₃ one d₃) (matrix E₃ d₃ r₃) zero pos') ≐ qzero :=
          hSBody₃.eqTrans ((qmul_congr hMc₃ (hME₃.eqTrans hEmb0)).eqTrans (qmul_zero_right _))
        simpa only [Δ₁, b, pos', c₃, d₃, E₃, r₃, Syn.shift, subst_scalarData, subst_matrix,
          PTm.subst_zero, subst_one] using hTerm0
    exact (embed_eq_iff (cell (matMul c₂ E₂ one d₂ r₂) zero pos) (cell c₂ zero a)).iffMp
      (hEmb.eqTrans hSingle)
  have hciAt1 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (cell c₂ i a) :=
    atLeast_of_rationalEq hp₂ (rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl c₂) hi0 (.eqRefl a)))
      (rationalEq_symm hCE_c)) hCE_at1
  simpa only [Δ, p₂, c₂, i, a, Syn.shift, subst_one] using hciAt1

/-! ### Section 3c: General Torsion-Relation Length Bounds (`relLen_le_of_relations`) -/

/-- Prime-torsion relation property on `(A, B)` at bound `m`:
any `(m + 1) × r` matrix `W` of vectors in `A` (`W · A⁻¹` integral) killed by `p` modulo `B`
(`(p · W) · B⁻¹` integral) admits a `1 × (m + 1)` integral row `c` with `c · W` in `B` and
not all entries of `c` divisible by `p` (`¬ peDivRect p one c one (m + 1)`). -/
def hasPrimeTorsionRelation (p A B m r : PTm n) : Fm PTm n :=
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let B₁ := Syn.shift B
  let m₁ := Syn.shift m; let r₁ := Syn.shift r; let k₁ := succ m₁
  let p₂ := Syn.shift p₁; let B₂ := Syn.shift B₁
  let m₂ := Syn.shift m₁; let r₂ := Syn.shift r₁; let k₂ := succ m₂
  let W₁ : PTm (n + 1) := var 0
  let c₂ : PTm (n + 2) := var 0
  let W₂ : PTm (n + 2) := var 1
  .all (
    (integralRect p₁ W₁ k₁ r₁ ⋏
     integralRect p₁ (matMul W₁ (localSmithInv p₁ A₁ r₁) k₁ r₁ r₁) k₁ r₁ ⋏
     integralRect p₁ (matMul (scaleMat (pPow p₁ one) W₁ k₁ r₁) (localSmithInv p₁ B₁ r₁) k₁ r₁ r₁) k₁ r₁) ⟶
    .ex (
      integralRect p₂ c₂ one k₂ ⋏
      integralRect p₂ (matMul (matMul c₂ W₂ one k₂ r₂) (localSmithInv p₂ B₂ r₂) one r₂ r₂) one r₂ ⋏
      neg (peDivRect p₂ one c₂ one k₂)))

@[simp] theorem subst_hasPrimeTorsionRelation {l : ℕ} (σ : Fin n → PTm l)
    (p A B m r : PTm n) :
    (hasPrimeTorsionRelation p A B m r).subst σ =
      hasPrimeTorsionRelation (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ B)
        (Syn.subst σ m) (Syn.subst σ r) := by
  simp only [hasPrimeTorsionRelation, Fm.subst_all, Fm.subst_imp, Fm.subst_and, Fm.subst_ex,
    subst_neg, subst_integralRect, subst_matMul, subst_localSmithInv, subst_scaleMat,
    subst_pPow, subst_peDivRect, PTm.subst_zero, PTm.subst_succ, subst_one, Syn.up_zero, Syn.up_one,
    Syn.shift_var, Fin.succ_zero_eq_one, Syn.subst_var, subst_up_shift]

theorem hasPrimeTorsionRelation_mono_left (p A₁ A₂ B m r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA₁ : Γ ⊢[PRAAx] isModLattice p A₁ r e) (hA₂ : Γ ⊢[PRAAx] isModLattice p A₂ r e)
    (hSub : Γ ⊢[PRAAx] subModLattice p A₁ A₂ r)
    (hRel : Γ ⊢[PRAAx] hasPrimeTorsionRelation p A₂ B m r) :
    Γ ⊢[PRAAx] hasPrimeTorsionRelation p A₁ B m r := by
  refine .allI (.impI ?_)
  let W₁ : PTm (n + 1) := var 0
  let p₁ := Syn.shift p; let A₁₁ := Syn.shift A₁; let A₂₁ := Syn.shift A₂
  let B₁ := Syn.shift B; let m₁ := Syn.shift m; let r₁ := Syn.shift r; let k₁ := succ m₁
  let Δ := (integralRect p₁ W₁ k₁ r₁ ⋏
      integralRect p₁ (matMul W₁ (localSmithInv p₁ A₁₁ r₁) k₁ r₁ r₁) k₁ r₁ ⋏
      integralRect p₁ (matMul (scaleMat (pPow p₁ one) W₁ k₁ r₁) (localSmithInv p₁ B₁ r₁) k₁ r₁ r₁) k₁ r₁) ::
    Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hA₁_1 : Δ ⊢[PRAAx] isModLattice p₁ A₁₁ r₁ (Syn.shift e) := by
    simpa only [p₁, A₁₁, r₁, Fm.shift, subst_isModLattice, Syn.shift] using hA₁.shift.wk
  have hA₂_1 : Δ ⊢[PRAAx] isModLattice p₁ A₂₁ r₁ (Syn.shift e) := by
    simpa only [p₁, A₂₁, r₁, Fm.shift, subst_isModLattice, Syn.shift] using hA₂.shift.wk
  have hSub₁ : Δ ⊢[PRAAx] subModLattice p₁ A₁₁ A₂₁ r₁ := by
    simpa only [p₁, A₁₁, A₂₁, r₁, Fm.shift, subst_subModLattice, Syn.shift] using hSub.shift.wk
  have hW_int : Δ ⊢[PRAAx] integralRect p₁ W₁ k₁ r₁ := Prf.hyp0.andE₁
  have hW_A1 : Δ ⊢[PRAAx] integralRect p₁ (matMul W₁ (localSmithInv p₁ A₁₁ r₁) k₁ r₁ r₁) k₁ r₁ :=
    Prf.hyp0.andE₂.andE₁
  have hW_B : Δ ⊢[PRAAx] integralRect p₁ (matMul (scaleMat (pPow p₁ one) W₁ k₁ r₁)
      (localSmithInv p₁ B₁ r₁) k₁ r₁ r₁) k₁ r₁ :=
    Prf.hyp0.andE₂.andE₂
  have hW_A2 : Δ ⊢[PRAAx] integralRect p₁ (matMul W₁ (localSmithInv p₁ A₂₁ r₁) k₁ r₁ r₁) k₁ r₁ := by
    have hFac : Δ ⊢[PRAAx] matEq A₁₁ (matMul (matMul A₁₁ (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁) A₂₁ r₁ r₁ r₁) r₁ r₁ :=
      subModLattice_factor hp₁ hA₂_1.andE₁ hA₂_1.andE₂.andE₁
    have hEq : Δ ⊢[PRAAx] matEq (matMul W₁ (localSmithInv p₁ A₂₁ r₁) k₁ r₁ r₁)
        (matMul (matMul W₁ (localSmithInv p₁ A₁₁ r₁) k₁ r₁ r₁)
          (matMul A₁₁ (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁) k₁ r₁ r₁) k₁ r₁ := by
      have hA1inv : Δ ⊢[PRAAx] matEq (matMul (localSmithInv p₁ A₁₁ r₁) A₁₁ r₁ r₁ r₁) (identityMat r₁) r₁ r₁ :=
        localSmithInv_mul_left p₁ A₁₁ r₁ hp₁ hA₁_1.andE₁ hA₁_1.andE₂.andE₁
      have hA1A2 := matMul_congr_left (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁ hFac
      have hBlk : Δ ⊢[PRAAx] matEq (matMul (localSmithInv p₁ A₁₁ r₁)
            (matMul A₁₁ (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁) r₁ r₁ r₁)
          (localSmithInv p₁ A₂₁ r₁) r₁ r₁ :=
        matEq_trans (matEq_symm (matMul_assoc (localSmithInv p₁ A₁₁ r₁) A₁₁ (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁ r₁))
          (matEq_trans (matMul_congr_left (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁ hA1inv)
            (matMul_id_left (localSmithInv p₁ A₂₁ r₁) r₁ r₁))
      exact matEq_trans (matMul_congr_right W₁ k₁ r₁ r₁ (matEq_symm hBlk))
        (matEq_symm (matMul_assoc W₁ (localSmithInv p₁ A₁₁ r₁)
          (matMul A₁₁ (localSmithInv p₁ A₂₁ r₁) r₁ r₁ r₁) k₁ r₁ r₁ r₁))
    exact integralRect_congr_matEq p₁ _ _ k₁ r₁ hp₁ (wellFormedRect_matMul _ _ k₁ r₁ r₁) hEq
      (integralRect_matMul p₁ _ _ k₁ r₁ r₁ hp₁ hW_A1 hSub₁)
  have hRel₁ : Δ ⊢[PRAAx] hasPrimeTorsionRelation p₁ A₂₁ B₁ m₁ r₁ := by
    simpa only [p₁, A₂₁, B₁, m₁, r₁, Fm.shift, subst_hasPrimeTorsionRelation, Syn.shift] using
      hRel.shift.wk
  have hInst := hRel₁.allE W₁
  have hInst' : Δ ⊢[PRAAx]
      (integralRect p₁ W₁ k₁ r₁ ⋏
       integralRect p₁ (matMul W₁ (localSmithInv p₁ A₂₁ r₁) k₁ r₁ r₁) k₁ r₁ ⋏
       integralRect p₁ (matMul (scaleMat (pPow p₁ one) W₁ k₁ r₁) (localSmithInv p₁ B₁ r₁) k₁ r₁ r₁) k₁ r₁) ⟶
      .ex (
        integralRect (Syn.shift p₁) (var 0) one (succ (Syn.shift m₁)) ⋏
        integralRect (Syn.shift p₁) (matMul (matMul (var 0) (var 1) one (succ (Syn.shift m₁)) (Syn.shift r₁))
          (localSmithInv (Syn.shift p₁) (Syn.shift B₁) (Syn.shift r₁)) one (Syn.shift r₁) (Syn.shift r₁))
          one (Syn.shift r₁) ⋏
        neg (peDivRect (Syn.shift p₁) one (var 0) one (succ (Syn.shift m₁)))) := by
    simpa only [W₁, p₁, A₂₁, B₁, m₁, r₁, k₁, Fm.subst_imp, Fm.subst_and, Fm.subst_ex, subst_neg,
      subst_integralRect, subst_matMul, subst_localSmithInv, subst_scaleMat, subst_pPow,
      subst_peDivRect, PTm.subst_zero, PTm.subst_succ, subst_one, Syn.up_zero, Syn.up_one, Syn.shift_var,
      Fin.succ_zero_eq_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift] using hInst
  exact Prf.impE hInst' (.andI hW_int (.andI hW_A2 hW_B))

/-- Any `1 × m` matrix having some column entry equal to a `p`-unit violates `peDivRect p one`. -/
theorem neg_peDivRect_of_unit_entry (p a m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j m) (hNz : Γ ⊢[PRAAx] nonzero (cell a zero j))
    (hVal : Γ ⊢[PRAAx] ZT.eq (value p (cell a zero j)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] neg (peDivRect p one a one m) := by
  refine .impI ?_
  let Δ := peDivRect p one a one m :: Γ
  have hHyp : Δ ⊢[PRAAx] peDivRect p one a one m := Prf.hyp0
  have hAt : Δ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell a zero j) :=
    peDivRect_at hp.wk hHyp (zero_lt_succ zero) hj.wk
  have hZ : Δ ⊢[PRAAx] zle (ZT.ofNat one) (value p (cell a zero j)) :=
    Prf.impE hAt hNz.wk
  have hLe0 : Δ ⊢[PRAAx] le one zero :=
    le_of_zle_ofNat (zle_congr (zt_eq_refl (ZT.ofNat one)) hVal.wk hZ)
  exact succ_ne_zero (le_antisymm hLe0 (zero_le one))

theorem relLen_le_of_prime_torsion (p A B m r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hKill : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p one) A r r) B r)
    (hRel : Γ ⊢[PRAAx] hasPrimeTorsionRelation p A B m r) :
    Γ ⊢[PRAAx] le (relLen p A B r e) m := by
  let d := pTorsionRank p A B r
  let W := pTorsionWitnessMat p A B r
  have hWit := pTorsion_smith_witness p A B r e hp hA hB hKill
  have hd_eq : Γ ⊢[PRAAx] d ≐ relLen p A B r e := hWit.andE₁
  have hW_int : Γ ⊢[PRAAx] integralRect p W d r := hWit.andE₂.andE₁
  have hW_A : Γ ⊢[PRAAx] integralRect p (matMul W (localSmithInv p A r) d r r) d r :=
    hWit.andE₂.andE₂.andE₁
  have hW_B : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat (pPow p one) W d r) (localSmithInv p B r) d r r) d r :=
    hWit.andE₂.andE₂.andE₂
  refine .orE (le_total d m) (le_congr hd_eq.wk (.eqRefl m) Prf.hyp0) ?_
  let Δm := le m d :: Γ
  refine .orE (zero_or_succ (PTm.monus d m)) ?_ ?_
  · let Δ0 := (PTm.monus d m ≐ zero) :: Δm
    have hdm : Δ0 ⊢[PRAAx] d ≐ m :=
      (eq_add_of_le (Prf.hyp1 : Δ0 ⊢[PRAAx] _)).eqTrans ((congrAdd (.eqRefl m) Prf.hyp0).eqTrans (add_zero m))
    exact le_congr (hd_eq.wk.wk.eqSymm.eqTrans hdm).eqSymm (.eqRefl m) (le_refl m)
  · let Δs := (PTm.monus d m ≐ succ (PTm.pred (PTm.monus d m))) :: Δm
    let q := PTm.pred (PTm.monus d m)
    have h_ds : Δs ⊢[PRAAx] d ≐ succ m + q :=
      (eq_add_of_le (Prf.hyp1 : Δs ⊢[PRAAx] _)).eqTrans
        ((congrAdd (.eqRefl m) Prf.hyp0).eqTrans
          ((add_succ m q).eqTrans (succ_add m q).eqSymm))
    have hLe_sm : Δs ⊢[PRAAx] le (succ m) d :=
      le_congr (.eqRefl (succ m)) h_ds.eqSymm (le_add_right (succ m) q)
    have hLe0_sm : Δs ⊢[PRAAx] le (zero + succ m) d :=
      le_congr (zero_add (succ m)).eqSymm (.eqRefl d) hLe_sm
    let W' := subMat W zero zero (succ m) r
    have hW'_int : Δs ⊢[PRAAx] integralRect p W' (succ m) r :=
      integralRect_subMat p W zero zero (succ m) r d r hLe0_sm (le_congr (zero_add r).eqSymm (.eqRefl r) (le_refl r))
        hW_int.wk.wk
    have hW'_A : Δs ⊢[PRAAx] integralRect p (matMul W' (localSmithInv p A r) (succ m) r r) (succ m) r := by
      have hEq := matMul_subMat_rows W (localSmithInv p A r) zero (succ m) d r r hLe0_sm
      have hSub := integralRect_subMat p (matMul W (localSmithInv p A r) d r r) zero zero (succ m) r d r
        hLe0_sm (le_congr (zero_add r).eqSymm (.eqRefl r) (le_refl r)) hW_A.wk.wk
      exact integralRect_congr_matEq p _ _ (succ m) r hp.wk.wk (wellFormedRect_matMul _ _ (succ m) r r) hEq hSub
    have hW'_B : Δs ⊢[PRAAx] integralRect p
        (matMul (scaleMat (pPow p one) W' (succ m) r) (localSmithInv p B r) (succ m) r r) (succ m) r := by
      let S_mat := matMul (scaleMat (pPow p one) (identityMat r) r r) (localSmithInv p B r) r r r
      have h1 : Δs ⊢[PRAAx] matEq (matMul (scaleMat (pPow p one) W' (succ m) r) (localSmithInv p B r) (succ m) r r)
          (matMul W' S_mat (succ m) r r) (succ m) r := by
        have hSc : Δs ⊢[PRAAx] matEq (scaleMat (pPow p one) W' (succ m) r)
            (matMul W' (scaleMat (pPow p one) (identityMat r) r r) (succ m) r r) (succ m) r :=
          matEq_symm (matEq_trans (scaleMat_mul_left (pPow p one) W' (identityMat r) (succ m) r r)
            (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right W' (succ m) r)))
        exact matEq_trans (matMul_congr_left (localSmithInv p B r) (succ m) r r hSc)
          (matMul_assoc W' (scaleMat (pPow p one) (identityMat r) r r) (localSmithInv p B r) (succ m) r r r)
      have h2 : Δs ⊢[PRAAx] matEq (matMul W' S_mat (succ m) r r)
          (subMat (matMul W S_mat d r r) zero zero (succ m) r) (succ m) r :=
        matMul_subMat_rows W S_mat zero (succ m) d r r hLe0_sm
      have h3 : Δs ⊢[PRAAx] matEq (matMul W S_mat d r r)
          (matMul (scaleMat (pPow p one) W d r) (localSmithInv p B r) d r r) d r := by
        have hSc : Δs ⊢[PRAAx] matEq (matMul W (scaleMat (pPow p one) (identityMat r) r r) d r r)
            (scaleMat (pPow p one) W d r) d r :=
          matEq_trans (scaleMat_mul_left (pPow p one) W (identityMat r) d r r)
            (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right W d r))
        exact matEq_trans (matEq_symm (matMul_assoc W (scaleMat (pPow p one) (identityMat r) r r)
            (localSmithInv p B r) d r r r))
          (matMul_congr_left (localSmithInv p B r) d r r hSc)
      have hBig : Δs ⊢[PRAAx] integralRect p (matMul W S_mat d r r) d r :=
        integralRect_congr_matEq p _ _ d r hp.wk.wk (wellFormedRect_matMul _ _ d r r) h3 hW_B.wk.wk
      have hSub := integralRect_subMat p (matMul W S_mat d r r) zero zero (succ m) r d r
        hLe0_sm (le_congr (zero_add r).eqSymm (.eqRefl r) (le_refl r)) hBig
      exact integralRect_congr_matEq p _ _ (succ m) r hp.wk.wk (wellFormedRect_matMul _ _ (succ m) r r)
        (matEq_trans h1 h2) hSub
    have hInstRel := (hRel.wk.wk : Δs ⊢[PRAAx] _).allE W'
    have hInstRel' : Δs ⊢[PRAAx]
        (integralRect p W' (succ m) r ⋏
         integralRect p (matMul W' (localSmithInv p A r) (succ m) r r) (succ m) r ⋏
         integralRect p (matMul (scaleMat (pPow p one) W' (succ m) r) (localSmithInv p B r) (succ m) r r) (succ m) r) ⟶
        .ex (
          integralRect (Syn.shift p) (var 0) one (succ (Syn.shift m)) ⋏
          integralRect (Syn.shift p) (matMul (matMul (var 0) (Syn.shift W') one (succ (Syn.shift m)) (Syn.shift r))
            (localSmithInv (Syn.shift p) (Syn.shift B) (Syn.shift r)) one (Syn.shift r) (Syn.shift r))
            one (Syn.shift r) ⋏
          neg (peDivRect (Syn.shift p) one (var 0) one (succ (Syn.shift m)))) := by
      simpa only [hasPrimeTorsionRelation, Fm.subst_imp, Fm.subst_and, Fm.subst_ex, subst_neg,
        subst_integralRect, subst_matMul, subst_localSmithInv, subst_scaleMat, subst_pPow,
        subst_peDivRect, PTm.subst_zero, PTm.subst_succ, subst_one, Syn.up_zero, Syn.up_one, Syn.shift_var,
        Fin.succ_zero_eq_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_up_shift] using
        hInstRel
    have hEx : Δs ⊢[PRAAx] .ex _ := Prf.impE hInstRel' (.andI hW'_int (.andI hW'_A hW'_B))
    refine .botE _ (Prf.exE hEx ?_)
    let a : PTm (n + 1) := var 0
    let p₁ := Syn.shift p; let A₁ := Syn.shift A; let B₁ := Syn.shift B
    let m₁ := Syn.shift m; let r₁ := Syn.shift r; let e₁ := Syn.shift e
    let d₁ := pTorsionRank p₁ A₁ B₁ r₁
    let W₁ := pTorsionWitnessMat p₁ A₁ B₁ r₁
    let W'₁ := subMat W₁ zero zero (succ m₁) r₁
    let k₂ := PTm.monus d₁ (succ m₁)
    let c := hcatMat a (zeroMat one k₂) one (succ m₁) k₂
    let Δex := (integralRect p₁ a one (succ m₁) ⋏
        integralRect p₁ (matMul (matMul a (Syn.shift W') one (succ m₁) r₁) (localSmithInv p₁ B₁ r₁) one r₁ r₁)
          one r₁ ⋏
        neg (peDivRect p₁ one a one (succ m₁))) :: Δs.map Fm.shift
    have hp₁ : Δex ⊢[PRAAx] prime p₁ := by
      simpa only [Δex, Δs, Δm, List.map_cons, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk.wk
    have hA₁ : Δex ⊢[PRAAx] isModLattice p₁ A₁ r₁ e₁ := by
      simpa only [Δex, Δs, Δm, List.map_cons, p₁, A₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hA.shift.wk.wk.wk
    have hB₁ : Δex ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
      simpa only [Δex, Δs, Δm, List.map_cons, p₁, B₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hB.shift.wk.wk.wk
    have hLe_sm₁ : Δex ⊢[PRAAx] le (succ m₁) d₁ := by
      simpa only [Δex, d₁, d, m₁, p₁, A₁, B₁, r₁, Fm.shift, subst_le, PTm.subst_succ,
        subst_pTorsionRank, Syn.shift] using hLe_sm.shift.wk
    have hd_split : Δex ⊢[PRAAx] succ m₁ + k₂ ≐ d₁ := (eq_add_of_le hLe_sm₁).eqSymm
    have hW'₁_eq : Syn.shift W' = W'₁ := by
      simp only [W'₁, W₁, W', W, p₁, A₁, B₁, m₁, r₁, Syn.shift, subst_subMat,
        subst_pTorsionWitnessMat, PTm.subst_zero, PTm.subst_succ]
    have ha_int : Δex ⊢[PRAAx] integralRect p₁ a one (succ m₁) := Prf.hyp0.andE₁
    have haW'_B : Δex ⊢[PRAAx] integralRect p₁
        (matMul (matMul a W'₁ one (succ m₁) r₁) (localSmithInv p₁ B₁ r₁) one r₁ r₁) one r₁ := by
      rw [← hW'₁_eq]; exact Prf.hyp0.andE₂.andE₁
    have ha_not_pe : Δex ⊢[PRAAx] neg (peDivRect p₁ one a one (succ m₁)) := Prf.hyp0.andE₂.andE₂
    have hc_int_sm : Δex ⊢[PRAAx] integralRect p₁ c one (succ m₁ + k₂) :=
      integralRect_hcatMat p₁ a (zeroMat one k₂) one (succ m₁) k₂
        ha_int (integralRect_zeroMat p₁ one k₂ hp₁)
    have hc_int : Δex ⊢[PRAAx] integralRect p₁ c one d₁ := by
      ipra_eqSubsts (integralRect (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
        with [.eqRefl p₁, .eqRefl c, .eqRefl one, hd_split] from hc_int_sm
    have hcW_eq : Δex ⊢[PRAAx] matEq (matMul c W₁ one d₁ r₁)
        (matMul a W'₁ one (succ m₁) r₁) one r₁ := by
      have hcW_sm : Δex ⊢[PRAAx] matEq (matMul c W₁ one (succ m₁ + k₂) r₁)
          (matMul a W'₁ one (succ m₁) r₁) one r₁ := by
        have hBlk := matEq_trans
          (matMul_congr_right c one (succ m₁ + k₂) r₁ (matEq_vcat_subMat (Γ := Δex) W₁ (succ m₁) k₂ r₁))
          (matMul_hcat_vcat a (zeroMat one k₂) W'₁ (subMat W₁ (succ m₁) zero k₂ r₁) one (succ m₁) k₂ r₁)
        have hZ : Δex ⊢[PRAAx] matEq (matMul (zeroMat one k₂) (subMat W₁ (succ m₁) zero k₂ r₁) one k₂ r₁)
            (zeroMat one r₁) one r₁ :=
          matMul_zero_left one k₂ r₁ _
        exact matEq_trans hBlk
          (matEq_trans (matAdd_congr_matEq (matEq_refl _ one r₁) hZ) (matAdd_zero_right _ one r₁))
      ipra_eqSubsts (matEq (matMul (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) (var 2) (var 4) : Fm PTm 6)
        with [.eqRefl c, .eqRefl W₁, .eqRefl one, hd_split, .eqRefl r₁, .eqRefl _] from hcW_sm
    have hcWB : Δex ⊢[PRAAx] integralRect p₁
        (matMul (matMul c W₁ one d₁ r₁) (localSmithInv p₁ B₁ r₁) one r₁ r₁) one r₁ :=
      integralRect_congr_matEq p₁ _ _ one r₁ hp₁ (wellFormedRect_matMul _ _ one r₁ r₁)
        (matMul_congr_left (localSmithInv p₁ B₁ r₁) one r₁ r₁ hcW_eq) haW'_B
    have hpe_c : Δex ⊢[PRAAx] peDivRect p₁ one c one d₁ :=
      pTorsion_smith_witness_indep p₁ A₁ B₁ c r₁ e₁ hp₁ hA₁ hB₁ hc_int hcWB
    have hpe_a : Δex ⊢[PRAAx] peDivRect p₁ one a one (succ m₁) := by
      refine peDivRect_intro_atLeast p₁ one a one (succ m₁) hp₁ ?_
      let Δc := lt (var 0) (Syn.shift (Syn.shift (succ m₁))) ::
        lt (var 1) (Syn.shift (Syn.shift one)) :: Δex.map (Fm.shift ∘ Fm.shift)
      let i₂ : PTm (n + 3) := var 1
      let j₂ : PTm (n + 3) := var 0
      have hp₂ : Δc ⊢[PRAAx] prime (Syn.shift (Syn.shift p₁)) := by
        simpa only [Δc, Fm.shift, List.map_map, Function.comp_def, subst_prime, Syn.shift] using
          hp₁.shift.shift.wk.wk
      have hpe_c₂ : Δc ⊢[PRAAx] peDivRect (Syn.shift (Syn.shift p₁)) one
          (Syn.shift (Syn.shift c)) one (Syn.shift (Syn.shift d₁)) := by
        simpa only [Δc, Fm.shift, List.map_map, Function.comp_def, subst_peDivRect, subst_one,
          Syn.shift] using hpe_c.shift.shift.wk.wk
      have hj_d : Δc ⊢[PRAAx] lt j₂ (Syn.shift (Syn.shift d₁)) := by
        have hd_split₂ : Δc ⊢[PRAAx] succ (Syn.shift (Syn.shift m₁)) + Syn.shift (Syn.shift k₂) ≐
            Syn.shift (Syn.shift d₁) := by
          simpa only [Δc, Fm.shift, List.map_map, Function.comp_def, Fm.subst_eq, PTm.subst_add,
            PTm.subst_succ, Syn.shift] using hd_split.shift.shift.wk.wk
        exact lt_of_lt_of_le Prf.hyp0 (le_congr (.eqRefl (succ (Syn.shift (Syn.shift m₁)))) hd_split₂
          (le_add_right _ _))
      have hi2Lt1 : Δc ⊢[PRAAx] lt i₂ one := by
        simpa only [Δc, i₂, Syn.shift, subst_one] using (Prf.hyp1 : Δc ⊢[PRAAx] lt i₂ (Syn.shift (Syn.shift one)))
      have hAtC := peDivRect_at hp₂ hpe_c₂ hi2Lt1 hj_d
      have hLeft : Δc ⊢[PRAAx] cell (Syn.shift (Syn.shift c)) i₂ j₂ ≐ cell (Syn.shift (Syn.shift a)) i₂ j₂ := by
        have hL := hcatMat_left (Γ := Δc) (Syn.shift (Syn.shift a)) (zeroMat one (Syn.shift (Syn.shift k₂)))
          one (succ (Syn.shift (Syn.shift m₁))) (Syn.shift (Syn.shift k₂)) i₂ j₂
          hi2Lt1 (Prf.hyp0 : Δc ⊢[PRAAx] _)
        simpa only [c, Syn.shift, subst_hcatMat, subst_zeroMat, subst_one, PTm.subst_zero, PTm.subst_succ] using hL
      have hAtA := atLeast_of_rationalEq hp₂ (rationalEq_of_eq hLeft.eqSymm) hAtC
      simpa only [Δc, i₂, j₂, Syn.shift, subst_one] using hAtA
    exact .impE ha_not_pe hpe_a

theorem relLen_le_of_relations (p A B t m r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hKill : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p t) A r r) B r)
    (hRel : Γ ⊢[PRAAx] hasPrimeTorsionRelation p A B m r) :
    Γ ⊢[PRAAx] le (relLen p A B r e) (t * m) := by
  let T1 := pPowTorsionPreimage p A B one r e
  let Tt := pPowTorsionPreimage p A B t r e
  have hT1 := isModLattice_pPowTorsionPreimage p A B one r e hp hA hB
  have hTt := isModLattice_pPowTorsionPreimage p A B t r e hp hA hB
  have hRelT1 := hasPrimeTorsionRelation_mono_left p T1 A B m r e hp hT1.andE₁ hA hT1.andE₂ hRel
  have hKillT1 := pPowTorsionPreimage_maps_into p A B one r e hp hA hB
  have hBase : Γ ⊢[PRAAx] le (relLen p T1 B r e) m :=
    relLen_le_of_prime_torsion p T1 B m r e hp hT1.andE₁ hB hKillT1 hRelT1
  have hPreLe := relLen_pPowTorsionPreimage_le p A B t r e hp hA hB
  have hMul := le_mul_mono (le_refl t) hBase
  have hTop := pPowTorsionPreimage_top p A B t r e hp hA hB hKill
  have hMono := relLen_mono hp hA hTt.andE₁ hB hB hTop (subModLattice_refl hp hB.andE₁ hB.andE₂.andE₁)
  exact le_trans hMono (le_trans hPreLe hMul)

theorem relLen_le_of_relations_top (p A B m r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hRel : Γ ⊢[PRAAx] hasPrimeTorsionRelation p A B m r) :
    Γ ⊢[PRAAx] le (relLen p A B r e) (e * m) := by
  have hEq : Γ ⊢[PRAAx] matEq (matMul (scaleMat (pPow p e) A r r) (localSmithInv p B r) r r r)
      (matMul A (scaleMat (pPow p e) (localSmithInv p B r) r r) r r r) r r :=
    matEq_trans (scaleMat_mul_right (pPow p e) A (localSmithInv p B r) r r r)
      (matEq_symm (scaleMat_mul_left (pPow p e) A (localSmithInv p B r) r r r))
  have hKillTop : Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p e) A r r) B r :=
    integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r) hEq
      (integralRect_matMul p A (scaleMat (pPow p e) (localSmithInv p B r) r r) r r r hp
        hA.andE₁ hB.andE₂.andE₂)
  exact relLen_le_of_relations p A B e m r e hp hA hB hKillTop hRel

/-! ## Section 4: Axiom Audit -/

#print axioms peDivRect_modLen_eq
#print axioms modLen_inter_add_sum
#print axioms relLen_trans
#print axioms relLen_interSeq_le
#print axioms relLen_preimage_eq
#print axioms relLen_le_of_mapsTo
#print axioms dualModLattice_invol
#print axioms dualModLattice_orth_iff
#print axioms kerLattice_transpose_eq_dual_span
#print axioms modLen_ker_le_det_val
#print axioms modLen_ker_right_le_det_val
#print axioms relLen_pPowTorsionPreimage_le
#print axioms pTorsion_smith_witness
#print axioms pTorsion_smith_witness_indep
#print axioms relLen_le_of_prime_torsion
#print axioms relLen_le_of_relations
#print axioms relLen_le_of_relations_top

end LeanProofs.IPRA.Analysis.RationalLocalDuality
