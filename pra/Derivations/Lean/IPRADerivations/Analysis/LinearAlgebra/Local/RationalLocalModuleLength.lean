import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLifting
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Finite-Precision `ℤ_(p)/p^e`-Module Lattices, Exact Sequence Additivity, and Tilting Target Lattice

General `p`-local linear algebra module (outside `GRH/`) developing the exact length calculus for
`ℤ_(p)/p^e`-submodules `M ⊆ (ℤ_(p)/p^e)^r` via their preimage `ℤ_(p)`-lattices
`p^e ℤ_(p)^r ⊆ Λ ⊆ ℤ_(p)^r` (`isModLattice p B r e`):

- **Section 0**: `p`-power scalars (`pPow`, `pInvPow`), `natVal` helpers, and `p^e`-divisibility
  (`peDivRect`) with matrix closure laws and entrywise `atLeast` characterization.
- **Section 1**: Finite-precision module lattices (`isModLattice`), exact module length (`modLen`),
  lattice inclusion (`subModLattice`) with monotonicity of `modLen`, finite row spans and
  `p^e ℤ_(p)^r`-stabilized sums (`spanModLattice`, `sumModLattice`, `sumModLatticeSeq`), and
  closure under matrix maps.
- **Section 2**: Image lattice (`imLattice`) with lifting coordinates, kernel lattice
  (`kerLattice`) via SNF diagonal exponent truncation (`truncExp`, `kerDiagMat`, `imDiagMat`),
  exact sequence length additivity `modLen(ker) + modLen(im) = modLen(domain)`
  (`modLen_ker_add_im`), and the two-map tilting target lattice (`tiltingTargetLattice`,
  `modLen_le_tiltingTarget`).
- **Section 3**: `#print axioms` verification for every public theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalModuleLength

open_ipra
open LeanProofs.IPRA (one two inst2 inst3 subst_inst2 congrInst2 sumF sum_zero sum_succ sum_succ'
  rec2_zero rec2_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_ofNat)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  embed subst_embed embed_eq_iff embed_congr embed_zero embed_multiply embed_canonical)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (add_congr add_commutative add_associative multiply_congr multiply_add
  multiply_associative multiply_commutative)
open RationalArithmetic (add multiply negative recode subst_add subst_multiply subst_negative
  multiply_guard)
open RationalDivision (divide subtract reciprocal reciprocal_nonzero subst_reciprocal
  reciprocal_congr multiply_reciprocal_right multiply_reciprocal_left
  multiply_one_left multiply_one_right multiply_zero_left multiply_zero_right
  subtract_self add_zero_left add_zero_right
  negative_rationalEq_congr rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_recode rationalEq_add_congr rationalEq_multiply_congr
  zabs_eq_zero_of_rationalEq_zero rationalEq_zero_of_zabs_eq_zero)
open RationalDeterminantPrimeIntegral (integral
  integral_add integral_multiply integral_negative integral_normalize
  denominator_valuation_zero subst_integral)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open RationalPrimeIntegralTransfer (integral_of_equal)
open RationalPrimeSumFloor (atLeast subst_atLeast scale_iff floor_of_equal)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio
  value_ratio congr_value value_multiply)
open RationalPrimeValuationOrder (not_nonzero_of_zabs_eq_zero not_nonzero_of_rationalEq_zero
  nonzero_of_rationalEq value_one value_reciprocal atLeast_mono atLeast_zero_of_integral
  atLeast_of_rationalEq_zero atLeast_negative atLeast_add atLeast_subtract atLeast_multiply
  integral_divide_of_atLeast integral_ratio_zero zle_refl zle_trans zle_congr zle_add zle_neg
  zle_antisymm le_of_add_le_add_left)
open RationalMatrixAlgebra (isLt subst_isLt isLt_congr isLt_of_lt isLt_of_le
  condVal subst_condVal condVal_congr condVal_one condVal_zero cell_congr
  subst_succ_eq_shift subst_up_shift
  identityMat subst_identityMat identityMat_diag identityMat_off wellFormedRect_identityMat
  determinant_identityMat determinant_congr determinant_congr_matEq determinant_matMul
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_of_eq subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul matMul_cell_embedding qsum_single_term
  diagMat subst_diagMat diagMat_at diagMat_diag diagMat_off integralRect_diagMat
  matMul_diag_left matMul_diag_right
  wellFormedRect wellFormedRect_at wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq integral_congr
  integral_zero integral_one integral_of_rationalEq
  integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect subst_integralRect
  unimodular unimodular_symm unimodular_det_unit)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat hcatMat_left
  hcatMat_right integralRect_hcatMat vcatMat subst_vcatMat vcatMat_top vcatMat_bot
  integralRect_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at wellFormedRect_zeroMat
  integralRect_zeroMat matNeg subst_matNeg matNeg_at wellFormedRect_matNeg integralRect_matNeg
  matAdd subst_matAdd matAdd_at wellFormedRect_matAdd integralRect_matAdd matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matMul_zero_left matMul_zero_right
  matMul_hcat_vcat matMul_vcat_left matEq_vcatMat matEq_hcatMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq)
open RationalLocalSmith (minNat subst_minNat minNat_congr minNat_le_left minNat_le_right
  minNat_eq_or minNat_self nonzero_multiply_iff
  smithS smithL smithLinv smithR smithRinv subst_smithS subst_smithL subst_smithLinv
  subst_smithR subst_smithRinv local_smith_unimodular_left local_smith_unimodular_right
  local_smith_integral local_smith_factorization local_smith_off_diag_zero
  isDiagMat isDiagMat_intro isDiagMat_at diagValSum subst_diagValSum
  toZ_diagValSum_zero toZ_diagValSum_succ determinant_diag_val)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
  integralRect_scaleMat determinant_scaleMat localSmithInv subst_localSmithInv
  localSmithInv_mul_right localSmithInv_mul_left diagInvVec subst_diagInvVec diagInvVec_at
  diagInvMat subst_diagInvMat matMul_diag_diagInv_right matMul_diag_diagInv_left
  integralRect_diagInvMat)
open RationalLocalLattice (subMat_zero_at integralRect_subMat_zero matEq_subMat_zero
  determinant_scaleMat_ratio_val matMul_topRows rowBasisCoord subst_rowBasisCoord
  rowBasisSpan subst_rowBasisSpan rowBasis subst_rowBasis rowLatticeVal subst_rowLatticeVal
  hasFullColRank subst_hasFullColRank rowBasisCoord_integral rowBasisSpan_integral
  rowBasis_span_eq rowBasis_det_val rowBasis_universal_factor fullColRank_of_witness
  rowLatticeVal_le_of_integral_comb)
open RationalLocalDefect (integralRect_subMat matEq_subMat matEq_vcat_subMat matEq_hcat_subMat
  matMul_subMat_rows matMul_subMat_cols)
open RationalLocalExceptional (matNeg_eq_scaleMat matMul_add_left matMul_add_right
  natVal subst_natVal)
open RationalLocalLifting (determinant_size_zero matMul_eq_zero_cancel_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fin_succ_zero {k : ℕ} : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 1 + 1)) := rfl
@[simp] private theorem up_inst_zero (a : PTm n) :
    Syn.up (Syn.inst a) (0 : Fin (n + 1 + 1)) = var 0 := rfl
@[simp] private theorem up_inst_one (a : PTm n) :
    Syn.up (Syn.inst a) (1 : Fin (n + 1 + 1)) = Syn.shift a := rfl

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem ipra_zero_add (a : PTm n) : Γ ⊢[PRAAx] zero + a ≐ a :=
  zero_add a

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  add_zero a

private theorem zle_ofNat_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b) :=
  le_congr (ipra_add_zero a).eqSymm (ipra_add_zero b).eqSymm h

private theorem le_of_zle_ofNat {a b : PTm n} (h : Γ ⊢[PRAAx] zle (ZT.ofNat a) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (ipra_add_zero a) (ipra_add_zero b) h

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  le_add_right a b

private theorem ipra_le_add_left (a c : PTm n) : Γ ⊢[PRAAx] le a (c + a) :=
  le_add_left a c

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
    | zero => simp [Syn.up, Syn.subst_var, Syn.inst]
    | succ j => simp [Syn.up, Syn.shift, Syn.subst_var, Syn.inst]
  rw [hid, Fm.subst_id] at ha
  exact ha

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

private theorem lt_zero_absurd (φ : Fm PTm n) {k : PTm n}
    (h : Γ ⊢[PRAAx] lt k zero) : Γ ⊢[PRAAx] φ :=
  lt_irrefl zero φ (lt_of_le_of_lt (zero_le k) h)

private def integralB {m : ℕ} (p x : PTm m) : BFm m :=
  .not (.eq (rem (denominatorOf x) p) zero)

private def nonzeroB {m : ℕ} (x : PTm m) : BFm m :=
  BFm.le one (zabs (numeratorOf x))

private def integralRectRowB {m : ℕ} (p A N i : PTm m) : BFm m :=
  .all N (integralB (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

private def integralRectB {m : ℕ} (p A M N : PTm m) : BFm m :=
  .all M (integralRectRowB (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

/-! ## Section 0: `p`-Power Scalars, `natVal` Helpers, and `p^e`-Divisibility (`peDivRect`) -/

/-- The scalar `p^e` as a normalized rational `ratio p e zero`. -/
def pPow (p e : PTm n) : PTm n := ratio p e zero

ipra_subst pPow [subst_ratio, ConciseIPRA.PTm.subst_zero]

/-- The scalar `p^{-e}` as the reciprocal of `pPow p e`. -/
def pInvPow (p e : PTm n) : PTm n := reciprocal (pPow p e)

ipra_subst pInvPow [subst_reciprocal, subst_pPow]

theorem pPow_props (p e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (pPow p e) ⋏ nonzero (pPow p e) ⋏
      ZT.eq (value p (pPow p e)) (ZT.ofNat e) := by
  have hint := integral_ratio_zero p e hp
  have hv := value_ratio p e zero hp
  refine .andI hint (.andI hv.andE₁ (ZT.derive ?_))
  have e1 := ZT.toZ_eq hv.andE₂
  simpa only [pPow, ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, _root_.sub_zero] using e1

theorem pInvPow_props (p e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (pInvPow p e) ⋏ ZT.eq (value p (pInvPow p e)) (-ZT.ofNat e) := by
  have hpp := pPow_props p e hp
  have hr := value_reciprocal p (pPow p e) hp hpp.andE₂.andE₁
  refine .andI hr.andE₁ (ZT.derive ?_)
  simp only [pInvPow]
  rw [ZT.toZ_eq hr.andE₂, ZT.toZ_neg, ZT.toZ_eq hpp.andE₂.andE₂, ZT.toZ_neg]

theorem pPow_mul_pInvPow (p e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (pPow p e) (pInvPow p e) ≐ scalarOne :=
  multiply_reciprocal_right (pPow p e) (pPow_props p e hp).andE₂.andE₁

theorem pInvPow_mul_pPow (p e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (pInvPow p e) (pPow p e) ≐ scalarOne :=
  multiply_reciprocal_left (pPow p e) (pPow_props p e hp).andE₂.andE₁

theorem scaleMat_pInvPow_pPow (p e A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (scaleMat (pInvPow p e) (scaleMat (pPow p e) A M N) M N) A M N :=
  matEq_trans (scaleMat_scaleMat (pInvPow p e) (pPow p e) A M N)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (pInvPow_mul_pPow p e hp)) (matEq_refl A M N))
      (scaleMat_one A M N))

theorem scaleMat_pPow_pInvPow (p e A M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (scaleMat (pInvPow p e) A M N) M N) A M N :=
  matEq_trans (scaleMat_scaleMat (pPow p e) (pInvPow p e) A M N)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (pPow_mul_pInvPow p e hp)) (matEq_refl A M N))
      (scaleMat_one A M N))

theorem natVal_eq_value (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hint : Γ ⊢[PRAAx] integral p x) (_hnz : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p x)) (value p x) := by
  have hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p x) := by
    have dv0 := denominator_valuation_zero p x hp hint
    let v := value p x
    change Γ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
    exact le_congr ((ipra_zero_add _).eqTrans dv0).eqSymm (.eqRefl _) (zero_le _)
  have hle : Γ ⊢[PRAAx] le (value p x).neg (value p x).pos :=
    le_congr (ipra_zero_add _) (ipra_add_zero _) hz
  have hsum := eq_add_of_le (Γ := Γ) hle
  apply ZT.derive
  have e := natEq hsum
  simp only [natVal, ZT.toZ, ZT.ofNat, Q.mk_add, Q.mk_zero, map_add, map_zero,
    _root_.sub_zero] at e ⊢
  linear_combination -e

theorem natVal_congr_rationalEq (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hxInt : Γ ⊢[PRAAx] integral p x) (hyInt : Γ ⊢[PRAAx] integral p y)
    (hyNz : Γ ⊢[PRAAx] nonzero y) (heq : Γ ⊢[PRAAx] rationalEq x y) :
    Γ ⊢[PRAAx] natVal p x ≐ natVal p y := by
  have hc := congr_value p x y hp hyNz heq
  have hxEq := natVal_eq_value p x hp hxInt hc.andE₁
  have hyEq := natVal_eq_value p y hp hyInt hyNz
  have hz := zt_eq_trans hxEq (zt_eq_trans hc.andE₂ (zt_eq_symm hyEq))
  exact le_antisymm
    (le_of_zle_ofNat (zle_congr (zt_eq_symm hz) (zt_eq_refl _) (zle_refl _)))
    (le_of_zle_ofNat (zle_congr (zt_eq_refl _) (zt_eq_symm hz) (zle_refl _)))

theorem integral_mul_pInvPow_of_atLeast (p e x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atLeast p (ZT.ofNat e) x) :
    Γ ⊢[PRAAx] integral p (multiply (pInvPow p e) x) := by
  have hpp := pPow_props p e hp
  have hdiv : Γ ⊢[PRAAx] integral p (divide x (pPow p e)) :=
    integral_divide_of_atLeast hp hpp.andE₂.andE₁ hx
      (zle_congr (zt_eq_symm hpp.andE₂.andE₂) (zt_eq_refl (ZT.ofNat e)) (zle_refl (ZT.ofNat e)))
  exact integral_congr (.eqRefl p) (multiply_commutative (pInvPow p e) x).eqSymm hdiv

theorem atLeast_of_integral_mul_pInvPow (p e x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hint : Γ ⊢[PRAAx] integral p (multiply (pInvPow p e) x)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat e) x := by
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have hp' : Δ ⊢[PRAAx] prime p := hp.wk
  have hip := pInvPow_props p e hp'
  have hvm := value_multiply p (pInvPow p e) x hp' hip.andE₁ Prf.hyp0
  have dv0 := denominator_valuation_zero p (multiply (pInvPow p e) x) hp' hint.wk
  have hz : Δ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply (pInvPow p e) x)) := by
    let v := value p (multiply (pInvPow p e) x)
    change Δ ⊢[PRAAx] le (zero + v.neg) (v.pos + zero)
    exact le_congr ((ipra_zero_add _).eqTrans dv0).eqSymm (.eqRefl _) (zero_le _)
  have hR : Δ ⊢[PRAAx] ZT.eq (value p (multiply (pInvPow p e) x) - value p (pInvPow p e))
      (value p x) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hvm.andE₂
    rw [ZT.toZ_add] at e1
    rw [ZT.toZ_sub]
    linear_combination e1
  have hL : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat zero - (-ZT.ofNat e)) (ZT.ofNat e) := by
    refine ZT.derive ?_
    simp only [ZT.toZ_sub, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ring
  exact zle_congr hL hR (zle_add hz (zle_neg (zle_congr (zt_eq_refl _) hip.andE₂ (zle_refl _))))

/-- `M × N` rational matrix whose entries are divisible by `p^e` (`p^{-e} E` is `p`-integral). -/
def peDivRect (p e E M N : PTm n) : Fm PTm n :=
  integralRect p (scaleMat (pInvPow p e) E M N) M N

@[simp] theorem subst_peDivRect {l : ℕ} (σ : Fin n → PTm l) (p e E M N : PTm n) :
    (peDivRect p e E M N).subst σ =
      peDivRect (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ E)
        (Syn.subst σ M) (Syn.subst σ N) := by
  simp only [peDivRect, subst_integralRect, subst_scaleMat, subst_pInvPow]

theorem peDivRect_congr_matEq {p e E₁ E₂ M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq E₁ E₂ M N) (h₂ : Γ ⊢[PRAAx] peDivRect p e E₂ M N) :
    Γ ⊢[PRAAx] peDivRect p e E₁ M N :=
  integralRect_congr_matEq p (scaleMat (pInvPow p e) E₁ M N) (scaleMat (pInvPow p e) E₂ M N)
    M N hp (wellFormedRect_scaleMat (pInvPow p e) E₁ M N)
    (scaleMat_congr_matEq (rationalEq_refl (pInvPow p e)) heq) h₂

theorem peDivRect_integral {p e E M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] wellFormedRect E M N) (h : Γ ⊢[PRAAx] peDivRect p e E M N) :
    Γ ⊢[PRAAx] integralRect p E M N :=
  integralRect_congr_matEq p E (scaleMat (pPow p e) (scaleMat (pInvPow p e) E M N) M N)
    M N hp hw (matEq_symm (scaleMat_pPow_pInvPow p e E M N hp))
    (integralRect_scaleMat p (pPow p e) (scaleMat (pInvPow p e) E M N) M N
      hp (pPow_props p e hp).andE₁ h)

theorem peDivRect_zeroMat (p e M N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] peDivRect p e (zeroMat M N) M N := by
  refine integralRect_congr_matEq p (scaleMat (pInvPow p e) (zeroMat M N) M N) (zeroMat M N)
    M N hp (wellFormedRect_scaleMat (pInvPow p e) (zeroMat M N) M N) ?_
    (integralRect_zeroMat p M N hp)
  refine matEq_intro _ _ M N ?_
  let p₂ := Syn.shift (Syn.shift p); let e₂ := Syn.shift (Syn.shift e)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h1 : Δ ⊢[PRAAx] _ := scaleMat_at (pInvPow p₂ e₂) (zeroMat M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hz : Δ ⊢[PRAAx] _ := zeroMat_at M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have heq := (h1.eqTrans (multiply_congr (.eqRefl _) hz)).eqTrans
    ((multiply_zero_right (pInvPow p₂ e₂)).eqTrans hz.eqSymm)
  simpa only [Δ, p₂, e₂, M₂, N₂, Syn.shift, subst_scaleMat, subst_pInvPow, subst_zeroMat] using
    rationalEq_of_eq heq

theorem peDivRect_matAdd {p e A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] peDivRect p e A M N) (hB : Γ ⊢[PRAAx] peDivRect p e B M N) :
    Γ ⊢[PRAAx] peDivRect p e (matAdd A B M N) M N := by
  refine integralRect_congr_matEq p (scaleMat (pInvPow p e) (matAdd A B M N) M N)
    (matAdd (scaleMat (pInvPow p e) A M N) (scaleMat (pInvPow p e) B M N) M N)
    M N hp (wellFormedRect_scaleMat _ _ M N) ?_ (integralRect_matAdd p _ _ M N hp hA hB)
  refine matEq_intro _ _ M N ?_
  let p₂ := Syn.shift (Syn.shift p); let e₂ := Syn.shift (Syn.shift e)
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  let r₂ := pInvPow p₂ e₂
  have hL : Δ ⊢[PRAAx] cell (scaleMat r₂ (matAdd A₂ B₂ M₂ N₂) M₂ N₂) (var 1) (var 0) ≐
      multiply r₂ (add (cell A₂ (var 1) (var 0)) (cell B₂ (var 1) (var 0))) :=
    (scaleMat_at r₂ (matAdd A₂ B₂ M₂ N₂) M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (multiply_congr (.eqRefl r₂) (matAdd_at A₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  have hR : Δ ⊢[PRAAx] cell (matAdd (scaleMat r₂ A₂ M₂ N₂) (scaleMat r₂ B₂ M₂ N₂) M₂ N₂)
      (var 1) (var 0) ≐
      add (multiply r₂ (cell A₂ (var 1) (var 0))) (multiply r₂ (cell B₂ (var 1) (var 0))) :=
    (matAdd_at (scaleMat r₂ A₂ M₂ N₂) (scaleMat r₂ B₂ M₂ N₂) M₂ N₂ (var 1) (var 0)
        Prf.hyp1 Prf.hyp0).eqTrans
      (add_congr (scaleMat_at r₂ A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0)
        (scaleMat_at r₂ B₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  have hres := rationalEq_of_eq ((hL.eqTrans (multiply_add r₂ _ _)).eqTrans hR.eqSymm)
  simpa only [Δ, r₂, p₂, e₂, A₂, B₂, M₂, N₂, Syn.shift, subst_scaleMat, subst_pInvPow,
    subst_matAdd] using hres

theorem peDivRect_matNeg {p e A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] peDivRect p e A M N) :
    Γ ⊢[PRAAx] peDivRect p e (matNeg A M N) M N := by
  let r := pInvPow p e
  have heq : Γ ⊢[PRAAx] matEq (scaleMat r (matNeg A M N) M N)
      (matNeg (scaleMat r A M N) M N) M N := by
    have p1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl r) (matNeg_eq_scaleMat A M N)
    have p2 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat r (negative scalarOne) A M N
    have p3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
      (rationalEq_of_eq (multiply_commutative r (negative scalarOne))) (matEq_refl A M N)
    have p4 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_scaleMat (negative scalarOne) r A M N)
    have p5 : Γ ⊢[PRAAx] _ := matEq_symm (matNeg_eq_scaleMat (scaleMat r A M N) M N)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))
  exact integralRect_congr_matEq p _ _ M N hp (wellFormedRect_scaleMat r (matNeg A M N) M N) heq
    (integralRect_matNeg p (scaleMat r A M N) M N hp hA)

theorem peDivRect_matSub {p e A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] peDivRect p e A M N) (hB : Γ ⊢[PRAAx] peDivRect p e B M N) :
    Γ ⊢[PRAAx] peDivRect p e (matSub A B M N) M N :=
  peDivRect_matAdd hp hA (peDivRect_matNeg hp hB)

theorem peDivRect_matMul_left {p e L A M K N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] integralRect p L M K) (hA : Γ ⊢[PRAAx] peDivRect p e A K N) :
    Γ ⊢[PRAAx] peDivRect p e (matMul L A M K N) M N :=
  integralRect_congr_matEq p (scaleMat (pInvPow p e) (matMul L A M K N) M N)
    (matMul L (scaleMat (pInvPow p e) A K N) M K N) M N hp
    (wellFormedRect_scaleMat _ _ M N) (matEq_symm (scaleMat_mul_left (pInvPow p e) L A M K N))
    (integralRect_matMul p L (scaleMat (pInvPow p e) A K N) M K N hp hL hA)

theorem peDivRect_matMul_right {p e A R M K N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] peDivRect p e A M K) (hR : Γ ⊢[PRAAx] integralRect p R K N) :
    Γ ⊢[PRAAx] peDivRect p e (matMul A R M K N) M N :=
  integralRect_congr_matEq p (scaleMat (pInvPow p e) (matMul A R M K N) M N)
    (matMul (scaleMat (pInvPow p e) A M K) R M K N) M N hp
    (wellFormedRect_scaleMat _ _ M N) (matEq_symm (scaleMat_mul_right (pInvPow p e) A R M K N))
    (integralRect_matMul p (scaleMat (pInvPow p e) A M K) R M K N hp hA hR)

theorem peDivRect_scale_pPow {p e Q M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hQ : Γ ⊢[PRAAx] integralRect p Q M N) :
    Γ ⊢[PRAAx] peDivRect p e (scaleMat (pPow p e) Q M N) M N :=
  integralRect_congr_matEq p (scaleMat (pInvPow p e) (scaleMat (pPow p e) Q M N) M N) Q M N
    hp (wellFormedRect_scaleMat _ _ M N) (scaleMat_pInvPow_pPow p e Q M N hp) hQ

theorem peDivRect_at {p e E M N i j : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] peDivRect p e E M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat e) (cell E i j) := by
  have hint := integralRect_at h hi hj
  have hcell := scaleMat_at (pInvPow p e) E M N i j hi hj
  exact atLeast_of_integral_mul_pInvPow p e (cell E i j) hp
    (integral_congr (.eqRefl p) hcell hint)

theorem peDivRect_intro_atLeast (p e E M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAt : (lt (var 0) (Syn.shift (Syn.shift N)) :: lt (var 1) (Syn.shift (Syn.shift M)) ::
        Γ.map (Fm.shift ∘ Fm.shift)) ⊢[PRAAx]
      atLeast (Syn.shift (Syn.shift p)) (ZT.ofNat (Syn.shift (Syn.shift e)))
        (cell (Syn.shift (Syn.shift E)) (var 1) (var 0))) :
    Γ ⊢[PRAAx] peDivRect p e E M N := by
  refine integralRect_intro p (scaleMat (pInvPow p e) E M N) M N ?_
  let p₂ := Syn.shift (Syn.shift p); let e₂ := Syn.shift (Syn.shift e)
  let E₂ := Syn.shift (Syn.shift E); let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hmul := integral_mul_pInvPow_of_atLeast p₂ e₂ (cell E₂ (var 1) (var 0)) hp₂ hAt
  have hsc : Δ ⊢[PRAAx] _ := scaleMat_at (pInvPow p₂ e₂) E₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hint := integral_congr (.eqRefl p₂) hsc.eqSymm hmul
  simpa only [Δ, p₂, e₂, E₂, M₂, N₂, Syn.shift, subst_scaleMat, subst_pInvPow] using hint

/-! ## Section 1: Finite-Precision Module Lattices (`isModLattice`), Exact Length, Inclusion, and Sums -/

/-- `B` (`r × r`) spans a `ℤ_(p)`-lattice satisfying `p^e ℤ_(p)^r ⊆ ℤ_(p)^r B ⊆ ℤ_(p)^r`,
representing the `ℤ_(p)/p^e`-submodule `M = π_e(ℤ_(p)^r B) ⊆ (ℤ_(p)/p^e)^r`. -/
def isModLattice (p B r e : PTm n) : Fm PTm n :=
  integralRect p B r r ⋏ nonzero (determinant B r) ⋏
    integralRect p (scaleMat (pPow p e) (localSmithInv p B r) r r) r r

@[simp] theorem subst_isModLattice {l : ℕ} (σ : Fin n → PTm l) (p B r e : PTm n) :
    (isModLattice p B r e).subst σ =
      isModLattice (Syn.subst σ p) (Syn.subst σ B) (Syn.subst σ r) (Syn.subst σ e) := by
  simp only [isModLattice, Fm.subst_and, subst_integralRect, subst_nonzero, subst_determinant,
    subst_scaleMat, subst_pPow, subst_localSmithInv]

private theorem localSmithInv_congr_matEq {p B₁ B₂ r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] integralRect p B₁ r r) (hNz₁ : Γ ⊢[PRAAx] nonzero (determinant B₁ r))
    (hB₂ : Γ ⊢[PRAAx] integralRect p B₂ r r) (hNz₂ : Γ ⊢[PRAAx] nonzero (determinant B₂ r))
    (heq : Γ ⊢[PRAAx] matEq B₁ B₂ r r) :
    Γ ⊢[PRAAx] matEq (localSmithInv p B₁ r) (localSmithInv p B₂ r) r r := by
  let inv₁ := localSmithInv p B₁ r
  let inv₂ := localSmithInv p B₂ r
  have h1L := localSmithInv_mul_left p B₁ r hp hB₁ hNz₁
  have h2R := localSmithInv_mul_right p B₂ r hp hB₂ hNz₂
  have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right inv₁ r r)
  have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right inv₁ r r r (matEq_symm h2R)
  have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc inv₁ B₂ inv₂ r r r r)
  have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left inv₂ r r r (matMul_congr_right inv₁ r r r (matEq_symm heq))
  have p5 : Γ ⊢[PRAAx] _ := matMul_congr_left inv₂ r r r h1L
  have p6 : Γ ⊢[PRAAx] _ := matMul_id_left inv₂ r r
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 (matEq_trans p5 p6))))

theorem isModLattice_congr_matEq {p B₁ B₂ r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (hw₂ : Γ ⊢[PRAAx] wellFormedRect B₂ r r)
    (heq : Γ ⊢[PRAAx] matEq B₁ B₂ r r) :
    Γ ⊢[PRAAx] isModLattice p B₂ r e := by
  have hB₂Int := integralRect_congr_matEq p B₂ B₁ r r hp hw₂ (matEq_symm heq) hB₁.andE₁
  have hB₂Nz := (det_val_of_matEq hp (matEq_symm heq) hB₁.andE₂.andE₁).andE₁
  have hInvEq := localSmithInv_congr_matEq hp hB₁.andE₁ hB₁.andE₂.andE₁ hB₂Int hB₂Nz heq
  have hInvInt := integralRect_congr_matEq p
    (scaleMat (pPow p e) (localSmithInv p B₂ r) r r)
    (scaleMat (pPow p e) (localSmithInv p B₁ r) r r) r r hp
    (wellFormedRect_scaleMat _ _ r r)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm hInvEq))
    hB₁.andE₂.andE₂
  exact .andI hB₂Int (.andI hB₂Nz hInvInt)

theorem isModLattice_scale_id (p r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] isModLattice p (scaleMat (pPow p e) (identityMat r) r r) r e := by
  let B := scaleMat (pPow p e) (identityMat r) r r
  have hpp := pPow_props p e hp
  have hBInt : Γ ⊢[PRAAx] integralRect p B r r :=
    integralRect_scaleMat p (pPow p e) (identityMat r) r r hp hpp.andE₁ (integralRect_identityMat p r hp)
  have hIdNz := (unimodular_det_unit p (identityMat r) (identityMat r) r hp
    (RationalMatrixAlgebra.unimodular_identity p r hp)).andE₁
  have hBNz := (determinant_scaleMat_ratio_val p (identityMat r) r e zero hp hIdNz).andE₁
  have hInvEq : Γ ⊢[PRAAx] matEq (localSmithInv p B r) (scaleMat (pInvPow p e) (identityMat r) r r) r r := by
    let inv := localSmithInv p B r
    let J := scaleMat (pInvPow p e) (identityMat r) r r
    have hBJ : Γ ⊢[PRAAx] matEq (matMul B J r r r) (identityMat r) r r := by
      have q1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pInvPow p e) B (identityMat r) r r r
      have q2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e)) (matMul_id_right B r r)
      have q3 := scaleMat_pInvPow_pPow p e (identityMat r) r r hp
      exact matEq_trans q1 (matEq_trans q2 q3)
    have hBinv := localSmithInv_mul_left p B r hp hBInt hBNz
    have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right inv r r)
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right inv r r r (matEq_symm hBJ)
    have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc inv B J r r r r)
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left J r r r hBinv
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 (matMul_id_left J r r))))
  have hInvInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e) (localSmithInv p B r) r r) r r := by
    have heq := matEq_trans
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) hInvEq)
      (scaleMat_pPow_pInvPow p e (identityMat r) r r hp)
    exact integralRect_congr_matEq p _ (identityMat r) r r hp (wellFormedRect_scaleMat _ _ r r) heq
      (integralRect_identityMat p r hp)
  exact .andI hBInt (.andI hBNz hInvInt)

theorem isModLattice_id (p r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] isModLattice p (identityMat r) r e := by
  have hUni := RationalMatrixAlgebra.unimodular_identity p r hp
  have hIdInt := hUni.andE₁
  have hIdNz := (unimodular_det_unit p (identityMat r) (identityMat r) r hp hUni).andE₁
  have hInvEq : Γ ⊢[PRAAx] matEq (localSmithInv p (identityMat r) r) (identityMat r) r r :=
    matEq_trans (matEq_symm (matMul_id_left (localSmithInv p (identityMat r) r) r r))
      (localSmithInv_mul_right p (identityMat r) r hp hIdInt hIdNz)
  have hInvInt : Γ ⊢[PRAAx] integralRect p
      (scaleMat (pPow p e) (localSmithInv p (identityMat r) r) r r) r r := by
    have heq := scaleMat_congr_matEq (rationalEq_refl (pPow p e)) hInvEq
    exact integralRect_congr_matEq p _ (scaleMat (pPow p e) (identityMat r) r r) r r hp
      (wellFormedRect_scaleMat _ _ r r) heq
      (integralRect_scaleMat p (pPow p e) (identityMat r) r r hp (pPow_props p e hp).andE₁ hIdInt)
  exact .andI hIdInt (.andI hIdNz hInvInt)

theorem modLattice_det_val_bounds (p B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p (determinant B r))) (value p (determinant B r)) ⋏
      le (natVal p (determinant B r)) (r * e) := by
  let Binv := localSmithInv p B r
  let C := scaleMat (pPow p e) Binv r r
  have hBInt := hB.andE₁
  have hBNz := hB.andE₂.andE₁
  have hCInt := hB.andE₂.andE₂
  have hDetBInt := RationalDeterminantPrimeIntegral.determinant_integral p B r hp
    (integralMatrix_of_integralRect hBInt)
  have hNatEq := natVal_eq_value p (determinant B r) hp hDetBInt hBNz
  have hCB_eq : Γ ⊢[PRAAx] matEq (matMul C B r r r) (scaleMat (pPow p e) (identityMat r) r r) r r :=
    matEq_trans (scaleMat_mul_right (pPow p e) Binv B r r r)
      (scaleMat_congr_matEq (rationalEq_refl _) (localSmithInv_mul_left p B r hp hBInt hBNz))
  have hIdUni := RationalMatrixAlgebra.unimodular_identity p r hp
  have hIdNz := (unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni).andE₁
  have hIdDet := (unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni).andE₂
  have hScVal : Γ ⊢[PRAAx] nonzero (determinant (scaleMat (pPow p e) (identityMat r) r r) r) ⋏
      ZT.eq (value p (determinant (scaleMat (pPow p e) (identityMat r) r r) r))
        (ZT.ofNat r * ⟨e, zero⟩ + value p (determinant (identityMat r) r)) :=
    determinant_scaleMat_ratio_val p (identityMat r) r e zero hp hIdNz
  have hDetCB := det_val_of_matEq hp hCB_eq hScVal.andE₁
  have hCBNz := hDetCB.andE₁
  have hDetParts := det_val_split_mul hp (matEq_refl (matMul C B r r r) r r) hCBNz
  have hCNN : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant C r)) :=
    RationalDeterminantPrimeFloor.integral_nonnegative p C r hp (integralMatrix_of_integralRect hCInt)
  have hEqCB := hDetCB.andE₂
  have hSumZ : Γ ⊢[PRAAx] zle (ZT.ofNat zero + value p (determinant B r))
      (value p (determinant C r) + value p (determinant B r)) :=
    zle_add hCNN (zle_refl _)
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant B r))
      (ZT.ofNat (natVal p (determinant B r))) := by
    refine ZT.derive ?_
    rw [ZT.toZ_add, ZT.toZ_ofNat, ← ZT.toZ_eq hNatEq]
    simp only [Q.mk_zero, map_zero]
    ring
  have hR : Γ ⊢[PRAAx] ZT.eq (value p (determinant C r) + value p (determinant B r))
      (ZT.ofNat (r * e)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hDetParts.andE₂.andE₂
    have e2 := ZT.toZ_eq hEqCB
    have e3 := ZT.toZ_eq hScVal.andE₂
    have e4 := ZT.toZ_eq hIdDet
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat] at e1 e2 e3 e4 ⊢
    simp only [ZT.toZ, Q.mk_mul, map_mul, Q.mk_zero, map_zero, _root_.sub_zero,
      _root_.add_zero] at e1 e2 e3 e4 ⊢
    linear_combination -e1 + e2 + e3 + e4
  exact .andI hNatEq (le_of_zle_ofNat (zle_congr hL hR hSumZ))

/-- Exact `ℤ_(p)/p^e`-length `r * e - v_p(det B)` of the submodule represented by `B`. -/
def modLen (p B r e : PTm n) : PTm n :=
  PTm.monus (r * e) (natVal p (determinant B r))

ipra_subst modLen [PTm.subst_monus, PTm.subst_mul, subst_natVal, subst_determinant]

theorem modLen_add_det_val (p B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] modLen p B r e + natVal p (determinant B r) ≐ r * e :=
  (add_comm (modLen p B r e) _).eqTrans (eq_add_of_le (modLattice_det_val_bounds p B r e hp hB).andE₂).eqSymm

theorem toZ_modLen (p B r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (modLen p B r e)) (ZT.ofNat (r * e) - value p (determinant B r)) := by
  have hb := modLattice_det_val_bounds p B r e hp hB
  have hadd := natEq (modLen_add_det_val p B r e hp hB)
  refine ZT.derive ?_
  have ev := ZT.toZ_eq hb.andE₁
  simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_add, map_add] at ev hadd ⊢
  linear_combination hadd - ev

theorem modLen_congr_matEq {p B₁ B₂ r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r e)
    (heq : Γ ⊢[PRAAx] matEq B₁ B₂ r r) :
    Γ ⊢[PRAAx] modLen p B₁ r e ≐ modLen p B₂ r e := by
  have hD₁ := RationalDeterminantPrimeIntegral.determinant_integral p B₁ r hp
    (integralMatrix_of_integralRect hB₁.andE₁)
  have hD₂ := RationalDeterminantPrimeIntegral.determinant_integral p B₂ r hp
    (integralMatrix_of_integralRect hB₂.andE₁)
  have hN := natVal_congr_rationalEq p (determinant B₁ r) (determinant B₂ r) hp hD₁ hD₂
    hB₂.andE₂.andE₁ (determinant_congr_matEq B₁ B₂ r heq)
  exact congrMonus (.eqRefl (r * e)) hN

theorem modLen_scale_id (p r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] modLen p (scaleMat (pPow p e) (identityMat r) r r) r e ≐ zero := by
  have hL := isModLattice_scale_id p r e hp
  have hIdUni := RationalMatrixAlgebra.unimodular_identity p r hp
  have hIdDet := unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni
  have hScVal : Γ ⊢[PRAAx] nonzero (determinant (scaleMat (pPow p e) (identityMat r) r r) r) ⋏
      ZT.eq (value p (determinant (scaleMat (pPow p e) (identityMat r) r r) r))
        (ZT.ofNat r * ⟨e, zero⟩ + value p (determinant (identityMat r) r)) :=
    determinant_scaleMat_ratio_val p (identityMat r) r e zero hp hIdDet.andE₁
  have hz : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (modLen p (scaleMat (pPow p e) (identityMat r) r r) r e))
      (ZT.ofNat zero) := by
    refine zt_eq_trans (toZ_modLen p _ r e hp hL) (ZT.derive ?_)
    have e1 := ZT.toZ_eq hScVal.andE₂
    have e2 := ZT.toZ_eq hIdDet.andE₂
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat] at e1 e2 ⊢
    simp only [ZT.toZ, Q.mk_mul, map_mul, Q.mk_zero, map_zero, _root_.sub_zero,
      _root_.add_zero] at e1 e2 ⊢
    linear_combination -e1 - e2
  exact le_antisymm
    (le_of_zle_ofNat (zle_congr (zt_eq_symm hz) (zt_eq_refl _) (zle_refl _))) (zero_le _)

theorem modLen_id (p r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] modLen p (identityMat r) r e ≐ r * e := by
  have hL := isModLattice_id p r e hp
  have hIdUni := RationalMatrixAlgebra.unimodular_identity p r hp
  have hIdDet := unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni
  have hz : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (modLen p (identityMat r) r e)) (ZT.ofNat (r * e)) := by
    refine zt_eq_trans (toZ_modLen p (identityMat r) r e hp hL) (ZT.derive ?_)
    have e1 := ZT.toZ_eq hIdDet.andE₂
    simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero] at e1 ⊢
    linear_combination -e1
  exact le_antisymm
    (le_of_zle_ofNat (zle_congr (zt_eq_symm hz) (zt_eq_refl _) (zle_refl _)))
    (le_of_zle_ofNat (zle_congr (zt_eq_refl _) (zt_eq_symm hz) (zle_refl _)))

/-- Lattice inclusion `Λ₁ ⊆ Λ₂` (`B₁ · B₂⁻¹` is `p`-integral). -/
def subModLattice (p B₁ B₂ r : PTm n) : Fm PTm n :=
  integralRect p (matMul B₁ (localSmithInv p B₂ r) r r r) r r

@[simp] theorem subst_subModLattice {l : ℕ} (σ : Fin n → PTm l) (p B₁ B₂ r : PTm n) :
    (subModLattice p B₁ B₂ r).subst σ =
      subModLattice (Syn.subst σ p) (Syn.subst σ B₁) (Syn.subst σ B₂) (Syn.subst σ r) := by
  simp only [subModLattice, subst_integralRect, subst_matMul, subst_localSmithInv]

theorem subModLattice_of_factor {p B₁ B₂ X r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₂Int : Γ ⊢[PRAAx] integralRect p B₂ r r) (hB₂Nz : Γ ⊢[PRAAx] nonzero (determinant B₂ r))
    (hX : Γ ⊢[PRAAx] integralRect p X r r) (hfac : Γ ⊢[PRAAx] matEq B₁ (matMul X B₂ r r r) r r) :
    Γ ⊢[PRAAx] subModLattice p B₁ B₂ r := by
  have heq : Γ ⊢[PRAAx] matEq (matMul B₁ (localSmithInv p B₂ r) r r r) X r r := by
    have q1 := matMul_congr_left (localSmithInv p B₂ r) r r r hfac
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc X B₂ (localSmithInv p B₂ r) r r r r
    have q3 := matMul_congr_right X r r r (localSmithInv_mul_right p B₂ r hp hB₂Int hB₂Nz)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matMul_id_right X r r)))
  exact integralRect_congr_matEq p _ X r r hp (wellFormedRect_matMul _ _ r r r) heq hX

theorem subModLattice_factor {p B₁ B₂ r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₂Int : Γ ⊢[PRAAx] integralRect p B₂ r r) (hB₂Nz : Γ ⊢[PRAAx] nonzero (determinant B₂ r)) :
    Γ ⊢[PRAAx] matEq B₁ (matMul (matMul B₁ (localSmithInv p B₂ r) r r r) B₂ r r r) r r := by
  have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right B₁ r r)
  have q2 := matMul_congr_right B₁ r r r (matEq_symm (localSmithInv_mul_left p B₂ r hp hB₂Int hB₂Nz))
  have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc B₁ (localSmithInv p B₂ r) B₂ r r r r)
  exact matEq_trans q1 (matEq_trans q2 q3)

theorem subModLattice_refl {p B r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r)) :
    Γ ⊢[PRAAx] subModLattice p B B r :=
  integralRect_congr_matEq p (matMul B (localSmithInv p B r) r r r) (identityMat r) r r hp
    (wellFormedRect_matMul _ _ r r r) (localSmithInv_mul_right p B r hp hBInt hBNz)
    (integralRect_identityMat p r hp)

theorem subModLattice_trans {p B₁ B₂ B₃ r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₂Int : Γ ⊢[PRAAx] integralRect p B₂ r r) (hB₂Nz : Γ ⊢[PRAAx] nonzero (determinant B₂ r))
    (h12 : Γ ⊢[PRAAx] subModLattice p B₁ B₂ r) (h23 : Γ ⊢[PRAAx] subModLattice p B₂ B₃ r) :
    Γ ⊢[PRAAx] subModLattice p B₁ B₃ r := by
  let X12 := matMul B₁ (localSmithInv p B₂ r) r r r
  let X23 := matMul B₂ (localSmithInv p B₃ r) r r r
  have heq : Γ ⊢[PRAAx] matEq (matMul B₁ (localSmithInv p B₃ r) r r r)
      (matMul X12 X23 r r r) r r := by
    have q1 := matMul_congr_left (localSmithInv p B₃ r) r r r
      (subModLattice_factor (B₁ := B₁) hp hB₂Int hB₂Nz)
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc X12 B₂ (localSmithInv p B₃ r) r r r r
    exact matEq_trans q1 q2
  exact integralRect_congr_matEq p _ (matMul X12 X23 r r r) r r hp
    (wellFormedRect_matMul _ _ r r r) heq (integralRect_matMul p X12 X23 r r r hp h12 h23)

theorem subModLattice_congr_matEq {p A₁ A₂ B₁ B₂ r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB₁Int : Γ ⊢[PRAAx] integralRect p B₁ r r) (hB₁Nz : Γ ⊢[PRAAx] nonzero (determinant B₁ r))
    (hB₂Int : Γ ⊢[PRAAx] integralRect p B₂ r r) (hB₂Nz : Γ ⊢[PRAAx] nonzero (determinant B₂ r))
    (hA : Γ ⊢[PRAAx] matEq A₁ A₂ r r) (hB : Γ ⊢[PRAAx] matEq B₁ B₂ r r)
    (hsub : Γ ⊢[PRAAx] subModLattice p A₁ B₁ r) :
    Γ ⊢[PRAAx] subModLattice p A₂ B₂ r := by
  have hInv := localSmithInv_congr_matEq hp hB₁Int hB₁Nz hB₂Int hB₂Nz hB
  exact integralRect_congr_matEq p (matMul A₂ (localSmithInv p B₂ r) r r r)
    (matMul A₁ (localSmithInv p B₁ r) r r r) r r hp (wellFormedRect_matMul _ _ r r r)
    (matEq_trans (matMul_congr_left (localSmithInv p B₂ r) r r r (matEq_symm hA))
      (matMul_congr_right A₁ r r r (matEq_symm hInv))) hsub

theorem subModLattice_of_scale_id {p B r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) :
    Γ ⊢[PRAAx] subModLattice p (scaleMat (pPow p e) (identityMat r) r r) B r := by
  have heq : Γ ⊢[PRAAx] matEq
      (matMul (scaleMat (pPow p e) (identityMat r) r r) (localSmithInv p B r) r r r)
      (scaleMat (pPow p e) (localSmithInv p B r) r r) r r :=
    matEq_trans (scaleMat_mul_right (pPow p e) (identityMat r) (localSmithInv p B r) r r r)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left (localSmithInv p B r) r r))
  exact integralRect_congr_matEq p _ _ r r hp (wellFormedRect_matMul _ _ r r r) heq hB.andE₂.andE₂

theorem subModLattice_to_id {p B r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) :
    Γ ⊢[PRAAx] subModLattice p B (identityMat r) r := by
  have hIdUni := RationalMatrixAlgebra.unimodular_identity p r hp
  have hIdNz := (unimodular_det_unit p (identityMat r) (identityMat r) r hp hIdUni).andE₁
  exact subModLattice_of_factor hp hIdUni.andE₁ hIdNz hBInt (matEq_symm (matMul_id_right B r r))

theorem modLen_le_of_subModLattice (p B₁ B₂ r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (h₂ : Γ ⊢[PRAAx] isModLattice p B₂ r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p B₁ B₂ r) :
    Γ ⊢[PRAAx] le (modLen p B₁ r e) (modLen p B₂ r e) := by
  let X := matMul B₁ (localSmithInv p B₂ r) r r r
  have hfac := subModLattice_factor (B₁ := B₁) hp h₂.andE₁ h₂.andE₂.andE₁
  have hDet := det_val_split_mul hp hfac h₁.andE₂.andE₁
  have hXNN : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant X r)) :=
    RationalDeterminantPrimeFloor.integral_nonnegative p X r hp (integralMatrix_of_integralRect hsub)
  have hValLe : Γ ⊢[PRAAx] zle (value p (determinant B₂ r)) (value p (determinant B₁ r)) := by
    have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant B₂ r))
        (value p (determinant B₂ r)) := by
      refine ZT.derive ?_
      rw [ZT.toZ_add, ZT.toZ_ofNat]
      simp only [Q.mk_zero, map_zero, _root_.zero_add]
    exact zle_congr hL (zt_eq_symm hDet.andE₂.andE₂) (zle_add hXNN (zle_refl _))
  have hL1 := toZ_modLen p B₁ r e hp h₁
  have hL2 := toZ_modLen p B₂ r e hp h₂
  exact le_of_zle_ofNat (zle_congr (zt_eq_symm hL1) (zt_eq_symm hL2)
    (zle_add (zle_refl (ZT.ofNat (r * e))) (zle_neg hValLe)))

/-- Span of the `k` rows of `G` (`k × r`) stabilized by `p^e ℤ_(p)^r`, yielding an `r × r`
module lattice basis in `ℤ_(p)^r`. -/
def spanModLattice (p G k r e : PTm n) : PTm n :=
  rowBasis p (vcatMat G (scaleMat (pPow p e) (identityMat r) r r) k r r) (k + r) r

ipra_subst spanModLattice [subst_rowBasis, subst_vcatMat, subst_scaleMat, subst_pPow, subst_identityMat]

theorem spanModLattice_fullColRank (p G k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] hasFullColRank p (vcatMat G (scaleMat (pPow p e) (identityMat r) r r) k r r) (k + r) r := by
  let S := vcatMat G (scaleMat (pPow p e) (identityMat r) r r) k r r
  let C := hcatMat (zeroMat r k) (identityMat r) r k r
  have hCInt : Γ ⊢[PRAAx] integralRect p C r (k + r) :=
    integralRect_hcatMat p (zeroMat r k) (identityMat r) r k r
      (integralRect_zeroMat p r k hp) (integralRect_identityMat p r hp)
  have hCS : Γ ⊢[PRAAx] matEq (matMul C S r (k + r) r)
      (scaleMat (pPow p e) (identityMat r) r r) r r := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (zeroMat r k) (identityMat r) G
      (scaleMat (pPow p e) (identityMat r) r r) r k r r
    have p2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matMul_zero_left r k r G)
      (matMul_id_left (scaleMat (pPow p e) (identityMat r) r r) r r)
    exact matEq_trans p1 (matEq_trans p2 (matAdd_zero_left _ r r))
  have hIdNz := (unimodular_det_unit p (identityMat r) (identityMat r) r hp
    (RationalMatrixAlgebra.unimodular_identity p r hp)).andE₁
  have hScNz : Γ ⊢[PRAAx] nonzero (determinant (scaleMat (pPow p e) (identityMat r) r r) r) :=
    (determinant_scaleMat_ratio_val p (identityMat r) r e zero hp hIdNz).andE₁
  have hCSNz := (det_val_of_matEq hp hCS hScNz).andE₁
  exact fullColRank_of_witness p S C (k + r) r hp (ipra_le_add_left r k) hCInt hCSNz

theorem isModLattice_spanModLattice (p G k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hG : Γ ⊢[PRAAx] integralRect p G k r) :
    Γ ⊢[PRAAx] isModLattice p (spanModLattice p G k r e) r e := by
  let P := scaleMat (pPow p e) (identityMat r) r r
  let S := vcatMat G P k r r
  let L := rowBasis p S (k + r) r
  have hkr : Γ ⊢[PRAAx] le r (k + r) := ipra_le_add_left r k
  have hPInt : Γ ⊢[PRAAx] integralRect p P r r :=
    integralRect_scaleMat p (pPow p e) (identityMat r) r r hp
      (pPow_props p e hp).andE₁ (integralRect_identityMat p r hp)
  have hSInt : Γ ⊢[PRAAx] integralRect p S (k + r) r := integralRect_vcatMat p G P k r r hG hPInt
  have hCoordInt := rowBasisCoord_integral p S (k + r) r hp hkr
  have hLInt : Γ ⊢[PRAAx] integralRect p L r r := integralRect_matMul p _ S r (k + r) r hp hCoordInt hSInt
  have hLNz := (rowBasis_det_val p S (k + r) r hp hkr (spanModLattice_fullColRank p G k r e hp)).andE₁
  have hSpanEq := rowBasis_span_eq p S (k + r) r hp hkr
  have hSpanInt := rowBasisSpan_integral p S (k + r) r hp hkr
  let R2 := subMat (rowBasisSpan p S (k + r) r) k zero r r
  have hR2Int : Γ ⊢[PRAAx] integralRect p R2 r r :=
    integralRect_subMat p (rowBasisSpan p S (k + r) r) k zero r r (k + r) r
      (le_refl (k + r)) (le_congr (ipra_zero_add r).eqSymm (.eqRefl _) (le_refl r)) hSpanInt
  have hPL : Γ ⊢[PRAAx] matEq P (matMul R2 L r r r) r r := by
    have q1 := matEq_subMat (r0 := k) (c0 := zero) (M := r) (N := r) (M' := k + r) (N' := r)
      (le_refl (k + r)) (le_congr (ipra_zero_add r).eqSymm (.eqRefl _) (le_refl r)) hSpanEq
    have q2 : Γ ⊢[PRAAx] _ := RationalLocalDefect.matEq_subMat_vcat_bot G P k r r
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows (rowBasisSpan p S (k + r) r) L k r (k + r) r r
      (le_refl (k + r)))
    exact matEq_trans (matEq_symm q2) (matEq_trans q1 q3)
  have hInvEq : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p L r) r r) R2 r r := by
    let Linv := localSmithInv p L r
    have q1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matEq_symm (matMul_id_left Linv r r))
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_right (pPow p e) (identityMat r) Linv r r r)
    have q3 := matMul_congr_left Linv r r r hPL
    have q4 : Γ ⊢[PRAAx] _ := matMul_assoc R2 L Linv r r r r
    have q5 := matMul_congr_right R2 r r r (localSmithInv_mul_right p L r hp hLInt hLNz)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 (matEq_trans q5 (matMul_id_right R2 r r)))))
  have hInvInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e) (localSmithInv p L r) r r) r r :=
    integralRect_congr_matEq p _ R2 r r hp (wellFormedRect_scaleMat _ _ r r) hInvEq hR2Int
  exact .andI hLInt (.andI hLNz hInvInt)

theorem spanModLattice_contains_rows (p G k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let R1 := subMat (rowBasisSpan p (vcatMat G (scaleMat (pPow p e) (identityMat r) r r) k r r) (k + r) r)
      zero zero k r
    Γ ⊢[PRAAx] integralRect p R1 k r ⋏ matEq G (matMul R1 (spanModLattice p G k r e) k r r) k r := by
  intro R1
  let S := vcatMat G (scaleMat (pPow p e) (identityMat r) r r) k r r
  let L := rowBasis p S (k + r) r
  have hkr : Γ ⊢[PRAAx] le r (k + r) := ipra_le_add_left r k
  have hSpanInt := rowBasisSpan_integral p S (k + r) r hp hkr
  have hR1Int : Γ ⊢[PRAAx] integralRect p R1 k r :=
    integralRect_subMat_zero p (rowBasisSpan p S (k + r) r) k r (k + r) r
      (ipra_le_add_right k r) (le_refl r) hSpanInt
  have hSpanEq := rowBasis_span_eq p S (k + r) r hp hkr
  have hGeq : Γ ⊢[PRAAx] matEq G (matMul R1 L k r r) k r := by
    have q1 := matEq_subMat_zero (ipra_le_add_right k r) (le_refl r) hSpanEq
    have q2 : Γ ⊢[PRAAx] _ := RationalLocalDefect.matEq_subMat_vcat_top G
      (scaleMat (pPow p e) (identityMat r) r r) k r r
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_topRows (rowBasisSpan p S (k + r) r) L k (k + r) r r
      (ipra_le_add_right k r))
    exact matEq_trans (matEq_symm q2) (matEq_trans q1 q3)
  exact .andI hR1Int hGeq

theorem spanModLattice_universal (p G B k r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hG : Γ ⊢[PRAAx] integralRect p (matMul G (localSmithInv p B r) k r r) k r) :
    Γ ⊢[PRAAx] subModLattice p (spanModLattice p G k r e) B r := by
  let P := scaleMat (pPow p e) (identityMat r) r r
  let S := vcatMat G P k r r
  let Binv := localSmithInv p B r
  let X1 := matMul G Binv k r r
  let X2 := scaleMat (pPow p e) Binv r r
  let X := vcatMat X1 X2 k r r
  have hXInt : Γ ⊢[PRAAx] integralRect p X (k + r) r := integralRect_vcatMat p X1 X2 k r r hG hB.andE₂.andE₂
  have hPB : Γ ⊢[PRAAx] matEq P (matMul X2 B r r r) r r := by
    have q3 := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (localSmithInv_mul_left p B r hp hB.andE₁ hB.andE₂.andE₁)
    have q4 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (pPow p e) Binv B r r r
    exact matEq_trans (matEq_symm q3) (matEq_symm q4)
  have hGB : Γ ⊢[PRAAx] matEq G (matMul X1 B k r r) k r := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right G k r)
    have q2 := matMul_congr_right G k r r (matEq_symm (localSmithInv_mul_left p B r hp hB.andE₁ hB.andE₂.andE₁))
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc G Binv B k r r r)
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hSB : Γ ⊢[PRAAx] matEq S (matMul X B (k + r) r r) (k + r) r :=
    matEq_trans (matEq_vcatMat hGB hPB) (matEq_symm (matMul_vcat_left X1 X2 B k r r r))
  have hCoord := rowBasisCoord_integral p S (k + r) r hp (ipra_le_add_left r k)
  let C := matMul (rowBasisCoord p S (k + r) r) X r (k + r) r
  have hCInt : Γ ⊢[PRAAx] integralRect p C r r := integralRect_matMul p _ X r (k + r) r hp hCoord hXInt
  have hSpanFac : Γ ⊢[PRAAx] matEq (spanModLattice p G k r e) (matMul C B r r r) r r :=
    matEq_trans (matMul_congr_right (rowBasisCoord p S (k + r) r) r (k + r) r hSB)
      (matEq_symm (matMul_assoc (rowBasisCoord p S (k + r) r) X B r (k + r) r r))
  exact subModLattice_of_factor hp hB.andE₁ hB.andE₂.andE₁ hCInt hSpanFac

/-- Sum of two `r`-dimensional `p`-local row lattices. -/
def sumModLattice (p B₁ B₂ r : PTm n) : PTm n :=
  rowBasis p (vcatMat B₁ B₂ r r r) (r + r) r

ipra_subst sumModLattice [subst_rowBasis, subst_vcatMat]

theorem isModLattice_sumModLattice (p B₁ B₂ r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (h₂ : Γ ⊢[PRAAx] integralRect p B₂ r r) :
    Γ ⊢[PRAAx] isModLattice p (sumModLattice p B₁ B₂ r) r e := by
  let S := vcatMat B₁ B₂ r r r
  let L := sumModLattice p B₁ B₂ r
  have hrr : Γ ⊢[PRAAx] le r (r + r) := ipra_le_add_right r r
  have hSInt : Γ ⊢[PRAAx] integralRect p S (r + r) r := integralRect_vcatMat p B₁ B₂ r r r h₁.andE₁ h₂
  have hCoordInt := rowBasisCoord_integral p S (r + r) r hp hrr
  have hLInt : Γ ⊢[PRAAx] integralRect p L r r := integralRect_matMul p _ S r (r + r) r hp hCoordInt hSInt
  have hSrank : Γ ⊢[PRAAx] hasFullColRank p S (r + r) r := by
    let C := hcatMat (identityMat r) (zeroMat r r) r r r
    have hCInt : Γ ⊢[PRAAx] integralRect p C r (r + r) :=
      integralRect_hcatMat p (identityMat r) (zeroMat r r) r r r
        (integralRect_identityMat p r hp) (integralRect_zeroMat p r r hp)
    have hCS : Γ ⊢[PRAAx] matEq (matMul C S r (r + r) r) B₁ r r := by
      have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (identityMat r) (zeroMat r r) B₁ B₂ r r r r
      have p2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matMul_id_left B₁ r r) (matMul_zero_left r r r B₂)
      exact matEq_trans p1 (matEq_trans p2 (matAdd_zero_right B₁ r r))
    have hCSNz := (det_val_of_matEq hp hCS h₁.andE₂.andE₁).andE₁
    exact fullColRank_of_witness p S C (r + r) r hp hrr hCInt hCSNz
  have hLNz := (rowBasis_det_val p S (r + r) r hp hrr hSrank).andE₁
  have hSpanInt := rowBasisSpan_integral p S (r + r) r hp hrr
  let R1 := subMat (rowBasisSpan p S (r + r) r) zero zero r r
  have hR1Int : Γ ⊢[PRAAx] integralRect p R1 r r :=
    integralRect_subMat_zero p (rowBasisSpan p S (r + r) r) r r (r + r) r hrr (le_refl r) hSpanInt
  have hSpanEq := rowBasis_span_eq p S (r + r) r hp hrr
  have hB1L : Γ ⊢[PRAAx] matEq B₁ (matMul R1 L r r r) r r := by
    have q1 := matEq_subMat_zero hrr (le_refl r) hSpanEq
    have q2 : Γ ⊢[PRAAx] _ := RationalLocalDefect.matEq_subMat_vcat_top B₁ B₂ r r r
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_topRows (rowBasisSpan p S (r + r) r) L r (r + r) r r hrr)
    exact matEq_trans (matEq_symm q2) (matEq_trans q1 q3)
  let B1inv := localSmithInv p B₁ r
  let Q := matMul (scaleMat (pPow p e) B1inv r r) R1 r r r
  have hQInt : Γ ⊢[PRAAx] integralRect p Q r r :=
    integralRect_matMul p _ R1 r r r hp h₁.andE₂.andE₂ hR1Int
  have hInvEq : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p L r) r r) Q r r := by
    let Linv := localSmithInv p L r
    have s0 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matEq_symm (matMul_id_left Linv r r))
    have s1 := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matMul_congr_left Linv r r r (matEq_symm (localSmithInv_mul_left p B₁ r hp h₁.andE₁ h₁.andE₂.andE₁)))
    have s2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matMul_assoc B1inv B₁ Linv r r r r)
    have s3 := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matMul_congr_right B1inv r r r
        (matMul_congr_left Linv r r r hB1L))
    have s4 := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matMul_congr_right B1inv r r r
        (matEq_trans (matMul_assoc R1 L Linv r r r r)
          (matEq_trans (matMul_congr_right R1 r r r (localSmithInv_mul_right p L r hp hLInt hLNz))
            (matMul_id_right R1 r r))))
    have s5 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_right (pPow p e) B1inv R1 r r r)
    exact matEq_trans s0 (matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 s5))))
  have hInvInt : Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e) (localSmithInv p L r) r r) r r :=
    integralRect_congr_matEq p _ Q r r hp (wellFormedRect_scaleMat _ _ r r) hInvEq hQInt
  exact .andI hLInt (.andI hLNz hInvInt)

theorem subModLattice_sum_left (p B₁ B₂ r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (h₂ : Γ ⊢[PRAAx] integralRect p B₂ r r) :
    Γ ⊢[PRAAx] subModLattice p B₁ (sumModLattice p B₁ B₂ r) r := by
  let S := vcatMat B₁ B₂ r r r
  let L := sumModLattice p B₁ B₂ r
  have hrr : Γ ⊢[PRAAx] le r (r + r) := ipra_le_add_right r r
  have hL := isModLattice_sumModLattice p B₁ B₂ r e hp h₁ h₂
  have hSpanInt := rowBasisSpan_integral p S (r + r) r hp hrr
  let R1 := subMat (rowBasisSpan p S (r + r) r) zero zero r r
  have hR1Int : Γ ⊢[PRAAx] integralRect p R1 r r :=
    integralRect_subMat_zero p (rowBasisSpan p S (r + r) r) r r (r + r) r hrr (le_refl r) hSpanInt
  have hSpanEq := rowBasis_span_eq p S (r + r) r hp hrr
  have hEq : Γ ⊢[PRAAx] matEq B₁ (matMul R1 L r r r) r r := by
    have q1 := matEq_subMat_zero hrr (le_refl r) hSpanEq
    have q2 : Γ ⊢[PRAAx] _ := RationalLocalDefect.matEq_subMat_vcat_top B₁ B₂ r r r
    have q3 := matEq_symm (matMul_topRows (rowBasisSpan p S (r + r) r) L r (r + r) r r hrr)
    exact matEq_trans (matEq_symm q2) (matEq_trans q1 q3)
  exact subModLattice_of_factor hp hL.andE₁ hL.andE₂.andE₁ hR1Int hEq

theorem subModLattice_sum_right (p B₁ B₂ r e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (h₂ : Γ ⊢[PRAAx] integralRect p B₂ r r) :
    Γ ⊢[PRAAx] subModLattice p B₂ (sumModLattice p B₁ B₂ r) r := by
  let S := vcatMat B₁ B₂ r r r
  let L := sumModLattice p B₁ B₂ r
  have hrr : Γ ⊢[PRAAx] le r (r + r) := ipra_le_add_right r r
  have hL := isModLattice_sumModLattice p B₁ B₂ r e hp h₁ h₂
  have hSpanInt := rowBasisSpan_integral p S (r + r) r hp hrr
  let R2 := subMat (rowBasisSpan p S (r + r) r) r zero r r
  have hR2Int : Γ ⊢[PRAAx] integralRect p R2 r r :=
    integralRect_subMat p (rowBasisSpan p S (r + r) r) r zero r r (r + r) r
      (le_refl (r + r)) (le_congr (ipra_zero_add r).eqSymm (.eqRefl _) (le_refl r)) hSpanInt
  have hSpanEq := rowBasis_span_eq p S (r + r) r hp hrr
  have hEq : Γ ⊢[PRAAx] matEq B₂ (matMul R2 L r r r) r r := by
    have q1 := matEq_subMat (r0 := r) (c0 := zero) (M := r) (N := r) (M' := r + r) (N' := r)
      (le_refl (r + r)) (le_congr (ipra_zero_add r).eqSymm (.eqRefl _) (le_refl r)) hSpanEq
    have q2 : Γ ⊢[PRAAx] _ := RationalLocalDefect.matEq_subMat_vcat_bot B₁ B₂ r r r
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_rows (rowBasisSpan p S (r + r) r) L r r (r + r) r r (le_refl (r + r)))
    exact matEq_trans (matEq_symm q2) (matEq_trans q1 q3)
  exact subModLattice_of_factor hp hL.andE₁ hL.andE₂.andE₁ hR2Int hEq

theorem sumModLattice_universal (p B₁ B₂ B r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r))
    (h1 : Γ ⊢[PRAAx] subModLattice p B₁ B r) (h2 : Γ ⊢[PRAAx] subModLattice p B₂ B r) :
    Γ ⊢[PRAAx] subModLattice p (sumModLattice p B₁ B₂ r) B r := by
  let S := vcatMat B₁ B₂ r r r
  let Binv := localSmithInv p B r
  let X1 := matMul B₁ Binv r r r
  let X2 := matMul B₂ Binv r r r
  let X := vcatMat X1 X2 r r r
  have hXInt : Γ ⊢[PRAAx] integralRect p X (r + r) r := integralRect_vcatMat p X1 X2 r r r h1 h2
  have hSB : Γ ⊢[PRAAx] matEq S (matMul X B (r + r) r r) (r + r) r :=
    matEq_trans
      (matEq_vcatMat (subModLattice_factor (B₁ := B₁) hp hBInt hBNz)
        (subModLattice_factor (B₁ := B₂) hp hBInt hBNz))
      (matEq_symm (matMul_vcat_left X1 X2 B r r r r))
  have hCoord := rowBasisCoord_integral p S (r + r) r hp (ipra_le_add_right r r)
  let C := matMul (rowBasisCoord p S (r + r) r) X r (r + r) r
  have hCInt : Γ ⊢[PRAAx] integralRect p C r r := integralRect_matMul p _ X r (r + r) r hp hCoord hXInt
  have hFac : Γ ⊢[PRAAx] matEq (sumModLattice p B₁ B₂ r) (matMul C B r r r) r r :=
    matEq_trans (matMul_congr_right (rowBasisCoord p S (r + r) r) r (r + r) r hSB)
      (matEq_symm (matMul_assoc (rowBasisCoord p S (r + r) r) X B r (r + r) r r))
  exact subModLattice_of_factor hp hBInt hBNz hCInt hFac

private def sumSeqBase : PTm 1 :=
  let p := fstT (var 0)
  let r := fstT (sndT (var 0))
  let e := fstT (sndT (sndT (var 0)))
  scaleMat (pPow p e) (identityMat r) r r

private def sumSeqStep (F : PTm 2) : PTm 3 :=
  let a := var 2
  let p := fstT a
  let r := fstT (sndT a)
  let param := sndT (sndT (sndT a))
  sumModLattice p (var 1) (inst2 F (var 0) param) r

/-- Bounded sum of `M` parameterized `r × r` lattices `inst2 F i param` (`i < M`),
stabilized at `p^e ℤ_(p)^r`. -/
def sumModLatticeSeq (F : PTm 2) (p r e M param : PTm n) : PTm n :=
  ap2 (rec2 sumSeqBase (sumSeqStep F)) M (pairT p (pairT r (pairT e param)))

theorem subst_sumModLatticeSeq {l : ℕ} (σ : Fin n → PTm l) (F : PTm 2) (p r e M param : PTm n) :
    Syn.subst σ (sumModLatticeSeq F p r e M param) =
      sumModLatticeSeq F (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ e)
        (Syn.subst σ M) (Syn.subst σ param) := by
  simp only [sumModLatticeSeq, subst_ap2, subst_pairT]

private theorem sumModLatticeSeq_zero (F : PTm 2) (p r e param : PTm n) :
    Γ ⊢[PRAAx] sumModLatticeSeq F p r e zero param ≐
      scaleMat (pPow p e) (identityMat r) r r := by
  let arg := pairT p (pairT r (pairT e param))
  have e0 := rec2_zero (Γ := Γ) sumSeqBase (sumSeqStep F) arg
  simp only [sumSeqBase, subst_scaleMat, subst_pPow, subst_identityMat, subst_fstT, subst_sndT,
    Syn.subst_var] at e0
  have hp : Γ ⊢[PRAAx] fstT arg ≐ p := fst_pair _ _
  have hr : Γ ⊢[PRAAx] fstT (sndT arg) ≐ r :=
    (congrFst (snd_pair p _)).eqTrans (fst_pair _ _)
  have he : Γ ⊢[PRAAx] fstT (sndT (sndT arg)) ≐ e :=
    (congrFst ((congrSnd (snd_pair p _)).eqTrans (snd_pair r _))).eqTrans (fst_pair _ _)
  exact e0.eqTrans (by
    ipra_congr (scaleMat (pPow (var 0) (var 2)) (identityMat (var 1)) (var 1) (var 1) : PTm 3)
      with [hp, hr, he] using [subst_scaleMat, subst_pPow, subst_identityMat])

private theorem sumModLatticeSeq_succ (F : PTm 2) (p r e j param : PTm n) :
    Γ ⊢[PRAAx] sumModLatticeSeq F p r e (succ j) param ≐
      sumModLattice p (sumModLatticeSeq F p r e j param) (inst2 F j param) r := by
  let arg := pairT p (pairT r (pairT e param))
  have e1 := rec2_succ (Γ := Γ) sumSeqBase (sumSeqStep F) j arg
  simp only [sumSeqStep, subst_sumModLattice, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e1
  have hp : Γ ⊢[PRAAx] fstT arg ≐ p := fst_pair _ _
  have hr : Γ ⊢[PRAAx] fstT (sndT arg) ≐ r :=
    (congrFst (snd_pair p _)).eqTrans (fst_pair _ _)
  have hparam : Γ ⊢[PRAAx] sndT (sndT (sndT arg)) ≐ param :=
    (congrSnd ((congrSnd (snd_pair p _)).eqTrans (snd_pair r _))).eqTrans (snd_pair e _)
  change Γ ⊢[PRAAx] sumModLatticeSeq F p r e (succ j) param ≐
      sumModLattice (fstT arg) (sumModLatticeSeq F p r e j param)
        (Syn.subst ![j, sndT (sndT (sndT arg))] F) (fstT (sndT arg)) at e1
  have hF : Γ ⊢[PRAAx] Syn.subst ![j, sndT (sndT (sndT arg))] F ≐ inst2 F j param := by
    have hσ : ∀ i : Fin 2, Γ ⊢[PRAAx] (![j, sndT (sndT (sndT arg))] : Fin 2 → PTm n) i ≐
        ![j, param] i := by
      intro i; fin_cases i
      · exact .eqRefl j
      · exact hparam
    exact Prf.eqCongr F hσ
  exact e1.eqTrans (by
    ipra_congr (sumModLattice (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [hp, .eqRefl _, hF, hr] using [subst_sumModLattice])

private theorem sumModLatticeSeq_prefix_isModLattice (F : PTm 2) (p r e t M param : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t M)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      integralRect (Syn.shift p) (inst2 F (var 0) (Syn.shift param)) (Syn.shift r) (Syn.shift r))) :
    Γ ⊢[PRAAx] isModLattice p (sumModLatticeSeq F p r e t param) r e := by
  let p₁ := Syn.shift p; let r₁ := Syn.shift r; let e₁ := Syn.shift e
  let M₁ := Syn.shift M; let param₁ := Syn.shift param
  let S₁ (t : PTm (n + 1)) := sumModLatticeSeq F p₁ r₁ e₁ t param₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) M₁)
      (.and (integralRectB p₁ (S₁ (var 0)) r₁ r₁)
        (.and (nonzeroB (determinant (S₁ (var 0)) r₁))
          (integralRectB p₁ (scaleMat (pPow p₁ e₁) (localSmithInv p₁ (S₁ (var 0)) r₁) r₁ r₁) r₁ r₁)))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) M₁ ⟶ isModLattice p₁ (S₁ (var 0)) r₁ e₁
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      have hp0 : (le zero M :: Γ) ⊢[PRAAx] prime p := hp.wk
      have h0 := sumModLatticeSeq_zero (Γ := le zero M :: Γ) F p r e param
      have hSc := isModLattice_scale_id (Γ := le zero M :: Γ) p r e hp0
      have hM0 : (le zero M :: Γ) ⊢[PRAAx] isModLattice p (sumModLatticeSeq F p r e zero param) r e := by
        ipra_eqSubsts (isModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
          with [.eqRefl p, h0.eqSymm, .eqRefl r, .eqRefl e] from hSc using [subst_isModLattice]
      simpa only [invFm, S₁, p₁, r₁, e₁, M₁, param₁, Fm.subst_imp, subst_le, subst_isModLattice,
        subst_sumModLatticeSeq, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        PTm.subst_zero] using hM0
    · refine .impI ?_
      let Δ := le (succ (var 0)) M₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) M₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] isModLattice p₁ (S₁ (var 0)) r₁ e₁ :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hAll₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶
          integralRect (Syn.shift p₁) (inst2 F (var 0) (Syn.shift param₁))
            (Syn.shift r₁) (Syn.shift r₁)) := by
        simpa only [Δ, p₁, r₁, M₁, param₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_integralRect, subst_inst2, Syn.subst_var,
          Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAll.shift.wk.wk
      have hFi : Δ ⊢[PRAAx] integralRect p₁ (inst2 F (var 0) param₁) r₁ r₁ := by
        have eInst : Δ ⊢[PRAAx] lt (var 0) M₁ ⟶
            integralRect p₁ (inst2 F (var 0) param₁) r₁ r₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_integralRect, subst_inst2,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAll₁.allE (var 0)
        exact Prf.impE eInst hlt
      have hSum := isModLattice_sumModLattice p₁ (S₁ (var 0)) (inst2 F (var 0) param₁) r₁ e₁ hp₁ hih hFi
      have hSucc := sumModLatticeSeq_succ (Γ := Δ) F p₁ r₁ e₁ (var 0) param₁
      have hRes : Δ ⊢[PRAAx] isModLattice p₁ (S₁ (succ (var 0))) r₁ e₁ := by
        ipra_eqSubsts (isModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
          with [.eqRefl p₁, hSucc.eqSymm, .eqRefl r₁, .eqRefl e₁] from hSum using [subst_isModLattice]
      simpa only [invFm, S₁, p₁, r₁, e₁, M₁, param₁, Fm.subst_imp, subst_le, subst_isModLattice,
        subst_sumModLatticeSeq, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        PTm.subst_succ] using hRes
  have hi : Γ ⊢[PRAAx] le t M ⟶ isModLattice p (sumModLatticeSeq F p r e t param) r e := by
    simpa only [invFm, S₁, p₁, r₁, e₁, M₁, param₁, Fm.subst_imp, subst_le, subst_isModLattice,
      subst_sumModLatticeSeq, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE t
  exact Prf.impE hi ht

theorem isModLattice_sumModLatticeSeq (F : PTm 2) (p r e M param : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      integralRect (Syn.shift p) (inst2 F (var 0) (Syn.shift param)) (Syn.shift r) (Syn.shift r))) :
    Γ ⊢[PRAAx] isModLattice p (sumModLatticeSeq F p r e M param) r e :=
  sumModLatticeSeq_prefix_isModLattice F p r e M M param hp (le_refl M) hAll

theorem subModLattice_sumModLatticeSeq_at (F : PTm 2) (p r e M param : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      integralRect (Syn.shift p) (inst2 F (var 0) (Syn.shift param)) (Syn.shift r) (Syn.shift r))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      subModLattice (Syn.shift p) (inst2 F (var 0) (Syn.shift param))
        (sumModLatticeSeq F (Syn.shift p) (Syn.shift r) (Syn.shift e)
          (Syn.shift M) (Syn.shift param)) (Syn.shift r)) := by
  refine .allI (.impI ?_)
  let p₁ := Syn.shift p; let r₁ := Syn.shift r; let e₁ := Syn.shift e
  let M₁ := Syn.shift M; let param₁ := Syn.shift param
  let Δi := lt (var 0) M₁ :: Γ.map Fm.shift
  let i₀ : PTm (n + 1) := var 0
  let Aᵢ := inst2 F i₀ param₁
  let p₂ := Syn.shift p₁; let r₂ := Syn.shift r₁; let e₂ := Syn.shift e₁
  let M₂ := Syn.shift M₁; let param₂ := Syn.shift param₁; let i₂ := Syn.shift i₀
  let covB : BFm (n + 2) :=
    .imp (BFm.le (succ i₂) (var 0)) (.imp (BFm.le (var 0) M₂)
      (integralRectB p₂ (matMul (inst2 F i₂ param₂)
        (localSmithInv p₂ (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂) r₂) r₂ r₂ r₂) r₂ r₂))
  let covFm : Fm PTm (n + 2) :=
    le (succ i₂) (var 0) ⟶ le (var 0) M₂ ⟶
      subModLattice p₂ (inst2 F i₂ param₂) (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂) r₂
  have hp₁ : Δi ⊢[PRAAx] prime p₁ := by
    simpa only [Δi, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hAll₁ : Δi ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶
      integralRect (Syn.shift p₁) (inst2 F (var 0) (Syn.shift param₁)) (Syn.shift r₁) (Syn.shift r₁)) := by
    simpa only [Δi, p₁, r₁, M₁, param₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
      subst_integralRect, subst_inst2, Syn.subst_var, Syn.up_zero, subst_up_shift,
      subst_succ_eq_shift] using hAll.shift.wk
  have hCovAll : Δi ⊢[PRAAx] .all covFm := by
    refine induction_of_formula (P := covFm) covB rfl ?_ ?_
    · refine .impI (.impI ?_)
      have hBot : (le zero M₁ :: le (succ i₀) zero :: Δi) ⊢[PRAAx]
          subModLattice p₁ Aᵢ (sumModLatticeSeq F p₁ r₁ e₁ zero param₁) r₁ :=
        lt_zero_absurd _ Prf.hyp0.wk
      simpa only [covFm, Aᵢ, i₀, p₂, r₂, e₂, M₂, param₂, i₂, Fm.subst_imp, subst_le,
        subst_subModLattice, subst_inst2, subst_sumModLatticeSeq, PTm.subst_succ,
        PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hBot
    · refine .impI (.impI ?_)
      let Δt := le (succ (var 0)) M₂ :: le (succ i₂) (succ (var 0)) :: covFm :: Δi.map Fm.shift
      have htk : Δt ⊢[PRAAx] lt (var 0) M₂ := Prf.hyp0
      have hisucc : Δt ⊢[PRAAx] le i₂ (var 0) :=
        le_of_add_le_add_right (le_congr (succ_eq_add_one i₂) (succ_eq_add_one (var 0)) Prf.hyp1)
      have hp₂ : Δt ⊢[PRAAx] prime p₂ := by
        simpa only [Δt, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp₁.shift.wk.wk.wk
      have hAll₂ : Δt ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₂) ⟶
          integralRect (Syn.shift p₂) (inst2 F (var 0) (Syn.shift param₂))
            (Syn.shift r₂) (Syn.shift r₂)) := by
        simpa only [Δt, p₂, r₂, M₂, param₂, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_integralRect, subst_inst2,
          Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAll₁.shift.wk.wk.wk
      have hPrev : Δt ⊢[PRAAx] isModLattice p₂ (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂) r₂ e₂ :=
        sumModLatticeSeq_prefix_isModLattice F p₂ r₂ e₂ (var 0) M₂ param₂ hp₂ (le_of_lt htk) hAll₂
      have hFt : Δt ⊢[PRAAx] integralRect p₂ (inst2 F (var 0) param₂) r₂ r₂ := by
        have eInst : Δt ⊢[PRAAx] lt (var 0) M₂ ⟶
            integralRect p₂ (inst2 F (var 0) param₂) r₂ r₂ := by
          simpa only [Fm.subst_imp, subst_lt, subst_integralRect, subst_inst2,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAll₂.allE (var 0)
        exact Prf.impE eInst htk
      have hSucc := sumModLatticeSeq_succ (Γ := Δt) F p₂ r₂ e₂ (var 0) param₂
      have hSumLat := isModLattice_sumModLattice p₂
        (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂) (inst2 F (var 0) param₂) r₂ e₂ hp₂ hPrev hFt
      have hRes : Δt ⊢[PRAAx] subModLattice p₂ (inst2 F i₂ param₂)
          (sumModLatticeSeq F p₂ r₂ e₂ (succ (var 0)) param₂) r₂ := by
        refine .orE (lt_or_eq_of_le hisucc) ?_ ?_
        · let Δlt := lt i₂ (var 0) :: Δt
          have hIH : Δlt ⊢[PRAAx]
              subModLattice p₂ (inst2 F i₂ param₂) (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂) r₂ :=
            Prf.impE (Prf.impE (Prf.hyp1.wk.wk : Δlt ⊢[PRAAx] _) Prf.hyp0) (le_of_lt htk.wk)
          have hL := subModLattice_sum_left p₂ (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂)
            (inst2 F (var 0) param₂) r₂ e₂ (hp₂.wk : Δlt ⊢[PRAAx] _) (hPrev.wk : Δlt ⊢[PRAAx] _)
            (hFt.wk : Δlt ⊢[PRAAx] _)
          have hT := subModLattice_trans (hp₂.wk : Δlt ⊢[PRAAx] _) hPrev.wk.andE₁ hPrev.wk.andE₂.andE₁ hIH hL
          exact (by
            ipra_eqSubsts (subModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
              with [.eqRefl p₂, .eqRefl _, hSucc.wk.eqSymm, .eqRefl r₂] from hT
              using [subst_subModLattice])
        · let Δeq := (i₂ ≐ var 0) :: Δt
          have hEqF : Δeq ⊢[PRAAx] inst2 F i₂ param₂ ≐ inst2 F (var 0) param₂ :=
            congrInst2 F Prf.hyp0 (.eqRefl param₂)
          have hR := subModLattice_sum_right p₂ (sumModLatticeSeq F p₂ r₂ e₂ (var 0) param₂)
            (inst2 F (var 0) param₂) r₂ e₂ (hp₂.wk : Δeq ⊢[PRAAx] _) (hPrev.wk : Δeq ⊢[PRAAx] _)
            (hFt.wk : Δeq ⊢[PRAAx] _)
          ipra_eqSubsts (subModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
            with [.eqRefl p₂, hEqF.eqSymm, hSucc.wk.eqSymm, .eqRefl r₂] from hR
            using [subst_subModLattice]
      simpa only [covFm, p₂, r₂, e₂, M₂, param₂, i₂, Fm.subst_imp, subst_le, subst_subModLattice,
        subst_inst2, subst_sumModLatticeSeq, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        PTm.subst_succ] using hRes
  have hit : Δi ⊢[PRAAx] le (succ i₀) M₁ ⟶ le M₁ M₁ ⟶
      subModLattice p₁ Aᵢ (sumModLatticeSeq F p₁ r₁ e₁ M₁ param₁) r₁ := by
    simpa only [covFm, Aᵢ, i₀, p₂, r₂, e₂, M₂, param₂, i₂, Fm.subst_imp, subst_le,
      subst_subModLattice, subst_inst2, subst_sumModLatticeSeq, PTm.subst_succ, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hCovAll.allE M₁
  exact Prf.impE (Prf.impE hit Prf.hyp0) (le_refl M₁)

theorem sumModLatticeSeq_universal (F : PTm 2) (p B r e M param : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      subModLattice (Syn.shift p) (inst2 F (var 0) (Syn.shift param)) (Syn.shift B) (Syn.shift r))) :
    Γ ⊢[PRAAx] subModLattice p (sumModLatticeSeq F p r e M param) B r := by
  let p₁ := Syn.shift p; let B₁ := Syn.shift B; let r₁ := Syn.shift r
  let e₁ := Syn.shift e; let M₁ := Syn.shift M; let param₁ := Syn.shift param
  let S₁ (t : PTm (n + 1)) := sumModLatticeSeq F p₁ r₁ e₁ t param₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) M₁) (integralRectB p₁ (matMul (S₁ (var 0)) (localSmithInv p₁ B₁ r₁) r₁ r₁ r₁) r₁ r₁)
  let invFm : Fm PTm (n + 1) := le (var 0) M₁ ⟶ subModLattice p₁ (S₁ (var 0)) B₁ r₁
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      have hp0 : (le zero M :: Γ) ⊢[PRAAx] prime p := hp.wk
      have h0 := sumModLatticeSeq_zero (Γ := le zero M :: Γ) F p r e param
      have hSc := subModLattice_of_scale_id hp0 hB.wk
      have hRes := subModLattice_congr_matEq hp0 hB.wk.andE₁ hB.wk.andE₂.andE₁
        hB.wk.andE₁ hB.wk.andE₂.andE₁ (matEq_of_eq h0.eqSymm) (matEq_refl B r r) hSc
      simpa only [invFm, S₁, p₁, B₁, r₁, e₁, M₁, param₁, Fm.subst_imp, subst_le,
        subst_subModLattice, subst_sumModLatticeSeq, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, PTm.subst_zero] using hRes
    · refine .impI ?_
      let Δ := le (succ (var 0)) M₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) M₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] subModLattice p₁ (S₁ (var 0)) B₁ r₁ :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hB₁ : Δ ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
        simpa only [Δ, p₁, B₁, r₁, e₁, Fm.shift, List.map_map, Function.comp_apply,
          subst_isModLattice, Syn.shift] using hB.shift.wk.wk
      have hAll₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶
          subModLattice (Syn.shift p₁) (inst2 F (var 0) (Syn.shift param₁))
            (Syn.shift B₁) (Syn.shift r₁)) := by
        simpa only [Δ, p₁, B₁, r₁, M₁, param₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_subModLattice, subst_inst2,
          Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hAll.shift.wk.wk
      have hFi : Δ ⊢[PRAAx] subModLattice p₁ (inst2 F (var 0) param₁) B₁ r₁ := by
        have eInst : Δ ⊢[PRAAx] lt (var 0) M₁ ⟶
            subModLattice p₁ (inst2 F (var 0) param₁) B₁ r₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_subModLattice, subst_inst2,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAll₁.allE (var 0)
        exact Prf.impE eInst hlt
      have hSum := sumModLattice_universal p₁ (S₁ (var 0)) (inst2 F (var 0) param₁) B₁ r₁ hp₁
        hB₁.andE₁ hB₁.andE₂.andE₁ hih hFi
      have hSucc := sumModLatticeSeq_succ (Γ := Δ) F p₁ r₁ e₁ (var 0) param₁
      have hRes := subModLattice_congr_matEq hp₁ hB₁.andE₁ hB₁.andE₂.andE₁
        hB₁.andE₁ hB₁.andE₂.andE₁ (matEq_of_eq hSucc.eqSymm) (matEq_refl B₁ r₁ r₁) hSum
      simpa only [invFm, S₁, p₁, B₁, r₁, e₁, M₁, param₁, Fm.subst_imp, subst_le,
        subst_subModLattice, subst_sumModLatticeSeq, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, PTm.subst_succ] using hRes
  have hit : Γ ⊢[PRAAx] le M M ⟶ subModLattice p (sumModLatticeSeq F p r e M param) B r := by
    simpa only [invFm, S₁, p₁, B₁, r₁, e₁, M₁, param₁, Fm.subst_imp, subst_le,
      subst_subModLattice, subst_sumModLatticeSeq, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hall.allE M
  exact Prf.impE hit (le_refl M)

theorem sumModLatticeSeq_map_closed (F : PTm 2) (p Eφ L r m e M param : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hL : Γ ⊢[PRAAx] isModLattice p L m e)
    (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hMap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      integralRect (Syn.shift p)
        (matMul (matMul (inst2 F (var 0) (Syn.shift param)) (Syn.shift Eφ)
          (Syn.shift r) (Syn.shift r) (Syn.shift m))
          (localSmithInv (Syn.shift p) (Syn.shift L) (Syn.shift m))
          (Syn.shift r) (Syn.shift m) (Syn.shift m))
        (Syn.shift r) (Syn.shift m))) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul (sumModLatticeSeq F p r e M param) Eφ r r m) (localSmithInv p L m) r m m) r m := by
  let p₁ := Syn.shift p; let E₁ := Syn.shift Eφ; let L₁ := Syn.shift L
  let r₁ := Syn.shift r; let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let M₁ := Syn.shift M; let param₁ := Syn.shift param
  let S₁ (t : PTm (n + 1)) := sumModLatticeSeq F p₁ r₁ e₁ t param₁
  let invB : BFm (n + 1) :=
    .imp (BFm.le (var 0) M₁)
      (integralRectB p₁ (matMul (matMul (S₁ (var 0)) E₁ r₁ r₁ m₁) (localSmithInv p₁ L₁ m₁) r₁ m₁ m₁)
        r₁ m₁)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) M₁ ⟶
      integralRect p₁ (matMul (matMul (S₁ (var 0)) E₁ r₁ r₁ m₁) (localSmithInv p₁ L₁ m₁) r₁ m₁ m₁) r₁ m₁
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      have hp0 : (le zero M :: Γ) ⊢[PRAAx] prime p := hp.wk
      have h0 := sumModLatticeSeq_zero (Γ := le zero M :: Γ) F p r e param
      have heq : (le zero M :: Γ) ⊢[PRAAx] matEq
          (matMul (matMul (sumModLatticeSeq F p r e zero param) Eφ r r m) (localSmithInv p L m) r m m)
          (matMul Eφ (scaleMat (pPow p e) (localSmithInv p L m) m m) r m m) r m := by
        have q1 := matMul_congr_left (localSmithInv p L m) r m m
          (matMul_congr_left Eφ r r m (matEq_of_eq h0))
        have q2 : (le zero M :: Γ) ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p L m) r m m
          (scaleMat_mul_right (pPow p e) (identityMat r) Eφ r r m)
        have q3 : (le zero M :: Γ) ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p L m) r m m
          (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_left Eφ r m))
        have q4 : (le zero M :: Γ) ⊢[PRAAx] _ := scaleMat_mul_right (pPow p e) Eφ (localSmithInv p L m) r m m
        have q5 : (le zero M :: Γ) ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_left (pPow p e) Eφ (localSmithInv p L m) r m m)
        exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 q5)))
      have hBaseInt : (le zero M :: Γ) ⊢[PRAAx] integralRect p
          (matMul (matMul (sumModLatticeSeq F p r e zero param) Eφ r r m) (localSmithInv p L m) r m m) r m :=
        integralRect_congr_matEq p _ _ r m hp0 (wellFormedRect_matMul _ _ r m m) heq
          (integralRect_matMul p Eφ (scaleMat (pPow p e) (localSmithInv p L m) m m)
            r m m hp0 hEφ.wk hL.wk.andE₂.andE₂)
      simpa only [invFm, S₁, p₁, E₁, L₁, r₁, m₁, e₁, M₁, param₁, Fm.subst_imp, subst_le,
        subst_integralRect, subst_matMul, subst_sumModLatticeSeq, subst_localSmithInv,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using hBaseInt
    · refine .impI ?_
      let Δ := le (succ (var 0)) M₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) M₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] integralRect p₁
          (matMul (matMul (S₁ (var 0)) E₁ r₁ r₁ m₁) (localSmithInv p₁ L₁ m₁) r₁ m₁ m₁) r₁ m₁ :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp.shift.wk.wk
      have hMap₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M₁) ⟶
          integralRect (Syn.shift p₁)
            (matMul (matMul (inst2 F (var 0) (Syn.shift param₁)) (Syn.shift E₁)
              (Syn.shift r₁) (Syn.shift r₁) (Syn.shift m₁))
              (localSmithInv (Syn.shift p₁) (Syn.shift L₁) (Syn.shift m₁))
              (Syn.shift r₁) (Syn.shift m₁) (Syn.shift m₁))
            (Syn.shift r₁) (Syn.shift m₁)) := by
        simpa only [Δ, p₁, E₁, L₁, r₁, m₁, M₁, param₁, Fm.shift, List.map_map, Function.comp_apply,
          Fm.subst_all, Fm.subst_imp, subst_lt, subst_integralRect, subst_matMul, subst_inst2,
          subst_localSmithInv, Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using
          hMap.shift.wk.wk
      have hFt : Δ ⊢[PRAAx] integralRect p₁
          (matMul (matMul (inst2 F (var 0) param₁) E₁ r₁ r₁ m₁) (localSmithInv p₁ L₁ m₁) r₁ m₁ m₁)
          r₁ m₁ := by
        have eInst : Δ ⊢[PRAAx] lt (var 0) M₁ ⟶ integralRect p₁
            (matMul (matMul (inst2 F (var 0) param₁) E₁ r₁ r₁ m₁) (localSmithInv p₁ L₁ m₁) r₁ m₁ m₁)
            r₁ m₁ := by
          simpa only [Fm.subst_imp, subst_lt, subst_integralRect, subst_matMul, subst_inst2,
            subst_localSmithInv, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
            hMap₁.allE (var 0)
        exact Prf.impE eInst hlt
      let V := vcatMat (S₁ (var 0)) (inst2 F (var 0) param₁) r₁ r₁ r₁
      let Kmat := rowBasisCoord p₁ V (r₁ + r₁) r₁
      let C1 := subMat Kmat zero zero r₁ r₁
      let C2 := subMat Kmat zero r₁ r₁ r₁
      have hrr : Δ ⊢[PRAAx] le r₁ (r₁ + r₁) := ipra_le_add_right r₁ r₁
      have hKInt : Δ ⊢[PRAAx] integralRect p₁ Kmat r₁ (r₁ + r₁) :=
        rowBasisCoord_integral p₁ V (r₁ + r₁) r₁ hp₁ hrr
      have hC1Int : Δ ⊢[PRAAx] integralRect p₁ C1 r₁ r₁ :=
        integralRect_subMat_zero p₁ Kmat r₁ r₁ r₁ (r₁ + r₁) (le_refl r₁) hrr hKInt
      have hC2Int : Δ ⊢[PRAAx] integralRect p₁ C2 r₁ r₁ :=
        integralRect_subMat p₁ Kmat zero r₁ r₁ r₁ r₁ (r₁ + r₁)
          (le_congr (ipra_zero_add r₁).eqSymm (.eqRefl _) (le_refl r₁)) (le_refl (r₁ + r₁)) hKInt
      have hKsplit : Δ ⊢[PRAAx] matEq Kmat (hcatMat C1 C2 r₁ r₁ r₁) r₁ (r₁ + r₁) :=
        matEq_hcat_subMat Kmat r₁ r₁ r₁
      have hSumSplit : Δ ⊢[PRAAx] matEq (sumModLattice p₁ (S₁ (var 0)) (inst2 F (var 0) param₁) r₁)
          (matAdd (matMul C1 (S₁ (var 0)) r₁ r₁ r₁)
            (matMul C2 (inst2 F (var 0) param₁) r₁ r₁ r₁) r₁ r₁) r₁ r₁ :=
        matEq_trans (matMul_congr_left V r₁ (r₁ + r₁) r₁ hKsplit)
          (matMul_hcat_vcat C1 C2 (S₁ (var 0)) (inst2 F (var 0) param₁) r₁ r₁ r₁ r₁)
      have hSucc := sumModLatticeSeq_succ (Γ := Δ) F p₁ r₁ e₁ (var 0) param₁
      let Linv := localSmithInv p₁ L₁ m₁
      let A1 := matMul C1 (matMul (matMul (S₁ (var 0)) E₁ r₁ r₁ m₁) Linv r₁ m₁ m₁) r₁ r₁ m₁
      let A2 := matMul C2 (matMul (matMul (inst2 F (var 0) param₁) E₁ r₁ r₁ m₁) Linv r₁ m₁ m₁) r₁ r₁ m₁
      have hAddEq : Δ ⊢[PRAAx] matEq
          (matMul (matMul (S₁ (succ (var 0))) E₁ r₁ r₁ m₁) Linv r₁ m₁ m₁)
          (matAdd A1 A2 r₁ m₁) r₁ m₁ := by
        have p1 := matMul_congr_left Linv r₁ m₁ m₁
          (matMul_congr_left E₁ r₁ r₁ m₁ (matEq_trans (matEq_of_eq hSucc) hSumSplit))
        have p2 : Δ ⊢[PRAAx] _ := matMul_congr_left Linv r₁ m₁ m₁
          (matMul_add_left (matMul C1 (S₁ (var 0)) r₁ r₁ r₁)
            (matMul C2 (inst2 F (var 0) param₁) r₁ r₁ r₁) E₁ r₁ r₁ m₁)
        have p3 : Δ ⊢[PRAAx] _ := matMul_add_left
          (matMul (matMul C1 (S₁ (var 0)) r₁ r₁ r₁) E₁ r₁ r₁ m₁)
          (matMul (matMul C2 (inst2 F (var 0) param₁) r₁ r₁ r₁) E₁ r₁ r₁ m₁)
          Linv r₁ m₁ m₁
        have pL : Δ ⊢[PRAAx] matEq
            (matMul (matMul (matMul C1 (S₁ (var 0)) r₁ r₁ r₁) E₁ r₁ r₁ m₁) Linv r₁ m₁ m₁) A1 r₁ m₁ :=
          matEq_trans
            (matMul_congr_left Linv r₁ m₁ m₁ (matMul_assoc C1 (S₁ (var 0)) E₁ r₁ r₁ r₁ m₁))
            (matMul_assoc C1 (matMul (S₁ (var 0)) E₁ r₁ r₁ m₁) Linv r₁ r₁ m₁ m₁)
        have pR : Δ ⊢[PRAAx] matEq
            (matMul (matMul (matMul C2 (inst2 F (var 0) param₁) r₁ r₁ r₁) E₁ r₁ r₁ m₁) Linv r₁ m₁ m₁)
            A2 r₁ m₁ :=
          matEq_trans
            (matMul_congr_left Linv r₁ m₁ m₁
              (matMul_assoc C2 (inst2 F (var 0) param₁) E₁ r₁ r₁ r₁ m₁))
            (matMul_assoc C2 (matMul (inst2 F (var 0) param₁) E₁ r₁ r₁ m₁) Linv r₁ r₁ m₁ m₁)
        exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matAdd_congr_matEq pL pR)))
      have hStepInt : Δ ⊢[PRAAx] integralRect p₁
          (matMul (matMul (S₁ (succ (var 0))) E₁ r₁ r₁ m₁) Linv r₁ m₁ m₁) r₁ m₁ :=
        integralRect_congr_matEq p₁ _ (matAdd A1 A2 r₁ m₁) r₁ m₁ hp₁
          (wellFormedRect_matMul _ _ r₁ m₁ m₁) hAddEq
          (integralRect_matAdd p₁ A1 A2 r₁ m₁ hp₁
            (integralRect_matMul p₁ C1 _ r₁ r₁ m₁ hp₁ hC1Int hih)
            (integralRect_matMul p₁ C2 _ r₁ r₁ m₁ hp₁ hC2Int hFt))
      simpa only [invFm, S₁, p₁, E₁, L₁, r₁, m₁, e₁, M₁, param₁, Linv, Fm.subst_imp, subst_le,
        subst_integralRect, subst_matMul, subst_sumModLatticeSeq, subst_localSmithInv,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ] using hStepInt
  have hit : Γ ⊢[PRAAx] le M M ⟶
      integralRect p (matMul (matMul (sumModLatticeSeq F p r e M param) Eφ r r m)
        (localSmithInv p L m) r m m) r m := by
    simpa only [invFm, S₁, p₁, E₁, L₁, r₁, m₁, e₁, M₁, param₁, Fm.subst_imp, subst_le,
      subst_integralRect, subst_matMul, subst_sumModLatticeSeq, subst_localSmithInv,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE M
  exact Prf.impE hit (le_refl M)

/-! ## Section 2: `imLattice`, `kerLattice`, Exact Length Additivity, and Tilting Target Lattice -/

private theorem le_of_eq_ipra {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr h.eqSymm (.eqRefl b) (le_refl b)

private theorem atLeast_of_rationalEq {p x y : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] rationalEq x y) (hy : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k x := by
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have hc := congr_value p y x hp.wk Prf.hyp0 (rationalEq_symm heq.wk)
  have hyv := Prf.impE hy.wk hc.andE₁
  exact zle_congr (zt_eq_refl k) hc.andE₂ hyv

private theorem rationalEq_of_multiply_zero_left {a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalEq a scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr ha (rationalEq_refl b))
    (rationalEq_of_eq (multiply_zero_left b))

private theorem rationalEq_of_multiply_zero_right {a b : PTm n}
    (hb : Γ ⊢[PRAAx] rationalEq b scalarZero) :
    Γ ⊢[PRAAx] rationalEq (multiply a b) scalarZero :=
  rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl a) hb)
    (rationalEq_of_eq (multiply_zero_right a))

private theorem integral_zero_rationalEq {p x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x)
    (h0 : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] integral p x :=
  integral_of_rationalEq hp hw h0 (integral_zero p hp)

private theorem matSub_matAdd_left (A E M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matAdd A E M N) A M N) E M N := by
  refine matEq_intro _ _ M N ?_
  let A₂ := Syn.shift (Syn.shift A); let E₂ := Syn.shift (Syn.shift E)
  let M₂ := Syn.shift (Syn.shift M); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hSub : Δ ⊢[PRAAx] _ := matSub_at (matAdd A₂ E₂ M₂ N₂) A₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hAdd : Δ ⊢[PRAAx] _ := matAdd_at A₂ E₂ M₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  let a := cell A₂ (var 1) (var 0)
  let e := cell E₂ (var 1) (var 0)
  have hs1 : Δ ⊢[PRAAx] subtract (cell (matAdd A₂ E₂ M₂ N₂) (var 1) (var 0)) a ≐
      add (add a e) (negative a) :=
    add_congr hAdd (.eqRefl (negative a))
  have hs2 : Δ ⊢[PRAAx] add (add a e) (negative a) ≐ recode e :=
    (add_congr (add_commutative a e) (.eqRefl (negative a))).eqTrans
      ((add_associative e a (negative a)).eqTrans
        ((add_congr (.eqRefl e) (subtract_self a)).eqTrans (add_zero_right e)))
  have hres := rationalEq_trans (rationalEq_of_eq (hSub.eqTrans (hs1.eqTrans hs2)))
    (rationalEq_recode e)
  simpa only [Δ, A₂, E₂, M₂, N₂, e, Syn.shift, subst_matSub, subst_matAdd] using hres

private theorem minNat_of_lt {M N : PTm n} (h : Γ ⊢[PRAAx] lt M N) :
    Γ ⊢[PRAAx] minNat M N ≐ M :=
  condVal_one (isLt_of_lt h)

private theorem minNat_of_le_right {M N : PTm n} (h : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] minNat M N ≐ N :=
  condVal_zero (isLt_of_le h)

private theorem minNat_of_le_left {M N : PTm n} (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] minNat M N ≐ M :=
  .orE (lt_or_eq_of_le h) (minNat_of_lt Prf.hyp0)
    ((minNat_of_le_right (le_congr (.eqRefl N) Prf.hyp0.eqSymm (le_refl N))).eqTrans Prf.hyp0.eqSymm)

private theorem lt_minNat_of_lt_lt {i M N : PTm n} (h1 : Γ ⊢[PRAAx] lt i M) (h2 : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt i (minNat M N) :=
  .orE (minNat_eq_or M N)
    (lt_congr (.eqRefl i) Prf.hyp0.eqSymm h1.wk)
    (lt_congr (.eqRefl i) Prf.hyp0.eqSymm h2.wk)

private theorem matMul_rectDiag_right (U S M K N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hjK : Γ ⊢[PRAAx] lt j K) (hjN : Γ ⊢[PRAAx] lt j N)
    (hOff : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      rationalEq (cell (Syn.shift S) (var 0) (Syn.shift j)) scalarZero)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul U S M K N) i j) (multiply (cell U i j) (cell S j j)) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix U M K) (matrix S K N) i j) ≐
      embed (multiply (cell U i j) (cell S j j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix U M K) (matrix S K N) i j j
    have hU := matrix_lookup U M K i j hi hjK
    have hS := matrix_lookup S K N j j hjK hjN
    exact hbody.eqTrans ((qmul_congr hU hS).eqTrans (embed_multiply (cell U i j) (cell S j j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix U M K) (matrix S K N) i j)) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let U₁ := Syn.shift U; let S₁ := Syn.shift S; let M₁ := Syn.shift M
    let K₁ := Syn.shift K; let N₁ := Syn.shift N; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ j₁) :: lt k K₁ :: Γ.map Fm.shift
    have hOff₁ : Δ ⊢[PRAAx] lt k K₁ ⟶ neg (k ≐ j₁) ⟶ rationalEq (cell S₁ k j₁) scalarZero :=
      (all_shift_var0 hOff).wk.wk
    have hS0 : Δ ⊢[PRAAx] rationalEq (cell S₁ k j₁) scalarZero :=
      Prf.impE (Prf.impE hOff₁ Prf.hyp1) Prf.hyp0
    have hEmb0 : Δ ⊢[PRAAx] embed (cell S₁ k j₁) ≐ qzero :=
      ((embed_eq_iff (cell S₁ k j₁) scalarZero).iffMpr hS0).eqTrans embed_zero
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
    have hjN₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hjN.shift.wk.wk
    have hSlook := (matrix_lookup S₁ K₁ N₁ k j₁ Prf.hyp1 hjN₁).eqTrans hEmb0
    have hbody := scalar_body_at (Γ := Δ) (matrix U₁ M₁ K₁) (matrix S₁ K₁ N₁) i₁ j₁ k
    simpa only [Δ, U₁, S₁, M₁, K₁, N₁, i₁, j₁, k, Syn.shift, subst_scalarData, subst_matrix] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hSlook).eqTrans (qmul_zero_right _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix U M K) (matrix S K N) K i j ≐
      embed (multiply (cell U i j) (cell S j j)) :=
    qsum_single_term scalarBody K j
      (scalarData (matrix U M K) (matrix S K N) i j)
      (embed (multiply (cell U i j) (cell S j j))) hjK (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding U S M K N i j hi hjN).eqTrans hsum)

private theorem matMul_subId_left (S r m j k : PTm n)
    (hjr : Γ ⊢[PRAAx] lt j r) (hjm : Γ ⊢[PRAAx] lt j m) (hkm : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (subMat (identityMat (r + m)) zero zero m r) S m r m) j k) (cell S j k) := by
  let E := subMat (identityMat (r + m)) zero zero m r
  have hhit : Γ ⊢[PRAAx] rationalEq (multiply (cell E j j) (cell S j k)) (cell S j k) := by
    have hEsub : Γ ⊢[PRAAx] cell E j j ≐ cell (identityMat (r + m)) (zero + j) (zero + j) :=
      subMat_at (identityMat (r + m)) zero zero m r j j hjm hjr
    have hjrm : Γ ⊢[PRAAx] lt (zero + j) (r + m) :=
      lt_congr (ipra_zero_add j).eqSymm (.eqRefl _) (lt_of_lt_of_le hjr (ipra_le_add_right r m))
    have hE1 : Γ ⊢[PRAAx] cell E j j ≐ scalarOne :=
      hEsub.eqTrans (identityMat_diag (r + m) (zero + j) (zero + j) hjrm hjrm (.eqRefl _))
    exact rationalEq_trans (rationalEq_of_eq ((multiply_congr hE1 (.eqRefl _)).eqTrans (multiply_one_left _)))
      (rationalEq_recode (cell S j k))
  have hit : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix E m r) (matrix S r m) j k) ≐ embed (cell S j k) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix E m r) (matrix S r m) j k j
    have hElook := matrix_lookup E m r j j hjm hjr
    have hSlook := matrix_lookup S r m j k hjr hkm
    have hmul := (qmul_congr hElook hSlook).eqTrans
      ((embed_multiply (cell E j j) (cell S j k)).eqSymm.eqTrans
        ((embed_eq_iff _ _).iffMpr hhit))
    exact hbody.eqTrans hmul
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 scalarBody (var 0) (Syn.shift (scalarData (matrix E m r) (matrix S r m) j k)) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let S₁ := Syn.shift S; let r₁ := Syn.shift r; let m₁ := Syn.shift m
    let j₁ := Syn.shift j; let k₁ := Syn.shift k; let E₁ := Syn.shift E
    let t : PTm (n + 1) := var 0
    let Δ := neg (t ≐ j₁) :: lt t r₁ :: Γ.map Fm.shift
    have hjr₁ : Δ ⊢[PRAAx] lt j₁ r₁ := by
      simpa only [Δ, j₁, r₁, Fm.shift, subst_lt, Syn.shift] using hjr.shift.wk.wk
    have hjm₁ : Δ ⊢[PRAAx] lt j₁ m₁ := by
      simpa only [Δ, j₁, m₁, Fm.shift, subst_lt, Syn.shift] using hjm.shift.wk.wk
    have hEsub : Δ ⊢[PRAAx] cell E₁ j₁ t ≐ cell (identityMat (r₁ + m₁)) (zero + j₁) (zero + t) := by
      simpa only [E₁, E, r₁, m₁, Syn.shift, subst_subMat, subst_identityMat, PTm.subst_zero,
        PTm.subst_add] using
        subMat_at (identityMat (r₁ + m₁)) zero zero m₁ r₁ j₁ t hjm₁ Prf.hyp1
    have hjrm : Δ ⊢[PRAAx] lt (zero + j₁) (r₁ + m₁) :=
      lt_congr (ipra_zero_add j₁).eqSymm (.eqRefl _) (lt_of_lt_of_le hjr₁ (ipra_le_add_right r₁ m₁))
    have htrm : Δ ⊢[PRAAx] lt (zero + t) (r₁ + m₁) :=
      lt_congr (ipra_zero_add t).eqSymm (.eqRefl _) (lt_of_lt_of_le Prf.hyp1 (ipra_le_add_right r₁ m₁))
    have hne : Δ ⊢[PRAAx] neg ((zero + j₁) ≐ (zero + t)) :=
      .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (t ≐ j₁)).wk
        ((ipra_zero_add t).eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans (ipra_zero_add j₁))))
    have hE0 : Δ ⊢[PRAAx] cell E₁ j₁ t ≐ scalarZero :=
      hEsub.eqTrans (identityMat_off (r₁ + m₁) (zero + j₁) (zero + t) hjrm htrm hne)
    have hElook := (matrix_lookup E₁ m₁ r₁ j₁ t hjm₁ Prf.hyp1).eqTrans
      ((embed_congr hE0).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix E₁ m₁ r₁) (matrix S₁ r₁ m₁) j₁ k₁ t
    simpa only [Δ, E₁, S₁, r₁, m₁, j₁, k₁, t, Syn.shift, subst_scalarData, subst_matrix] using
      hbody.eqTrans ((qmul_congr hElook (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix E m r) (matrix S r m) r j k ≐ embed (cell S j k) :=
    qsum_single_term scalarBody r j (scalarData (matrix E m r) (matrix S r m) j k)
      (embed (cell S j k)) hjr (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding E S m r m j k hjm hkm).eqTrans hsum)

/-! ### Section 2A: Image Lattice (`imLattice`) and Lifting Coordinates (`imLiftCoord`) -/

/-- Image submodule lattice `π_e(ℤ_(p)^r B Φ) ⊆ (ℤ_(p)/p^e)^m`, represented in `ℤ_(p)^m`
by spanning the rows of `B · Φ` stabilized with `p^e I_m`. -/
def imLattice (p B Φ r m e : PTm n) : PTm n :=
  spanModLattice p (matMul B Φ r r m) r m e

ipra_subst imLattice [subst_spanModLattice, subst_matMul]

/-- Lifting coordinate matrix `m × r` mapping `imLattice` generators back to `ℤ_(p)^r` mod `p^e`. -/
def imLiftCoord (p B Φ r m e : PTm n) : PTm n :=
  subMat (rowBasisCoord p
    (vcatMat (matMul B Φ r r m) (scaleMat (pPow p e) (identityMat m) m m) r m m) (r + m) m)
    zero zero m r

ipra_subst imLiftCoord [subst_subMat, subst_rowBasisCoord, subst_vcatMat, subst_matMul,
  subst_scaleMat, subst_pPow, subst_identityMat, PTm.subst_zero]

theorem isModLattice_imLattice (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] isModLattice p (imLattice p B Φ r m e) m e :=
  isModLattice_spanModLattice p (matMul B Φ r r m) r m e hp (integralRect_matMul p B Φ r r m hp hB hΦ)

theorem imLattice_contains_image (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul B Φ r r m) (localSmithInv p (imLattice p B Φ r m e) m) r m m) r m := by
  let A := matMul B Φ r r m
  let L := imLattice p B Φ r m e
  have hL := isModLattice_imLattice p B Φ r m e hp hB hΦ
  have hSpan := spanModLattice_contains_rows p A r m e hp
  let R1 := subMat (rowBasisSpan p (vcatMat A (scaleMat (pPow p e) (identityMat m) m m) r m m) (r + m) m)
    zero zero r m
  have heq : Γ ⊢[PRAAx] matEq (matMul A (localSmithInv p L m) r m m) R1 r m := by
    have q1 := matMul_congr_left (localSmithInv p L m) r m m hSpan.andE₂
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc R1 L (localSmithInv p L m) r m m m
    have q3 := matMul_congr_right R1 r m m (localSmithInv_mul_right p L m hp hL.andE₁ hL.andE₂.andE₁)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matMul_id_right R1 r m)))
  exact integralRect_congr_matEq p _ R1 r m hp (wellFormedRect_matMul _ _ r m m) heq hSpan.andE₁

theorem imLattice_lift_coord (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (imLiftCoord p B Φ r m e) m r ⋏
      peDivRect p e
        (matSub (imLattice p B Φ r m e)
          (matMul (matMul (imLiftCoord p B Φ r m e) B m r r) Φ m r m) m m) m m := by
  let A := matMul B Φ r r m
  let P := scaleMat (pPow p e) (identityMat m) m m
  let V := vcatMat A P r m m
  let K := rowBasisCoord p V (r + m) m
  let C1 := imLiftCoord p B Φ r m e
  let C2 := subMat K zero r m m
  have hmr : Γ ⊢[PRAAx] le m (r + m) := ipra_le_add_left m r
  have hKInt := rowBasisCoord_integral p V (r + m) m hp hmr
  have hC1Int : Γ ⊢[PRAAx] integralRect p C1 m r :=
    integralRect_subMat_zero p K m r m (r + m) (le_refl m) (ipra_le_add_right r m) hKInt
  have hC2Int : Γ ⊢[PRAAx] integralRect p C2 m m :=
    integralRect_subMat p K zero r m m m (r + m)
      (le_congr (ipra_zero_add m).eqSymm (.eqRefl _) (le_refl m)) (le_refl (r + m)) hKInt
  have hKsplit : Γ ⊢[PRAAx] matEq K (hcatMat C1 C2 m r m) m (r + m) :=
    matEq_hcat_subMat K m r m
  have hLsplit : Γ ⊢[PRAAx] matEq (imLattice p B Φ r m e)
      (matAdd (matMul (matMul C1 B m r r) Φ m r m) (scaleMat (pPow p e) C2 m m) m m) m m := by
    have q1 := matMul_congr_left V m (r + m) m hKsplit
    have q2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat C1 C2 A P m r m m
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc C1 B Φ m r r m)
    have q4 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_left (pPow p e) C2 (identityMat m) m m m)
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_right C2 m m))
    exact matEq_trans q1 (matEq_trans q2 (matAdd_congr_matEq q3 q4))
  have hSubEq : Γ ⊢[PRAAx] matEq
      (matSub (imLattice p B Φ r m e) (matMul (matMul C1 B m r r) Φ m r m) m m)
      (scaleMat (pPow p e) C2 m m) m m :=
    matEq_trans
      (matSub_congr_matEq hLsplit (matEq_refl (matMul (matMul C1 B m r r) Φ m r m) m m))
      (matSub_matAdd_left _ (scaleMat (pPow p e) C2 m m) m m)
  exact .andI hC1Int (peDivRect_congr_matEq hp hSubEq (peDivRect_scale_pPow hp hC2Int))

theorem imLattice_universal (p B Φ M r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] isModLattice p M m e)
    (hImg : Γ ⊢[PRAAx] integralRect p (matMul (matMul B Φ r r m) (localSmithInv p M m) r m m) r m) :
    Γ ⊢[PRAAx] subModLattice p (imLattice p B Φ r m e) M m :=
  spanModLattice_universal p (matMul B Φ r r m) M r m e hp hM hImg

theorem imLattice_mono_domain (p B₁ B₂ Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (_hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p B₁ B₂ r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] subModLattice p (imLattice p B₁ Φ r m e) (imLattice p B₂ Φ r m e) m := by
  let L₂ := imLattice p B₂ Φ r m e
  have hL₂ := isModLattice_imLattice p B₂ Φ r m e hp hB₂.andE₁ hΦ
  have hIm₂ := imLattice_contains_image p B₂ Φ r m e hp hB₂.andE₁ hΦ
  let X := matMul B₁ (localSmithInv p B₂ r) r r r
  have hfac := subModLattice_factor (B₁ := B₁) hp hB₂.andE₁ hB₂.andE₂.andE₁
  have heq : Γ ⊢[PRAAx] matEq (matMul (matMul B₁ Φ r r m) (localSmithInv p L₂ m) r m m)
      (matMul X (matMul (matMul B₂ Φ r r m) (localSmithInv p L₂ m) r m m) r r m) r m := by
    have q1 := matMul_congr_left (localSmithInv p L₂ m) r m m (matMul_congr_left Φ r r m hfac)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p L₂ m) r m m (matMul_assoc X B₂ Φ r r r m)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc X (matMul B₂ Φ r r m) (localSmithInv p L₂ m) r r m m
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hImg₁ := integralRect_congr_matEq p _ _ r m hp (wellFormedRect_matMul _ _ r m m) heq
    (integralRect_matMul p X _ r r m hp hsub hIm₂)
  exact imLattice_universal p B₁ Φ L₂ r m e hp hL₂ hImg₁

/-! ### Section 2B: SNF Exponent Truncation (`truncExp`), Sums, and Diagonal Matrices -/

/-- Truncated `p`-adic exponent `min(v_p(x), e)` if `x ≠ 0` and `e` if `x = 0`. -/
def truncExp (p e x : PTm n) : PTm n :=
  condVal (isLt zero (zabs (numeratorOf x))) (minNat (natVal p x) e) e

ipra_subst truncExp [subst_condVal, subst_isLt, ConciseIPRA.PTm.subst_zero, subst_zabs,
  subst_numeratorOf, subst_minNat, subst_natVal]

theorem truncExp_le (p e x : PTm n) : Γ ⊢[PRAAx] le (truncExp p e x) e :=
  .orE (lt_or_le zero (zabs (numeratorOf x)))
    (le_trans (le_of_eq_ipra (condVal_one (isLt_of_lt Prf.hyp0))) (minNat_le_right (natVal p x) e))
    (le_of_eq_ipra (condVal_zero (isLt_of_le Prf.hyp0)))

theorem truncExp_of_nonzero {p e x : PTm n} (h : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] truncExp p e x ≐ minNat (natVal p x) e :=
  condVal_one (isLt_of_lt h)

theorem truncExp_of_zero {p e x : PTm n} (h : Γ ⊢[PRAAx] rationalEq x scalarZero) :
    Γ ⊢[PRAAx] truncExp p e x ≐ e :=
  condVal_zero (isLt_of_le (le_of_eq_ipra (zabs_eq_zero_of_rationalEq_zero h)))

theorem truncExp_atLeast_x {p e x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat (truncExp p e x)) x := by
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have htr : Δ ⊢[PRAAx] truncExp p e x ≐ minNat (natVal p x) e := truncExp_of_nonzero Prf.hyp0
  have hle : Δ ⊢[PRAAx] le (truncExp p e x) (natVal p x) :=
    le_trans (le_of_eq_ipra htr) (minNat_le_left (natVal p x) e)
  have hnv := natVal_eq_value p x hp.wk hx.wk Prf.hyp0
  exact zle_congr (zt_eq_refl _) hnv (zle_ofNat_le hle)

theorem truncExp_compl_mul_atLeast {p e x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat e) (multiply (pPow p (PTm.monus e (truncExp p e x))) x) := by
  refine .impI ?_
  let c := PTm.monus e (truncExp p e x)
  let Δ := nonzero (multiply (pPow p c) x) :: Γ
  have hp' : Δ ⊢[PRAAx] prime p := hp.wk
  have hnzx : Δ ⊢[PRAAx] nonzero x := (nonzero_multiply_iff (pPow p c) x).iffMp Prf.hyp0 |>.andE₂
  have hxAt : Δ ⊢[PRAAx] atLeast p (ZT.ofNat (truncExp p e x)) x :=
    truncExp_atLeast_x (p := p) (e := e) hp' hx.wk
  have hvx : Δ ⊢[PRAAx] zle (ZT.ofNat (truncExp p e x)) (value p x) := Prf.impE hxAt hnzx
  have hpp := pPow_props p c hp'
  have hvm := value_multiply p (pPow p c) x hp' hpp.andE₂.andE₁ hnzx
  have hsum : Δ ⊢[PRAAx] c + truncExp p e x ≐ e :=
    (add_comm c _).eqTrans (eq_add_of_le (truncExp_le p e x)).eqSymm
  have hL : Δ ⊢[PRAAx] ZT.eq (value p (pPow p c) + ZT.ofNat (truncExp p e x)) (ZT.ofNat e) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hpp.andE₂.andE₂
    have e2 := natEq hsum
    simp only [Q.mk_add, map_add] at e2
    rw [ZT.toZ_add, e1, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, e2]
  exact zle_congr hL (zt_eq_symm hvm.andE₂) (zle_add (zle_refl _) hvx)

private def expParam (p A r m e : PTm n) : PTm n :=
  pairT p (pairT A (pairT r (pairT m e)))

ipra_subst expParam [subst_pairT]

/-- Kernel diagonal exponent at index `i`: `e - truncExp(S_{ii})` if `i < min(r, m)`, else `0`. -/
def kerExp (p A r m e i : PTm n) : PTm n :=
  condVal (isLt i (minNat r m)) (PTm.monus e (truncExp p e (cell (smithS p A r m) i i))) zero

ipra_subst kerExp [subst_condVal, subst_isLt, subst_minNat, PTm.subst_monus, subst_truncExp,
  subst_cell, subst_smithS, ConciseIPRA.PTm.subst_zero]

/-- Image diagonal exponent at index `j`: `truncExp(S_{jj})` if `j < min(r, m)`, else `e`. -/
def imExp (p A r m e j : PTm n) : PTm n :=
  condVal (isLt j (minNat r m)) (truncExp p e (cell (smithS p A r m) j j)) e

ipra_subst imExp [subst_condVal, subst_isLt, subst_minNat, subst_truncExp, subst_cell, subst_smithS]

private def kerExpBody : PTm 2 :=
  let param := var 1
  let p := fstT param
  let A := fstT (sndT param)
  let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param)))
  let e := sndT (sndT (sndT (sndT param)))
  kerExp p A r m e (var 0)

private def imExpBody : PTm 2 :=
  let param := var 1
  let p := fstT param
  let A := fstT (sndT param)
  let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param)))
  let e := sndT (sndT (sndT (sndT param)))
  imExp p A r m e (var 0)

private def truncExpBody : PTm 2 :=
  let param := var 1
  let p := fstT param
  let A := fstT (sndT param)
  let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param)))
  let e := sndT (sndT (sndT (sndT param)))
  truncExp p e (cell (smithS p A r m) (var 0) (var 0))

private theorem expParam_unpack (p A r m e : PTm n) :
    let arg := expParam p A r m e
    Γ ⊢[PRAAx] fstT arg ≐ p ⋏ fstT (sndT arg) ≐ A ⋏ fstT (sndT (sndT arg)) ≐ r ⋏
      fstT (sndT (sndT (sndT arg))) ≐ m ⋏ sndT (sndT (sndT (sndT arg))) ≐ e := by
  intro arg
  have s1 : Γ ⊢[PRAAx] sndT arg ≐ pairT A (pairT r (pairT m e)) := snd_pair p _
  have s2 : Γ ⊢[PRAAx] sndT (sndT arg) ≐ pairT r (pairT m e) := (congrSnd s1).eqTrans (snd_pair A _)
  have s3 : Γ ⊢[PRAAx] sndT (sndT (sndT arg)) ≐ pairT m e := (congrSnd s2).eqTrans (snd_pair r _)
  exact .andI (fst_pair p _)
    (.andI ((congrFst s1).eqTrans (fst_pair A _))
      (.andI ((congrFst s2).eqTrans (fst_pair r _))
        (.andI ((congrFst s3).eqTrans (fst_pair m e)) ((congrSnd s3).eqTrans (snd_pair m e)))))

private theorem kerExpBody_at (p A r m e i : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![i, expParam p A r m e] kerExpBody ≐ kerExp p A r m e i := by
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [kerExpBody, subst_kerExp, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (kerExp (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl i] using [subst_kerExp]

private theorem imExpBody_at (p A r m e j : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![j, expParam p A r m e] imExpBody ≐ imExp p A r m e j := by
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [imExpBody, subst_imExp, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (imExp (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl j] using [subst_imExp]

private theorem truncExpBody_at (p A r m e i : PTm n) :
    Γ ⊢[PRAAx] Syn.subst ![i, expParam p A r m e] truncExpBody ≐
      truncExp p e (cell (smithS p A r m) i i) := by
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [truncExpBody, subst_truncExp, subst_cell, subst_smithS, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (truncExp (var 0) (var 4) (cell (smithS (var 0) (var 1) (var 2) (var 3)) (var 5) (var 5)) : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl i] using [subst_truncExp, subst_cell, subst_smithS]

private def kerExpPrefix (p A r m e t : PTm n) : PTm n := ap2 (sumF kerExpBody) t (expParam p A r m e)
private def imExpPrefix (p A r m e t : PTm n) : PTm n := ap2 (sumF imExpBody) t (expParam p A r m e)
private def truncExpPrefix (p A r m e t : PTm n) : PTm n := ap2 (sumF truncExpBody) t (expParam p A r m e)

ipra_subst kerExpPrefix [subst_ap2, subst_expParam]
ipra_subst imExpPrefix [subst_ap2, subst_expParam]
ipra_subst truncExpPrefix [subst_ap2, subst_expParam]

private theorem kerExpPrefix_zero (p A r m e : PTm n) :
    Γ ⊢[PRAAx] kerExpPrefix p A r m e zero ≐ zero := sum_zero kerExpBody _
private theorem imExpPrefix_zero (p A r m e : PTm n) :
    Γ ⊢[PRAAx] imExpPrefix p A r m e zero ≐ zero := sum_zero imExpBody _
private theorem truncExpPrefix_zero (p A r m e : PTm n) :
    Γ ⊢[PRAAx] truncExpPrefix p A r m e zero ≐ zero := sum_zero truncExpBody _

private theorem kerExpPrefix_succ (p A r m e t : PTm n) :
    Γ ⊢[PRAAx] kerExpPrefix p A r m e (succ t) ≐ kerExpPrefix p A r m e t + kerExp p A r m e t :=
  (sum_succ kerExpBody t (expParam p A r m e)).eqTrans (congrAdd (.eqRefl _) (kerExpBody_at p A r m e t))

private theorem imExpPrefix_succ (p A r m e t : PTm n) :
    Γ ⊢[PRAAx] imExpPrefix p A r m e (succ t) ≐ imExpPrefix p A r m e t + imExp p A r m e t :=
  (sum_succ imExpBody t (expParam p A r m e)).eqTrans (congrAdd (.eqRefl _) (imExpBody_at p A r m e t))

private theorem truncExpPrefix_succ (p A r m e t : PTm n) :
    Γ ⊢[PRAAx] truncExpPrefix p A r m e (succ t) ≐
      truncExpPrefix p A r m e t + truncExp p e (cell (smithS p A r m) t t) :=
  (sum_succ truncExpBody t (expParam p A r m e)).eqTrans (congrAdd (.eqRefl _) (truncExpBody_at p A r m e t))

private theorem truncExpPrefix_congr {p A r m e t t' : PTm n} (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] truncExpPrefix p A r m e t ≐ truncExpPrefix p A r m e t' := by
  ipra_congr (truncExpPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, .eqRefl A, .eqRefl r, .eqRefl m, .eqRefl e, ht] using [subst_truncExpPrefix]

private theorem eq_of_zt_ofNat {a b : PTm n}
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a) (ZT.ofNat b)) : Γ ⊢[PRAAx] a ≐ b :=
  le_antisymm
    (le_of_zle_ofNat (zle_congr (zt_eq_symm h) (zt_eq_refl (ZT.ofNat b)) (zle_refl _)))
    (le_of_zle_ofNat (zle_congr h (zt_eq_refl (ZT.ofNat a)) (zle_refl _)))

/-- Sum of kernel diagonal exponents `∑_{i < r} kerExp(i)`. -/
def kerExpSum (p A r m e : PTm n) : PTm n := kerExpPrefix p A r m e r

/-- Sum of image diagonal exponents `∑_{j < m} imExp(j)`. -/
def imExpSum (p A r m e : PTm n) : PTm n := imExpPrefix p A r m e m

ipra_subst kerExpSum [subst_kerExpPrefix]
ipra_subst imExpSum [subst_imExpPrefix]

theorem imExp_le (p A r m e j : PTm n) : Γ ⊢[PRAAx] le (imExp p A r m e j) e :=
  .orE (lt_or_le j (minNat r m))
    (le_trans (le_of_eq_ipra (condVal_one (isLt_of_lt Prf.hyp0))) (truncExp_le p e _))
    (le_of_eq_ipra (condVal_zero (isLt_of_le Prf.hyp0)))

theorem kerExpSum_add_imExpSum (p A r m e : PTm n) :
    Γ ⊢[PRAAx] kerExpSum p A r m e + imExpSum p A r m e ≐ m * e := by
  let k := minNat r m
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e; let k₁ := minNat r₁ m₁
  let f1 : Fm PTm (n + 1) :=
    kerExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0) + truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (var 0) k₁) ≐
      minNat (var 0) k₁ * e₁
  have h1All : Γ ⊢[PRAAx] .all f1 := by
    ipra_qfind (by trivial)
      [f1, p₁, A₁, r₁, m₁, e₁, k₁, subst_kerExpPrefix, subst_truncExpPrefix, subst_minNat,
        PTm.subst_add, PTm.subst_mul]
    · have h0 : Γ ⊢[PRAAx] minNat zero k ≐ zero := minNat_of_le_left (zero_le k)
      have z1 := kerExpPrefix_zero (Γ := Γ) p A r m e
      have z2 := (truncExpPrefix_congr (p := p) (A := A) (r := r) (m := m) (e := e) h0).eqTrans
        (truncExpPrefix_zero p A r m e)
      have z3 : Γ ⊢[PRAAx] minNat zero k * e ≐ zero := (congrMul h0 (.eqRefl e)).eqTrans (zero_mul e)
      exact (congrAdd z1 z2).eqTrans ((zero_add _).eqTrans z3.eqSymm)
    · let Δ := f1 :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] kerExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0) +
          truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (var 0) k₁) ≐ minNat (var 0) k₁ * e₁ := Prf.hyp0
      have hKs := kerExpPrefix_succ (Γ := Δ) p₁ A₁ r₁ m₁ e₁ (var 0)
      refine .orE (lt_or_le (var 0) k₁) ?_ ?_
      · let Δlt := lt (var 0) k₁ :: Δ
        have hM0 : Δlt ⊢[PRAAx] minNat (var 0) k₁ ≐ var 0 := minNat_of_lt Prf.hyp0
        have hM1 : Δlt ⊢[PRAAx] minNat (succ (var 0)) k₁ ≐ succ (var 0) :=
          minNat_of_le_left Prf.hyp0
        have hT := (truncExpPrefix_congr (p := p₁) (A := A₁) (r := r₁) (m := m₁) (e := e₁) hM1).eqTrans
          (truncExpPrefix_succ p₁ A₁ r₁ m₁ e₁ (var 0))
        have hT0 := truncExpPrefix_congr (p := p₁) (A := A₁) (r := r₁) (m := m₁) (e := e₁) hM0
        have hKval : Δlt ⊢[PRAAx] kerExp p₁ A₁ r₁ m₁ e₁ (var 0) ≐
            PTm.monus e₁ (truncExp p₁ e₁ (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0))) :=
          condVal_one (isLt_of_lt Prf.hyp0)
        have hSumC : Δlt ⊢[PRAAx] kerExp p₁ A₁ r₁ m₁ e₁ (var 0) +
            truncExp p₁ e₁ (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0)) ≐ e₁ :=
          (congrAdd hKval (.eqRefl _)).eqTrans
            ((add_comm _ _).eqTrans (eq_add_of_le (truncExp_le p₁ e₁ _)).eqSymm)
        have hMulS : Δlt ⊢[PRAAx] minNat (succ (var 0)) k₁ * e₁ ≐ var 0 * e₁ + e₁ :=
          (congrMul hM1 (.eqRefl e₁)).eqTrans (succ_mul (var 0) e₁)
        have hMul0 : Δlt ⊢[PRAAx] minNat (var 0) k₁ * e₁ ≐ var 0 * e₁ :=
          congrMul hM0 (.eqRefl e₁)
        refine eq_of_zt_ofNat (ZT.derive ?_)
        have eIH := natEq (ih.wk : Δlt ⊢[PRAAx] _); have eKs := natEq (hKs.wk : Δlt ⊢[PRAAx] _); have eT := natEq hT
        have eT0 := natEq hT0; have eSC := natEq hSumC; have eMS := natEq hMulS; have eM0 := natEq hMul0
        simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at eIH eKs eT eT0 eSC eMS eM0 ⊢
        linear_combination eIH + eKs + eT - eT0 + eSC - eMS + eM0
      · let Δge := le k₁ (var 0) :: Δ
        have hM0 : Δge ⊢[PRAAx] minNat (var 0) k₁ ≐ k₁ := minNat_of_le_right Prf.hyp0
        have hM1 : Δge ⊢[PRAAx] minNat (succ (var 0)) k₁ ≐ k₁ :=
          minNat_of_le_right (le_trans Prf.hyp0 (le_succ_self (var 0)))
        have hK0 : Δge ⊢[PRAAx] kerExp p₁ A₁ r₁ m₁ e₁ (var 0) ≐ zero :=
          condVal_zero (isLt_of_le Prf.hyp0)
        have hKeq : Δge ⊢[PRAAx] kerExpPrefix p₁ A₁ r₁ m₁ e₁ (succ (var 0)) ≐
            kerExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0) :=
          hKs.wk.eqTrans ((congrAdd (.eqRefl _) hK0).eqTrans (add_zero _))
        have hTeq : Δge ⊢[PRAAx] truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (succ (var 0)) k₁) ≐
            truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (var 0) k₁) :=
          truncExpPrefix_congr (hM1.eqTrans hM0.eqSymm)
        have hMeq : Δge ⊢[PRAAx] minNat (succ (var 0)) k₁ * e₁ ≐ minNat (var 0) k₁ * e₁ :=
          congrMul (hM1.eqTrans hM0.eqSymm) (.eqRefl e₁)
        exact ((congrAdd hKeq hTeq).eqTrans ih.wk).eqTrans hMeq.eqSymm
  have hKer : Γ ⊢[PRAAx] kerExpSum p A r m e + truncExpPrefix p A r m e k ≐ k * e := by
    have ha : Γ ⊢[PRAAx] kerExpPrefix p A r m e r + truncExpPrefix p A r m e (minNat r k) ≐
        minNat r k * e := by
      simpa only [f1, Fm.subst_eq, subst_kerExpPrefix, subst_truncExpPrefix, subst_minNat, PTm.subst_add,
        PTm.subst_mul, k₁, p₁, A₁, r₁, m₁, e₁, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using h1All.allE r
    have hmk : Γ ⊢[PRAAx] minNat r k ≐ k := minNat_of_le_right (minNat_le_left r m)
    exact (congrAdd (.eqRefl _) (truncExpPrefix_congr hmk.eqSymm)).eqTrans
      (ha.eqTrans (congrMul hmk (.eqRefl e)))
  let f2 : Fm PTm (n + 1) :=
    imExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0) + minNat (var 0) k₁ * e₁ ≐
      truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (var 0) k₁) + var 0 * e₁
  have h2All : Γ ⊢[PRAAx] .all f2 := by
    ipra_qfind (by trivial)
      [f2, p₁, A₁, r₁, m₁, e₁, k₁, subst_imExpPrefix, subst_truncExpPrefix, subst_minNat,
        PTm.subst_add, PTm.subst_mul]
    · have h0 : Γ ⊢[PRAAx] minNat zero k ≐ zero := minNat_of_le_left (zero_le k)
      have z1 := imExpPrefix_zero (Γ := Γ) p A r m e
      have z2 : Γ ⊢[PRAAx] minNat zero k * e ≐ zero := (congrMul h0 (.eqRefl e)).eqTrans (zero_mul e)
      have z3 := (truncExpPrefix_congr (p := p) (A := A) (r := r) (m := m) (e := e) h0).eqTrans
        (truncExpPrefix_zero p A r m e)
      have z4 : Γ ⊢[PRAAx] zero * e ≐ zero := zero_mul e
      exact (congrAdd z1 z2).eqTrans ((zero_add _).eqTrans ((congrAdd z3 z4).eqTrans (zero_add _)).eqSymm)
    · let Δ := f2 :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] imExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0) + minNat (var 0) k₁ * e₁ ≐
          truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (var 0) k₁) + var 0 * e₁ := Prf.hyp0
      have hIs := imExpPrefix_succ (Γ := Δ) p₁ A₁ r₁ m₁ e₁ (var 0)
      have hVE : Δ ⊢[PRAAx] succ (var 0) * e₁ ≐ var 0 * e₁ + e₁ := succ_mul (var 0) e₁
      refine .orE (lt_or_le (var 0) k₁) ?_ ?_
      · let Δlt := lt (var 0) k₁ :: Δ
        have hM0 : Δlt ⊢[PRAAx] minNat (var 0) k₁ ≐ var 0 := minNat_of_lt Prf.hyp0
        have hM1 : Δlt ⊢[PRAAx] minNat (succ (var 0)) k₁ ≐ succ (var 0) :=
          minNat_of_le_left Prf.hyp0
        have hIval : Δlt ⊢[PRAAx] imExp p₁ A₁ r₁ m₁ e₁ (var 0) ≐
            truncExp p₁ e₁ (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0)) :=
          condVal_one (isLt_of_lt Prf.hyp0)
        have hT1 := (truncExpPrefix_congr (p := p₁) (A := A₁) (r := r₁) (m := m₁) (e := e₁) hM1).eqTrans
          (truncExpPrefix_succ p₁ A₁ r₁ m₁ e₁ (var 0))
        have hT0 := truncExpPrefix_congr (p := p₁) (A := A₁) (r := r₁) (m := m₁) (e := e₁) hM0
        have hMul1 : Δlt ⊢[PRAAx] minNat (succ (var 0)) k₁ * e₁ ≐ minNat (var 0) k₁ * e₁ + e₁ :=
          (congrMul hM1 (.eqRefl e₁)).eqTrans ((succ_mul (var 0) e₁).eqTrans
            (congrAdd (congrMul hM0.eqSymm (.eqRefl e₁)) (.eqRefl e₁)))
        refine eq_of_zt_ofNat (ZT.derive ?_)
        have eIH := natEq (ih.wk : Δlt ⊢[PRAAx] _); have eIs := natEq (hIs.wk : Δlt ⊢[PRAAx] _); have eIv := natEq hIval
        have eT1 := natEq hT1; have eT0 := natEq hT0; have eM1 := natEq hMul1; have eVE := natEq (hVE.wk : Δlt ⊢[PRAAx] _)
        simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at eIH eIs eIv eT1 eT0 eM1 eVE ⊢
        linear_combination eIH + eIs + eIv - eT1 + eT0 + eM1 - eVE
      · let Δge := le k₁ (var 0) :: Δ
        have hM0 : Δge ⊢[PRAAx] minNat (var 0) k₁ ≐ k₁ := minNat_of_le_right Prf.hyp0
        have hM1 : Δge ⊢[PRAAx] minNat (succ (var 0)) k₁ ≐ k₁ :=
          minNat_of_le_right (le_trans Prf.hyp0 (le_succ_self (var 0)))
        have hIval : Δge ⊢[PRAAx] imExp p₁ A₁ r₁ m₁ e₁ (var 0) ≐ e₁ :=
          condVal_zero (isLt_of_le Prf.hyp0)
        have hTeq : Δge ⊢[PRAAx] truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (succ (var 0)) k₁) ≐
            truncExpPrefix p₁ A₁ r₁ m₁ e₁ (minNat (var 0) k₁) :=
          truncExpPrefix_congr (hM1.eqTrans hM0.eqSymm)
        have hMeq : Δge ⊢[PRAAx] minNat (succ (var 0)) k₁ * e₁ ≐ minNat (var 0) k₁ * e₁ :=
          congrMul (hM1.eqTrans hM0.eqSymm) (.eqRefl e₁)
        refine eq_of_zt_ofNat (ZT.derive ?_)
        have eIH := natEq (ih.wk : Δge ⊢[PRAAx] _); have eIs := natEq (hIs.wk : Δge ⊢[PRAAx] _); have eIv := natEq hIval
        have eTeq := natEq hTeq; have eMeq := natEq hMeq; have eVE := natEq (hVE.wk : Δge ⊢[PRAAx] _)
        simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at eIH eIs eIv eTeq eMeq eVE ⊢
        linear_combination eIH + eIs + eIv - eTeq + eMeq - eVE
  have hIm : Γ ⊢[PRAAx] imExpSum p A r m e + k * e ≐ truncExpPrefix p A r m e k + m * e := by
    have ha : Γ ⊢[PRAAx] imExpPrefix p A r m e m + minNat m k * e ≐
        truncExpPrefix p A r m e (minNat m k) + m * e := by
      simpa only [f2, Fm.subst_eq, subst_imExpPrefix, subst_truncExpPrefix, subst_minNat, PTm.subst_add,
        PTm.subst_mul, k₁, p₁, A₁, r₁, m₁, e₁, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using h2All.allE m
    have hmk : Γ ⊢[PRAAx] minNat m k ≐ k := minNat_of_le_right (minNat_le_right r m)
    exact (congrAdd (.eqRefl _) (congrMul hmk.eqSymm (.eqRefl e))).eqTrans
      (ha.eqTrans (congrAdd (truncExpPrefix_congr hmk) (.eqRefl (m * e))))
  refine eq_of_zt_ofNat (ZT.derive ?_)
  have eK := natEq hKer; have eI := natEq hIm
  simp only [ZT.toZ_ofNat, Q.mk_add, map_add] at eK eI ⊢
  linear_combination eK + eI

private def kerDiagVecBody : PTm 2 :=
  let param := var 1
  let p := fstT param
  let A := fstT (sndT param)
  let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param)))
  let e := sndT (sndT (sndT (sndT param)))
  pPow p (kerExp p A r m e (var 0))

private def imDiagVecBody : PTm 2 :=
  let param := var 1
  let p := fstT param
  let A := fstT (sndT param)
  let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param)))
  let e := sndT (sndT (sndT (sndT param)))
  pPow p (imExp p A r m e (var 0))

/-- Diagonal vector of `p^{kerExp i}` (`i < r`). -/
def kerDiagVec (p A r m e : PTm n) : PTm n :=
  sequence kerDiagVecBody r (expParam p A r m e)

/-- Diagonal `r × r` matrix `diag(p^{kerExp i})` for `kerLattice`. -/
def kerDiagMat (p A r m e : PTm n) : PTm n :=
  diagMat r (kerDiagVec p A r m e)

/-- Diagonal vector of `p^{imExp j}` (`j < m`). -/
def imDiagVec (p A r m e : PTm n) : PTm n :=
  sequence imDiagVecBody m (expParam p A r m e)

/-- Diagonal `m × m` matrix `diag(p^{imExp j})` matching `imLattice` invariant factors. -/
def imDiagMat (p A r m e : PTm n) : PTm n :=
  diagMat m (imDiagVec p A r m e)

ipra_subst kerDiagVec [subst_sequence, subst_expParam]
ipra_subst kerDiagMat [subst_diagMat, subst_kerDiagVec]
ipra_subst imDiagVec [subst_sequence, subst_expParam]
ipra_subst imDiagMat [subst_diagMat, subst_imDiagVec]

theorem kerDiagVec_at (p A r m e i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (kerDiagVec p A r m e) i ≐ pPow p (kerExp p A r m e i) := by
  have hdec := sequence_decode (x := expParam p A r m e) kerDiagVecBody hi
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [kerDiagVecBody, inst2, subst_pPow, subst_kerExp, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hdec
  refine hdec.eqTrans ?_
  ipra_congr (pPow (var 0) (kerExp (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl i] using [subst_pPow, subst_kerExp]

theorem imDiagVec_at (p A r m e j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (imDiagVec p A r m e) j ≐ pPow p (imExp p A r m e j) := by
  have hdec := sequence_decode (x := expParam p A r m e) imDiagVecBody hj
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [imDiagVecBody, inst2, subst_pPow, subst_imExp, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hdec
  refine hdec.eqTrans ?_
  ipra_congr (pPow (var 0) (imExp (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl j] using [subst_pPow, subst_imExp]

theorem integralRect_kerDiagMat (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (kerDiagMat p A r m e) r r := by
  refine integralRect_diagMat p r (kerDiagVec p A r m e) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let Δ := lt (var 0) r₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hdec : Δ ⊢[PRAAx] entry (kerDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) ≐
      pPow p₁ (kerExp p₁ A₁ r₁ m₁ e₁ (var 0)) :=
    kerDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0
  have hint := integral_congr (.eqRefl p₁) hdec.eqSymm (pPow_props p₁ _ hp₁).andE₁
  simpa only [Δ, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_kerDiagVec] using hint

theorem integralRect_imDiagMat (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (imDiagMat p A r m e) m m := by
  refine integralRect_diagMat p m (imDiagVec p A r m e) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hdec : Δ ⊢[PRAAx] entry (imDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) ≐
      pPow p₁ (imExp p₁ A₁ r₁ m₁ e₁ (var 0)) :=
    imDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0
  have hint := integral_congr (.eqRefl p₁) hdec.eqSymm (pPow_props p₁ _ hp₁).andE₁
  simpa only [Δ, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_imDiagVec] using hint

theorem kerDiagMat_isDiagMat (p A r m e : PTm n) :
    Γ ⊢[PRAAx] isDiagMat (kerDiagMat p A r m e) r := by
  refine isDiagMat_intro (kerDiagMat p A r m e) r ?_
  let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
  let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
  let e₂ := Syn.shift (Syn.shift e)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) r₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hoff : Δ ⊢[PRAAx] cell (kerDiagMat p₂ A₂ r₂ m₂ e₂) (var 1) (var 0) ≐ scalarZero := by
    simpa only [kerDiagMat] using diagMat_off r₂ (kerDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) (var 0)
      Prf.hyp2 Prf.hyp1 Prf.hyp0
  simpa only [Δ, p₂, A₂, r₂, m₂, e₂, Syn.shift, subst_kerDiagMat] using rationalEq_of_eq hoff

theorem imDiagMat_isDiagMat (p A r m e : PTm n) :
    Γ ⊢[PRAAx] isDiagMat (imDiagMat p A r m e) m := by
  refine isDiagMat_intro (imDiagMat p A r m e) m ?_
  let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
  let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
  let e₂ := Syn.shift (Syn.shift e)
  let Δ := neg (var 1 ≐ var 0) :: lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hoff : Δ ⊢[PRAAx] cell (imDiagMat p₂ A₂ r₂ m₂ e₂) (var 1) (var 0) ≐ scalarZero := by
    simpa only [imDiagMat] using diagMat_off m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) (var 0)
      Prf.hyp2 Prf.hyp1 Prf.hyp0
  simpa only [Δ, p₂, A₂, r₂, m₂, e₂, Syn.shift, subst_imDiagMat] using rationalEq_of_eq hoff

theorem kerDiagMat_det_val (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (kerDiagMat p A r m e) r) ⋏
      ZT.eq (value p (determinant (kerDiagMat p A r m e) r)) (ZT.ofNat (kerExpSum p A r m e)) := by
  have hDiag := kerDiagMat_isDiagMat (Γ := Γ) p A r m e
  have hNzAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      nonzero (cell (Syn.shift (kerDiagMat p A r m e)) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
    let m₁ := Syn.shift m; let e₁ := Syn.shift e
    let Δ := lt (var 0) r₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (diagMat_diag r₁ (kerDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl _)).eqTrans
        (kerDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0)
    have hnz := nonzero_of_rationalEq (pPow_props p₁ _ hp₁).andE₂.andE₁ (rationalEq_of_eq hc)
    change Δ ⊢[PRAAx] nonzero (cell (kerDiagMat p₁ A₁ r₁ m₁ e₁) (var 0) (var 0)) at hnz
    simpa only [Δ, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_kerDiagMat] using hnz
  have hDet := determinant_diag_val p (kerDiagMat p A r m e) r hp hDiag hNzAll
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let sumFm : Fm PTm (n + 1) :=
    le (var 0) r₁ ⟶
      ZT.eq (diagValSum p₁ (kerDiagMat p₁ A₁ r₁ m₁ e₁) (var 0))
        (ZT.ofNat (kerExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0)))
  have hSumAll : Γ ⊢[PRAAx] .all sumFm := by
    ipra_qfind (by trivial)
      [sumFm, p₁, A₁, r₁, m₁, e₁, Fm.subst_imp, subst_le, ZT.subst_eq, ZT.subst_ofNat,
        subst_diagValSum, subst_kerDiagMat, subst_kerExpPrefix]
    · refine .impI ?_
      refine ZT.derive ?_
      have ez := natEq (kerExpPrefix_zero (Γ := le zero r :: Γ) p A r m e)
      rw [toZ_diagValSum_zero, ZT.toZ_ofNat, ez, Q.mk_zero, map_zero]
    · refine .impI ?_
      let Δ := le (succ (var 0)) r₁ :: sumFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) r₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ (kerDiagMat p₁ A₁ r₁ m₁ e₁) (var 0))
          (ZT.ofNat (kerExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0))) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
      have hcell := (diagMat_diag r₁ (kerDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) (var 0) hlt hlt (.eqRefl _)).eqTrans
        (kerDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) hlt)
      have hpp := pPow_props p₁ (kerExp p₁ A₁ r₁ m₁ e₁ (var 0)) hp₁
      have hcv := congr_value p₁ (cell (kerDiagMat p₁ A₁ r₁ m₁ e₁) (var 0) (var 0)) _ hp₁
        hpp.andE₂.andE₁ (rationalEq_of_eq hcell)
      have hks := natEq (kerExpPrefix_succ (Γ := Δ) p₁ A₁ r₁ m₁ e₁ (var 0))
      refine ZT.derive ?_
      have eIH := ZT.toZ_eq ih
      have eCell := ZT.toZ_eq hcv.andE₂
      have ePP := ZT.toZ_eq hpp.andE₂.andE₂
      rw [toZ_diagValSum_succ, eIH, eCell, ePP, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, hks,
        Q.mk_add, map_add]
  have hSumEq : Γ ⊢[PRAAx] ZT.eq (diagValSum p (kerDiagMat p A r m e) r)
      (ZT.ofNat (kerExpSum p A r m e)) := by
    have ha : Γ ⊢[PRAAx] le r r ⟶ ZT.eq (diagValSum p (kerDiagMat p A r m e) r)
        (ZT.ofNat (kerExpPrefix p A r m e r)) := by
      simpa only [sumFm, p₁, A₁, r₁, m₁, e₁, Fm.subst_imp, subst_le, ZT.subst_eq, ZT.subst_ofNat,
        subst_diagValSum, subst_kerDiagMat, subst_kerExpPrefix, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hSumAll.allE r
    exact Prf.impE ha (le_refl r)
  exact .andI hDet.andE₁ (zt_eq_trans hDet.andE₂ hSumEq)

theorem imDiagMat_det_val (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (imDiagMat p A r m e) m) ⋏
      ZT.eq (value p (determinant (imDiagMat p A r m e) m)) (ZT.ofNat (imExpSum p A r m e)) := by
  have hDiag := imDiagMat_isDiagMat (Γ := Γ) p A r m e
  have hNzAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift (imDiagMat p A r m e)) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
    let m₁ := Syn.shift m; let e₁ := Syn.shift e
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (diagMat_diag m₁ (imDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl _)).eqTrans
        (imDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0)
    have hnz := nonzero_of_rationalEq (pPow_props p₁ _ hp₁).andE₂.andE₁ (rationalEq_of_eq hc)
    change Δ ⊢[PRAAx] nonzero (cell (imDiagMat p₁ A₁ r₁ m₁ e₁) (var 0) (var 0)) at hnz
    simpa only [Δ, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_imDiagMat] using hnz
  have hDet := determinant_diag_val p (imDiagMat p A r m e) m hp hDiag hNzAll
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let sumFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶
      ZT.eq (diagValSum p₁ (imDiagMat p₁ A₁ r₁ m₁ e₁) (var 0))
        (ZT.ofNat (imExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0)))
  have hSumAll : Γ ⊢[PRAAx] .all sumFm := by
    ipra_qfind (by trivial)
      [sumFm, p₁, A₁, r₁, m₁, e₁, Fm.subst_imp, subst_le, ZT.subst_eq, ZT.subst_ofNat,
        subst_diagValSum, subst_imDiagMat, subst_imExpPrefix]
    · refine .impI ?_
      refine ZT.derive ?_
      have ez := natEq (imExpPrefix_zero (Γ := le zero m :: Γ) p A r m e)
      rw [toZ_diagValSum_zero, ZT.toZ_ofNat, ez, Q.mk_zero, map_zero]
    · refine .impI ?_
      let Δ := le (succ (var 0)) m₁ :: sumFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
      have ih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ (imDiagMat p₁ A₁ r₁ m₁ e₁) (var 0))
          (ZT.ofNat (imExpPrefix p₁ A₁ r₁ m₁ e₁ (var 0))) :=
        Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_of_lt hlt)
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
      have hcell := (diagMat_diag m₁ (imDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) (var 0) hlt hlt (.eqRefl _)).eqTrans
        (imDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) hlt)
      have hpp := pPow_props p₁ (imExp p₁ A₁ r₁ m₁ e₁ (var 0)) hp₁
      have hcv := congr_value p₁ (cell (imDiagMat p₁ A₁ r₁ m₁ e₁) (var 0) (var 0)) _ hp₁
        hpp.andE₂.andE₁ (rationalEq_of_eq hcell)
      have hks := natEq (imExpPrefix_succ (Γ := Δ) p₁ A₁ r₁ m₁ e₁ (var 0))
      refine ZT.derive ?_
      have eIH := ZT.toZ_eq ih
      have eCell := ZT.toZ_eq hcv.andE₂
      have ePP := ZT.toZ_eq hpp.andE₂.andE₂
      rw [toZ_diagValSum_succ, eIH, eCell, ePP, ZT.toZ_ofNat, ZT.toZ_ofNat, ZT.toZ_ofNat, hks,
        Q.mk_add, map_add]
  have hSumEq : Γ ⊢[PRAAx] ZT.eq (diagValSum p (imDiagMat p A r m e) m)
      (ZT.ofNat (imExpSum p A r m e)) := by
    have ha : Γ ⊢[PRAAx] le m m ⟶ ZT.eq (diagValSum p (imDiagMat p A r m e) m)
        (ZT.ofNat (imExpPrefix p A r m e m)) := by
      simpa only [sumFm, p₁, A₁, r₁, m₁, e₁, Fm.subst_imp, subst_le, ZT.subst_eq, ZT.subst_ofNat,
        subst_diagValSum, subst_imDiagMat, subst_imExpPrefix, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hSumAll.allE m
    exact Prf.impE ha (le_refl m)
  exact .andI hDet.andE₁ (zt_eq_trans hDet.andE₂ hSumEq)

/-! ### Section 2C: Kernel Lattice (`kerLattice`), Image Determinant, and Exact Sequence Additivity -/

/-- Kernel submodule lattice `ker(· Φ : B → (ℤ_(p)/p^e)^m)` lifted back to an `r × r` basis
in `ℤ_(p)^r`: `kerDiagMat(B·Φ) · L(B·Φ) · B`. -/
def kerLattice (p B Φ r m e : PTm n) : PTm n :=
  let A := matMul B Φ r r m
  matMul (matMul (kerDiagMat p A r m e) (smithL p A r m) r r r) B r r r

ipra_subst kerLattice [subst_matMul, subst_kerDiagMat, subst_smithL]

private theorem kerDiagMat_inv_pair (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let D := kerDiagMat p A r m e
    Γ ⊢[PRAAx] matEq (matMul D (diagInvMat D r) r r r) (identityMat r) r r ⋏
      matEq (matMul (diagInvMat D r) D r r r) (identityMat r) r r := by
  intro D
  have hDiag := kerDiagMat_isDiagMat (Γ := Γ) p A r m e
  have hNzAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift r) ⟶
      nonzero (cell (Syn.shift D) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
    let m₁ := Syn.shift m; let e₁ := Syn.shift e
    let Δ := lt (var 0) r₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (diagMat_diag r₁ (kerDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl _)).eqTrans
        (kerDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0)
    have hnz := nonzero_of_rationalEq (pPow_props p₁ _ hp₁).andE₂.andE₁ (rationalEq_of_eq hc)
    change Δ ⊢[PRAAx] nonzero (cell (kerDiagMat p₁ A₁ r₁ m₁ e₁) (var 0) (var 0)) at hnz
    simpa only [Δ, D, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_kerDiagMat] using hnz
  exact .andI (matMul_diag_diagInv_right D r hDiag hNzAll) (matMul_diag_diagInv_left D r hDiag hNzAll)

private theorem imDiagMat_inv_pair (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let D := imDiagMat p A r m e
    Γ ⊢[PRAAx] matEq (matMul D (diagInvMat D m) m m m) (identityMat m) m m ⋏
      matEq (matMul (diagInvMat D m) D m m m) (identityMat m) m m := by
  intro D
  have hDiag := imDiagMat_isDiagMat (Γ := Γ) p A r m e
  have hNzAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift D) (var 0) (var 0))) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
    let m₁ := Syn.shift m; let e₁ := Syn.shift e
    let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
    have hc : Δ ⊢[PRAAx] _ :=
      (diagMat_diag m₁ (imDiagVec p₁ A₁ r₁ m₁ e₁) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl _)).eqTrans
        (imDiagVec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0)
    have hnz := nonzero_of_rationalEq (pPow_props p₁ _ hp₁).andE₂.andE₁ (rationalEq_of_eq hc)
    change Δ ⊢[PRAAx] nonzero (cell (imDiagMat p₁ A₁ r₁ m₁ e₁) (var 0) (var 0)) at hnz
    simpa only [Δ, D, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_imDiagMat] using hnz
  exact .andI (matMul_diag_diagInv_right D m hDiag hNzAll) (matMul_diag_diagInv_left D m hDiag hNzAll)

theorem kerLattice_integral (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] integralRect p (kerLattice p B Φ r m e) r r := by
  let A := matMul B Φ r r m
  have hA := integralRect_matMul p B Φ r r m hp hB hΦ
  have hL := (local_smith_unimodular_left p A r m hp hA).andE₁
  exact integralRect_matMul p _ B r r r hp
    (integralRect_matMul p (kerDiagMat p A r m e) (smithL p A r m) r r r hp
      (integralRect_kerDiagMat p A r m e hp) hL) hB

theorem kerLattice_det_val (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r))
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] nonzero (determinant (kerLattice p B Φ r m e) r) ⋏
      ZT.eq (value p (determinant (kerLattice p B Φ r m e) r))
        (ZT.ofNat (kerExpSum p (matMul B Φ r r m) r m e) + value p (determinant B r)) := by
  let A := matMul B Φ r r m
  have hA := integralRect_matMul p B Φ r r m hp hBInt hΦ
  have hUniL := local_smith_unimodular_left p A r m hp hA
  have hDetL := unimodular_det_unit p (smithL p A r m) (smithLinv p A r m) r hp hUniL
  have hDetD := kerDiagMat_det_val p A r m e hp
  have hDL := det_val_mul_right hp hDetD.andE₁ hDetL.andE₁
  have hFull := det_val_mul_right hp hDL.andE₁ hBNz
  refine .andI hFull.andE₁ (ZT.derive ?_)
  have eF := ZT.toZ_eq hFull.andE₂
  have eDL := ZT.toZ_eq hDL.andE₂
  have eD := ZT.toZ_eq hDetD.andE₂
  have eL := ZT.toZ_eq hDetL.andE₂
  simp only [ZT.toZ_add] at eF eDL ⊢
  dsimp only [kerLattice]
  rw [eF, eDL, eD, eL]
  simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]
  rfl

theorem subModLattice_kerLattice (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hBNz : Γ ⊢[PRAAx] nonzero (determinant B r))
    (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] subModLattice p (kerLattice p B Φ r m e) B r := by
  let A := matMul B Φ r r m
  have hA := integralRect_matMul p B Φ r r m hp hBInt hΦ
  have hL := (local_smith_unimodular_left p A r m hp hA).andE₁
  have hX := integralRect_matMul p (kerDiagMat p A r m e) (smithL p A r m) r r r hp
    (integralRect_kerDiagMat p A r m e hp) hL
  exact subModLattice_of_factor hp hBInt hBNz hX
    (matEq_refl (kerLattice p B Φ r m e) r r)

theorem kerLattice_annihilates (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hBInt : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] peDivRect p e (matMul (kerLattice p B Φ r m e) Φ r r m) r m := by
  let A := matMul B Φ r r m
  let D := kerDiagMat p A r m e
  let L := smithL p A r m
  let R := smithR p A r m
  let Rinv := smithRinv p A r m
  let S := smithS p A r m
  have hA := integralRect_matMul p B Φ r r m hp hBInt hΦ
  have hUniR := local_smith_unimodular_right p A r m hp hA
  have hRinvInt := hUniR.andE₂.andE₁
  have hRRinv := hUniR.andE₂.andE₂.andE₁
  have hFac := local_smith_factorization p A r m hp hA
  have hLA_eq : Γ ⊢[PRAAx] matEq (matMul L A r r m) (matMul S Rinv r m m) r m := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul L A r r m) r m)
    have q2 := matMul_congr_right (matMul L A r r m) r m m (matEq_symm hRRinv)
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul L A r r m) R Rinv r m m m)
    have q4 := matMul_congr_left Rinv r m m (matEq_symm hFac)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 q4))
  have hMainEq : Γ ⊢[PRAAx] matEq (matMul (kerLattice p B Φ r m e) Φ r r m)
      (matMul (matMul D S r r m) Rinv r m m) r m := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul D L r r r) B Φ r r r m
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul D L r r r) r r m (matEq_refl A r m)
    have p3 : Γ ⊢[PRAAx] _ := matMul_assoc D L A r r r m
    have p4 := matMul_congr_right D r r m hLA_eq
    have p5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc D S Rinv r r m m)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))
  have hSInt := local_smith_integral p A r m hp hA
  have hDSDiv : Γ ⊢[PRAAx] peDivRect p e (matMul D S r r m) r m := by
    refine peDivRect_intro_atLeast p e (matMul D S r r m) r m hp ?_
    let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
    let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
    let e₂ := Syn.shift (Syn.shift e); let D₂ := kerDiagMat p₂ A₂ r₂ m₂ e₂
    let S₂ := smithS p₂ A₂ r₂ m₂
    let Δ := lt (var 0) m₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ r₂ m₂ := by
      simpa only [Δ, p₂, A₂, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
        Syn.shift] using hA.shift.shift.wk.wk
    have hS₂Int : Δ ⊢[PRAAx] integralRect p₂ S₂ r₂ m₂ := by
      simpa only [Δ, p₂, S₂, S, A₂, A, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_smithS, subst_matMul, Syn.shift] using hSInt.shift.shift.wk.wk
    have hmul : Δ ⊢[PRAAx] rationalEq (cell (matMul D₂ S₂ r₂ r₂ m₂) (var 1) (var 0))
        (multiply (entry (kerDiagVec p₂ A₂ r₂ m₂ e₂) (var 1)) (cell S₂ (var 1) (var 0))) :=
      matMul_diag_left (kerDiagVec p₂ A₂ r₂ m₂ e₂) S₂ r₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hres : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat e₂) (cell (matMul D₂ S₂ r₂ r₂ m₂) (var 1) (var 0)) := by
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · let Δe := (var 1 ≐ var 0) :: Δ
        have hMin : Δe ⊢[PRAAx] lt (var 1) (minNat r₂ m₂) :=
          lt_minNat_of_lt_lt Prf.hyp1.wk (lt_congr Prf.hyp0.eqSymm (.eqRefl m₂) Prf.hyp0.wk)
        have hkExp : Δe ⊢[PRAAx] kerExp p₂ A₂ r₂ m₂ e₂ (var 1) ≐
            PTm.monus e₂ (truncExp p₂ e₂ (cell S₂ (var 1) (var 1))) :=
          condVal_one (isLt_of_lt hMin)
        have hkVal : Δe ⊢[PRAAx] entry (kerDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) ≐
            pPow p₂ (PTm.monus e₂ (truncExp p₂ e₂ (cell S₂ (var 1) (var 1)))) :=
          (kerDiagVec_at p₂ A₂ r₂ m₂ e₂ (var 1) Prf.hyp1.wk).eqTrans
            (by
              ipra_congr (pPow (var 0) (var 1) : PTm 2)
                with [.eqRefl p₂, hkExp] using [subst_pPow])
        have hSeq : Δe ⊢[PRAAx] cell S₂ (var 1) (var 0) ≐ cell S₂ (var 1) (var 1) :=
          cell_congr (.eqRefl S₂) (.eqRefl (var 1)) Prf.hyp0.eqSymm
        have hmEq : Δe ⊢[PRAAx] rationalEq (cell (matMul D₂ S₂ r₂ r₂ m₂) (var 1) (var 0))
            (multiply (pPow p₂ (PTm.monus e₂ (truncExp p₂ e₂ (cell S₂ (var 1) (var 1)))))
              (cell S₂ (var 1) (var 1))) :=
          rationalEq_trans hmul.wk (rationalEq_of_eq (multiply_congr hkVal hSeq))
        have hSdiagInt : Δe ⊢[PRAAx] integral p₂ (cell S₂ (var 1) (var 1)) :=
          integralRect_at hS₂Int.wk Prf.hyp1.wk (lt_congr Prf.hyp0.eqSymm (.eqRefl m₂) Prf.hyp0.wk)
        exact atLeast_of_rationalEq hp₂.wk hmEq (truncExp_compl_mul_atLeast hp₂.wk hSdiagInt)
      · let Δn := neg (var 1 ≐ var 0) :: Δ
        have hoff : Δn ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero :=
          local_smith_off_diag_zero p₂ A₂ r₂ m₂ (var 1) (var 0) hp₂.wk hA₂.wk
            Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        have hm0 := rationalEq_trans hmul.wk (rationalEq_of_multiply_zero_right hoff)
        exact atLeast_of_rationalEq_zero p₂ _ (ZT.ofNat e₂) hm0
    simpa only [Δ, p₂, e₂, D₂, D, S₂, S, A₂, A, r₂, m₂, Syn.shift, subst_matMul, subst_kerDiagMat,
      subst_smithS] using hres
  exact peDivRect_congr_matEq hp hMainEq (peDivRect_matMul_right hp hDSDiv hRinvInt)

theorem kerLattice_universal (p B Φ C k r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m)
    (_hC : Γ ⊢[PRAAx] integralRect p C k r)
    (hCB : Γ ⊢[PRAAx] integralRect p (matMul C (localSmithInv p B r) k r r) k r)
    (hAnn : Γ ⊢[PRAAx] peDivRect p e (matMul C Φ k r m) k m) :
    Γ ⊢[PRAAx] integralRect p (matMul C (localSmithInv p (kerLattice p B Φ r m e) r) k r r) k r := by
  let A := matMul B Φ r r m
  let D := kerDiagMat p A r m e
  let Dinv := diagInvMat D r
  let L := smithL p A r m
  let Linv := smithLinv p A r m
  let R := smithR p A r m
  let S := smithS p A r m
  let K := kerLattice p B Φ r m e
  let Binv := localSmithInv p B r
  have hA := integralRect_matMul p B Φ r r m hp hB.andE₁ hΦ
  have hUniL := local_smith_unimodular_left p A r m hp hA
  have hLinvInt := hUniL.andE₂.andE₁
  have hLinvL := hUniL.andE₂.andE₂.andE₂
  have hLLinv := hUniL.andE₂.andE₂.andE₁
  have hRInt := (local_smith_unimodular_right p A r m hp hA).andE₁
  have hFac := local_smith_factorization p A r m hp hA
  have hDinv := kerDiagMat_inv_pair (Γ := Γ) p A r m e hp
  have hKInt := kerLattice_integral p B Φ r m e hp hB.andE₁ hΦ
  have hKNz := (kerLattice_det_val p B Φ r m e hp hB.andE₁ hB.andE₂.andE₁ hΦ).andE₁
  have hKinvRight := localSmithInv_mul_right p K r hp hKInt hKNz
  let J := matMul Binv (matMul Linv Dinv r r r) r r r
  have hKJ : Γ ⊢[PRAAx] matEq (matMul K J r r r) (identityMat r) r r := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul D L r r r) B J r r r r
    have q2 := matMul_congr_right (matMul D L r r r) r r r
      (matEq_trans (matEq_symm (matMul_assoc B Binv (matMul Linv Dinv r r r) r r r r))
        (matEq_trans (matMul_congr_left (matMul Linv Dinv r r r) r r r
          (localSmithInv_mul_right p B r hp hB.andE₁ hB.andE₂.andE₁))
          (matMul_id_left (matMul Linv Dinv r r r) r r)))
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc D L (matMul Linv Dinv r r r) r r r r
    have q4 := matMul_congr_right D r r r
      (matEq_trans (matEq_symm (matMul_assoc L Linv Dinv r r r r))
        (matEq_trans (matMul_congr_left Dinv r r r hLLinv) (matMul_id_left Dinv r r)))
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q4 hDinv.andE₁)))
  have hKinvEq : Γ ⊢[PRAAx] matEq (localSmithInv p K r) J r r := by
    let Kinv := localSmithInv p K r
    have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right Kinv r r)
    have p2 := matMul_congr_right Kinv r r r (matEq_symm hKJ)
    have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Kinv K J r r r r)
    have p4 := matMul_congr_left J r r r (localSmithInv_mul_left p K r hp hKInt hKNz)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 (matMul_id_left J r r))))
  let U := matMul (matMul C Binv k r r) Linv k r r
  have hUInt : Γ ⊢[PRAAx] integralRect p U k r := integralRect_matMul p _ Linv k r r hp hCB hLinvInt
  have hCKinvEq : Γ ⊢[PRAAx] matEq (matMul C (localSmithInv p K r) k r r) (matMul U Dinv k r r) k r := by
    have q1 := matMul_congr_right C k r r hKinvEq
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc C Binv (matMul Linv Dinv r r r) k r r r)
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul C Binv k r r) Linv Dinv k r r r)
    exact matEq_trans q1 (matEq_trans q2 q3)
  have hUS_eq : Γ ⊢[PRAAx] matEq (matMul U S k r m) (matMul (matMul C Φ k r m) R k m m) k m := by
    have hLBR : Γ ⊢[PRAAx] matEq (matMul L A r r m) (matMul L (matMul B Φ r r m) r r m) r m :=
      matEq_refl (matMul L A r r m) r m
    have s1 := matMul_congr_right U k r m hFac
    have s2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc U (matMul L A r r m) R k r m m)
    have s3 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul C Binv k r r) Linv (matMul L A r r m) k r r m
    have s4 := matMul_congr_right (matMul C Binv k r r) k r m
      (matEq_trans (matEq_symm (matMul_assoc Linv L A r r r m))
        (matEq_trans (matMul_congr_left A r r m hLinvL) (matMul_id_left A r m)))
    have s5 : Γ ⊢[PRAAx] _ := matMul_assoc C Binv A k r r m
    have s6 : Γ ⊢[PRAAx] _ := matMul_congr_right C k r m (matEq_symm (matMul_assoc Binv B Φ r r r m))
    have s7 := matMul_congr_right C k r m
      (matEq_trans (matMul_congr_left Φ r r m (localSmithInv_mul_left p B r hp hB.andE₁ hB.andE₂.andE₁))
        (matMul_id_left Φ r m))
    have s8 := matMul_congr_left R k m m (matEq_trans s3 (matEq_trans s4 (matEq_trans s5 (matEq_trans s6 s7))))
    exact matEq_trans s1 (matEq_trans s2 s8)
  have hUSDiv : Γ ⊢[PRAAx] peDivRect p e (matMul U S k r m) k m :=
    peDivRect_congr_matEq hp hUS_eq (peDivRect_matMul_right hp hAnn hRInt)
  have hSInt := local_smith_integral p A r m hp hA
  have hUDInt : Γ ⊢[PRAAx] integralRect p (matMul U Dinv k r r) k r := by
    refine integralRect_intro p (matMul U Dinv k r r) k r ?_
    let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
    let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
    let e₂ := Syn.shift (Syn.shift e); let k₂ := Syn.shift (Syn.shift k)
    let U₂ := Syn.shift (Syn.shift U); let S₂ := smithS p₂ A₂ r₂ m₂
    let D₂ := kerDiagMat p₂ A₂ r₂ m₂ e₂; let Dinv₂ := diagInvMat D₂ r₂
    let Δ := lt (var 0) r₂ :: lt (var 1) k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ r₂ m₂ := by
      simpa only [Δ, p₂, A₂, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
        Syn.shift] using hA.shift.shift.wk.wk
    have hU₂Int : Δ ⊢[PRAAx] integralRect p₂ U₂ k₂ r₂ := by
      simpa only [Δ, p₂, U₂, k₂, r₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
        Syn.shift] using hUInt.shift.shift.wk.wk
    have hS₂Int : Δ ⊢[PRAAx] integralRect p₂ S₂ r₂ m₂ := by
      simpa only [Δ, p₂, S₂, S, A₂, A, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_smithS, subst_matMul, Syn.shift] using hSInt.shift.shift.wk.wk
    have hUS₂Div : Δ ⊢[PRAAx] peDivRect p₂ e₂ (matMul U₂ S₂ k₂ r₂ m₂) k₂ m₂ := by
      simpa only [Δ, p₂, e₂, U₂, S₂, S, A₂, A, k₂, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_peDivRect, subst_matMul, subst_smithS, Syn.shift] using hUSDiv.shift.shift.wk.wk
    have hintUij : Δ ⊢[PRAAx] integral p₂ (cell U₂ (var 1) (var 0)) :=
      integralRect_at hU₂Int Prf.hyp1 Prf.hyp0
    have hWF : Δ ⊢[PRAAx] RationalNormalForm.wellFormed (cell (matMul U₂ Dinv₂ k₂ r₂ r₂) (var 1) (var 0)) :=
      wellFormedRect_at (wellFormedRect_matMul U₂ Dinv₂ k₂ r₂ r₂) Prf.hyp1 Prf.hyp0
    have hCellMul : Δ ⊢[PRAAx] rationalEq (cell (matMul U₂ Dinv₂ k₂ r₂ r₂) (var 1) (var 0))
        (multiply (pInvPow p₂ (kerExp p₂ A₂ r₂ m₂ e₂ (var 0))) (cell U₂ (var 1) (var 0))) := by
      have hm1 : Δ ⊢[PRAAx] rationalEq (cell (matMul U₂ Dinv₂ k₂ r₂ r₂) (var 1) (var 0))
          (multiply (cell U₂ (var 1) (var 0)) (entry (diagInvVec D₂ r₂) (var 0))) :=
        matMul_diag_right U₂ (diagInvVec D₂ r₂) k₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
      have hdv : Δ ⊢[PRAAx] entry (diagInvVec D₂ r₂) (var 0) ≐ reciprocal (cell D₂ (var 0) (var 0)) :=
        diagInvVec_at D₂ r₂ (var 0) Prf.hyp0
      have hdd1 : Δ ⊢[PRAAx] cell D₂ (var 0) (var 0) ≐ entry (kerDiagVec p₂ A₂ r₂ m₂ e₂) (var 0) :=
        diagMat_diag r₂ (kerDiagVec p₂ A₂ r₂ m₂ e₂) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl (var 0))
      have hdd : Δ ⊢[PRAAx] cell D₂ (var 0) (var 0) ≐ pPow p₂ (kerExp p₂ A₂ r₂ m₂ e₂ (var 0)) :=
        hdd1.eqTrans (kerDiagVec_at p₂ A₂ r₂ m₂ e₂ (var 0) Prf.hyp0)
      have heq := (multiply_congr (.eqRefl (cell U₂ (var 1) (var 0)))
        (hdv.eqTrans (reciprocal_congr hdd))).eqTrans (multiply_commutative _ _)
      exact rationalEq_trans hm1 (rationalEq_of_eq heq)
    have hintCell : Δ ⊢[PRAAx] integral p₂ (cell (matMul U₂ Dinv₂ k₂ r₂ r₂) (var 1) (var 0)) := by
      refine .orE (lt_or_le (var 0) (minNat r₂ m₂)) ?_ ?_
      · let Δlt := lt (var 0) (minNat r₂ m₂) :: Δ
        have hjM : Δlt ⊢[PRAAx] lt (var 0) m₂ :=
          lt_of_lt_of_le Prf.hyp0 (minNat_le_right r₂ m₂)
        have hSdiag : Δlt ⊢[PRAAx] integral p₂ (cell S₂ (var 0) (var 0)) :=
          integralRect_at hS₂Int.wk Prf.hyp0.wk hjM
        have hkExp : Δlt ⊢[PRAAx] kerExp p₂ A₂ r₂ m₂ e₂ (var 0) ≐
            PTm.monus e₂ (truncExp p₂ e₂ (cell S₂ (var 0) (var 0))) :=
          condVal_one (isLt_of_lt Prf.hyp0)
        have hOff : Δlt ⊢[PRAAx] .all (lt (var 0) (Syn.shift r₂) ⟶ neg (var 0 ≐ Syn.shift (var 0)) ⟶
            rationalEq (cell (Syn.shift S₂) (var 0) (Syn.shift (var 0))) scalarZero) := by
          refine .allI (.impI (.impI ?_))
          let p₃ := Syn.shift p₂; let A₃ := Syn.shift A₂; let r₃ := Syn.shift r₂; let m₃ := Syn.shift m₂
          let S₃ := smithS p₃ A₃ r₃ m₃
          let Δoff := neg (var 0 ≐ var 1) :: lt (var 0) r₃ :: Δlt.map Fm.shift
          have hp₃ : Δoff ⊢[PRAAx] prime p₃ := by
            simpa only [Δoff, p₃, Fm.shift, subst_prime, Syn.shift] using hp₂.wk.shift.wk.wk
          have hA₃ : Δoff ⊢[PRAAx] integralRect p₃ A₃ r₃ m₃ := by
            simpa only [Δoff, p₃, A₃, r₃, m₃, Fm.shift, subst_integralRect, Syn.shift] using
              hA₂.wk.shift.wk.wk
          have hjM₃ : Δoff ⊢[PRAAx] lt (var 1) m₃ := by
            simpa only [Δoff, m₃, Fm.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one,
              Syn.shift] using hjM.shift.wk.wk
          simpa only [Δoff, S₃, S₂, p₃, p₂, A₃, A₂, r₃, r₂, m₃, m₂, Syn.shift, subst_smithS,
            Syn.subst_var, Fin.succ_zero_eq_one] using
            local_smith_off_diag_zero p₃ A₃ r₃ m₃ (var 0) (var 1) hp₃ hA₃ Prf.hyp1 hjM₃ Prf.hyp0
        have hUScell : Δlt ⊢[PRAAx] rationalEq (cell (matMul U₂ S₂ k₂ r₂ m₂) (var 1) (var 0))
            (multiply (cell U₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0))) :=
          matMul_rectDiag_right U₂ S₂ k₂ r₂ m₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk hjM hOff
        have hMulAt : Δlt ⊢[PRAAx] atLeast p₂ (ZT.ofNat e₂)
            (multiply (cell U₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0))) :=
          atLeast_of_rationalEq hp₂.wk (rationalEq_symm hUScell)
            (peDivRect_at hp₂.wk hUS₂Div.wk Prf.hyp1.wk hjM)
        let c := PTm.monus e₂ (truncExp p₂ e₂ (cell S₂ (var 0) (var 0)))
        have hAtU : Δlt ⊢[PRAAx] atLeast p₂ (ZT.ofNat c) (cell U₂ (var 1) (var 0)) := by
          refine .orE (lt_or_eq_of_le (zero_le (zabs (numeratorOf (cell S₂ (var 0) (var 0)))))) ?_ ?_
          · let Δnz := nonzero (cell S₂ (var 0) (var 0)) :: Δlt
            have hnvS := natVal_eq_value p₂ (cell S₂ (var 0) (var 0)) hp₂.wk.wk hSdiag.wk Prf.hyp0
            refine .orE (lt_or_le (natVal p₂ (cell S₂ (var 0) (var 0))) e₂) ?_ ?_
            · let Δv := lt (natVal p₂ (cell S₂ (var 0) (var 0))) e₂ :: Δnz
              have htr : Δv ⊢[PRAAx] truncExp p₂ e₂ (cell S₂ (var 0) (var 0)) ≐
                  natVal p₂ (cell S₂ (var 0) (var 0)) :=
                (truncExp_of_nonzero Prf.hyp0.wk).eqTrans (minNat_of_lt Prf.hyp0)
              have hcSum : Δv ⊢[PRAAx] c + natVal p₂ (cell S₂ (var 0) (var 0)) ≐ e₂ :=
                (congrAdd (congrMonus (.eqRefl e₂) htr) (.eqRefl _)).eqTrans
                  ((add_comm _ _).eqTrans (eq_add_of_le (le_of_lt Prf.hyp0)).eqSymm)
              refine .impI ?_
              let Δu := nonzero (cell U₂ (var 1) (var 0)) :: Δv
              have hvm : Δu ⊢[PRAAx] _ := value_multiply p₂ (cell U₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0))
                hp₂.wk.wk.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
              have hLeE : Δu ⊢[PRAAx] zle (ZT.ofNat e₂)
                  (value p₂ (multiply (cell U₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0)))) :=
                Prf.impE hMulAt.wk.wk.wk hvm.andE₁
              have hnvSu : Δu ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0))))
                  (value p₂ (cell S₂ (var 0) (var 0))) := hnvS.wk.wk
              have hR : Δu ⊢[PRAAx] ZT.eq
                  (value p₂ (multiply (cell U₂ (var 1) (var 0)) (cell S₂ (var 0) (var 0))))
                  (value p₂ (cell U₂ (var 1) (var 0)) + ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0)))) :=
                ZT.derive (by
                  have e1 := ZT.toZ_eq hvm.andE₂
                  have e2 := ZT.toZ_eq hnvSu
                  simp only [ZT.toZ_add] at e1 ⊢
                  rw [e1, ← e2])
              have hcSumU : Δu ⊢[PRAAx] c + natVal p₂ (cell S₂ (var 0) (var 0)) ≐ e₂ := hcSum.wk
              have hL : Δu ⊢[PRAAx] ZT.eq (ZT.ofNat e₂)
                  (ZT.ofNat c + ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0)))) :=
                ZT.derive (by
                  have eSum := natEq hcSumU
                  simp only [ZT.toZ_add, ZT.toZ_ofNat]
                  rw [← eSum, Q.mk_add, map_add])
              have hAddLe := zle_congr hL hR hLeE
              have hNegV : Δu ⊢[PRAAx] zle (ZT.ofNat c) (value p₂ (cell U₂ (var 1) (var 0))) := by
                have hAdd := zle_add hAddLe (zle_refl (-ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0)))))
                have hL' : Δu ⊢[PRAAx] ZT.eq
                    ((ZT.ofNat c + ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0)))) +
                      (-ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0))))) (ZT.ofNat c) := ZT.derive (by
                  simp only [ZT.toZ_add, ZT.toZ_neg]; ring)
                have hR' : Δu ⊢[PRAAx] ZT.eq
                    ((value p₂ (cell U₂ (var 1) (var 0)) + ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0)))) +
                      (-ZT.ofNat (natVal p₂ (cell S₂ (var 0) (var 0)))))
                    (value p₂ (cell U₂ (var 1) (var 0))) := ZT.derive (by
                  simp only [ZT.toZ_add, ZT.toZ_neg]; ring)
                exact zle_congr hL' hR' hAdd
              exact hNegV
            · let Δge := le e₂ (natVal p₂ (cell S₂ (var 0) (var 0))) :: Δnz
              have htr : Δge ⊢[PRAAx] truncExp p₂ e₂ (cell S₂ (var 0) (var 0)) ≐ e₂ :=
                (truncExp_of_nonzero Prf.hyp0.wk).eqTrans (minNat_of_le_right Prf.hyp0)
              have hc0 : Δge ⊢[PRAAx] c ≐ zero :=
                (congrMonus (.eqRefl e₂) htr).eqTrans (monus_self e₂)
              have h0 : Δge ⊢[PRAAx] _ := atLeast_zero_of_integral hp₂.wk.wk.wk hintUij.wk.wk.wk
              exact atLeast_mono (zle_congr (ZT.derive (by
                  simp only [ZT.toZ_ofNat]; exact (natEq hc0).symm))
                (zt_eq_refl _) (zle_refl _)) h0
          · let Δz := (zero ≐ zabs (numeratorOf (cell S₂ (var 0) (var 0)))) :: Δlt
            have hz0 : Δz ⊢[PRAAx] rationalEq (cell S₂ (var 0) (var 0)) scalarZero :=
              rationalEq_zero_of_zabs_eq_zero Prf.hyp0.eqSymm
            have htr : Δz ⊢[PRAAx] truncExp p₂ e₂ (cell S₂ (var 0) (var 0)) ≐ e₂ := truncExp_of_zero hz0
            have hc0 : Δz ⊢[PRAAx] c ≐ zero :=
              (congrMonus (.eqRefl e₂) htr).eqTrans (monus_self e₂)
            have h0 : Δz ⊢[PRAAx] _ := atLeast_zero_of_integral hp₂.wk.wk hintUij.wk.wk
            exact atLeast_mono (zle_congr (ZT.derive (by
                simp only [ZT.toZ_ofNat]; exact (natEq hc0).symm))
              (zt_eq_refl _) (zle_refl _)) h0
        have hintMul := integral_mul_pInvPow_of_atLeast p₂ c (cell U₂ (var 1) (var 0)) hp₂.wk hAtU
        have hintMulK : Δlt ⊢[PRAAx] integral p₂
            (multiply (pInvPow p₂ (kerExp p₂ A₂ r₂ m₂ e₂ (var 0))) (cell U₂ (var 1) (var 0))) := by
          ipra_eqSubsts (integral (var 0) (multiply (pInvPow (var 0) (var 1)) (var 2)) : Fm PTm 3)
            with [.eqRefl p₂, hkExp.eqSymm, .eqRefl (cell U₂ (var 1) (var 0))] from hintMul
            using [subst_integral, subst_multiply, subst_pInvPow]
        exact integral_of_rationalEq hp₂.wk hWF.wk hCellMul.wk hintMulK
      · let Δge := le (minNat r₂ m₂) (var 0) :: Δ
        have hk0 : Δge ⊢[PRAAx] kerExp p₂ A₂ r₂ m₂ e₂ (var 0) ≐ zero := condVal_zero (isLt_of_le Prf.hyp0)
        have h0 : Δge ⊢[PRAAx] _ := integral_mul_pInvPow_of_atLeast p₂ zero (cell U₂ (var 1) (var 0)) hp₂.wk
          (atLeast_zero_of_integral hp₂.wk hintUij.wk)
        have hMulK : Δge ⊢[PRAAx] integral p₂
            (multiply (pInvPow p₂ (kerExp p₂ A₂ r₂ m₂ e₂ (var 0))) (cell U₂ (var 1) (var 0))) := by
          ipra_eqSubsts (integral (var 0) (multiply (pInvPow (var 0) (var 1)) (var 2)) : Fm PTm 3)
            with [.eqRefl p₂, hk0.eqSymm, .eqRefl (cell U₂ (var 1) (var 0))] from h0
            using [subst_integral, subst_multiply, subst_pInvPow]
        exact integral_of_rationalEq hp₂.wk hWF.wk hCellMul.wk hMulK
    simpa only [Δ, p₂, U₂, Dinv₂, Dinv, D₂, D, A₂, A, k₂, r₂, m₂, e₂, Syn.shift, subst_matMul,
      subst_diagInvMat, subst_kerDiagMat] using hintCell
  exact integralRect_congr_matEq p _ (matMul U Dinv k r r) k r hp (wellFormedRect_matMul _ _ k r r)
    hCKinvEq hUDInt

theorem isModLattice_kerLattice (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] isModLattice p (kerLattice p B Φ r m e) r e := by
  let K := kerLattice p B Φ r m e
  have hKInt := kerLattice_integral p B Φ r m e hp hB.andE₁ hΦ
  have hKNz := (kerLattice_det_val p B Φ r m e hp hB.andE₁ hB.andE₂.andE₁ hΦ).andE₁
  let P := scaleMat (pPow p e) (identityMat r) r r
  have hPInt : Γ ⊢[PRAAx] integralRect p P r r :=
    integralRect_scaleMat p (pPow p e) (identityMat r) r r hp (pPow_props p e hp).andE₁
      (integralRect_identityMat p r hp)
  have hAnn : Γ ⊢[PRAAx] peDivRect p e (matMul P Φ r r m) r m := by
    have heq : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right (pPow p e) (identityMat r) Φ r r m)
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_left Φ r m))
    exact peDivRect_congr_matEq hp heq (peDivRect_scale_pPow hp hΦ)
  have hPK : Γ ⊢[PRAAx] integralRect p (matMul P (localSmithInv p K r) r r r) r r :=
    kerLattice_universal p B Φ P r r m e hp hB hΦ hPInt
      (subModLattice_of_scale_id hp hB) hAnn
  have heq : Γ ⊢[PRAAx] matEq (scaleMat (pPow p e) (localSmithInv p K r) r r)
      (matMul P (localSmithInv p K r) r r r) r r :=
    matEq_symm (matEq_trans (scaleMat_mul_right (pPow p e) (identityMat r) (localSmithInv p K r) r r r)
      (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_left (localSmithInv p K r) r r)))
  exact .andI hKInt (.andI hKNz
    (integralRect_congr_matEq p _ _ r r hp (wellFormedRect_scaleMat _ _ r r) heq hPK))

theorem kerLattice_mono (p B₁ B₂ Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r e) (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p B₁ B₂ r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] subModLattice p (kerLattice p B₁ Φ r m e) (kerLattice p B₂ Φ r m e) r := by
  let K₁ := kerLattice p B₁ Φ r m e
  have hK₁Int := kerLattice_integral p B₁ Φ r m e hp hB₁.andE₁ hΦ
  have hK₁B₂ := subModLattice_trans hp hB₁.andE₁ hB₁.andE₂.andE₁
    (subModLattice_kerLattice p B₁ Φ r m e hp hB₁.andE₁ hB₁.andE₂.andE₁ hΦ) hsub
  have hAnn := kerLattice_annihilates p B₁ Φ r m e hp hB₁.andE₁ hΦ
  exact kerLattice_universal p B₂ Φ K₁ r r m e hp hB₂ hΦ hK₁Int hK₁B₂ hAnn

private def useRowBit (p A r m e j : PTm n) : PTm n :=
  isLt j (minNat r m) * isLt zero (zabs (numeratorOf (cell (smithS p A r m) j j))) *
    isLt (natVal p (cell (smithS p A r m) j j)) e

ipra_subst useRowBit [PTm.subst_mul, subst_isLt, subst_minNat, ConciseIPRA.PTm.subst_zero,
  subst_zabs, subst_numeratorOf, subst_cell, subst_smithS, subst_natVal]

private def w1Body : PTm 2 :=
  let param := var 1
  let p := fstT param; let A := fstT (sndT param); let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param))); let e := sndT (sndT (sndT (sndT param)))
  let s := cell (smithS p A r m) (var 0) (var 0)
  condVal (useRowBit p A r m e (var 0)) (multiply (pPow p (natVal p s)) (reciprocal s)) scalarZero

private def w2Body : PTm 2 :=
  let param := var 1
  let p := fstT param; let A := fstT (sndT param); let r := fstT (sndT (sndT param))
  let m := fstT (sndT (sndT (sndT param))); let e := sndT (sndT (sndT (sndT param)))
  condVal (useRowBit p A r m e (var 0)) scalarZero scalarOne

private def w1Vec (p A r m e : PTm n) : PTm n := sequence w1Body m (expParam p A r m e)
private def w2Vec (p A r m e : PTm n) : PTm n := sequence w2Body m (expParam p A r m e)

ipra_subst w1Vec [subst_sequence, subst_expParam]
ipra_subst w2Vec [subst_sequence, subst_expParam]

private theorem w1Vec_at (p A r m e j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    let s := cell (smithS p A r m) j j
    Γ ⊢[PRAAx] entry (w1Vec p A r m e) j ≐
      condVal (useRowBit p A r m e j) (multiply (pPow p (natVal p s)) (reciprocal s)) scalarZero := by
  intro s
  have hdec := sequence_decode (x := expParam p A r m e) w1Body hj
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [w1Body, inst2, subst_condVal, subst_useRowBit, subst_multiply, subst_pPow,
    subst_natVal, subst_cell, subst_smithS, subst_reciprocal, subst_scalarZero, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hdec
  refine hdec.eqTrans ?_
  ipra_congr (condVal (useRowBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
    (multiply (pPow (var 0) (natVal (var 0) (cell (smithS (var 0) (var 1) (var 2) (var 3)) (var 5) (var 5))))
      (reciprocal (cell (smithS (var 0) (var 1) (var 2) (var 3)) (var 5) (var 5)))) scalarZero : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl j]
    using [subst_condVal, subst_useRowBit, subst_multiply, subst_pPow, subst_natVal, subst_cell,
      subst_smithS, subst_reciprocal, subst_scalarZero]

private theorem w2Vec_at (p A r m e j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (w2Vec p A r m e) j ≐
      condVal (useRowBit p A r m e j) scalarZero scalarOne := by
  have hdec := sequence_decode (x := expParam p A r m e) w2Body hj
  have u := expParam_unpack (Γ := Γ) p A r m e
  simp only [w2Body, inst2, subst_condVal, subst_useRowBit, subst_scalarZero, subst_scalarOne,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] at hdec
  refine hdec.eqTrans ?_
  ipra_congr (condVal (useRowBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) scalarZero scalarOne : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, u.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂, .eqRefl j]
    using [subst_condVal, subst_useRowBit, subst_scalarZero, subst_scalarOne]

private theorem useRowBit_one {p A r m e j : PTm n}
    (hMin : Γ ⊢[PRAAx] lt j (minNat r m))
    (hNz : Γ ⊢[PRAAx] nonzero (cell (smithS p A r m) j j))
    (hLt : Γ ⊢[PRAAx] lt (natVal p (cell (smithS p A r m) j j)) e) :
    Γ ⊢[PRAAx] useRowBit p A r m e j ≐ one :=
  (congrMul (congrMul (isLt_of_lt hMin) (isLt_of_lt hNz)) (isLt_of_lt hLt)).eqTrans
    ((congrMul (one_mul one) (.eqRefl one)).eqTrans (one_mul one))

private theorem useRowBit_zero_of_le_minNat {p A r m e j : PTm n}
    (h : Γ ⊢[PRAAx] le (minNat r m) j) :
    Γ ⊢[PRAAx] useRowBit p A r m e j ≐ zero :=
  (congrMul (congrMul (isLt_of_le h) (.eqRefl _)) (.eqRefl _)).eqTrans
    ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))

private theorem useRowBit_zero_of_num_zero {p A r m e j : PTm n}
    (h : Γ ⊢[PRAAx] zabs (numeratorOf (cell (smithS p A r m) j j)) ≐ zero) :
    Γ ⊢[PRAAx] useRowBit p A r m e j ≐ zero :=
  (congrMul (congrMul (.eqRefl _) (isLt_of_le (le_of_eq_ipra h))) (.eqRefl _)).eqTrans
    ((congrMul (mul_zero _) (.eqRefl _)).eqTrans (zero_mul _))

private theorem useRowBit_zero_of_le_val {p A r m e j : PTm n}
    (h : Γ ⊢[PRAAx] le e (natVal p (cell (smithS p A r m) j j))) :
    Γ ⊢[PRAAx] useRowBit p A r m e j ≐ zero :=
  (congrMul (.eqRefl _) (isLt_of_le h)).eqTrans (mul_zero _)

private theorem rationalEq_add_zero_left (a : PTm n) : Γ ⊢[PRAAx] rationalEq (add scalarZero a) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_left a)) (rationalEq_recode a)

private theorem rationalEq_add_zero_right (a : PTm n) : Γ ⊢[PRAAx] rationalEq (add a scalarZero) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a)

private theorem imDiag_SD_integral (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A r m) :
    Γ ⊢[PRAAx] integralRect p (matMul (smithS p A r m) (diagInvMat (imDiagMat p A r m e) m) r m m) r m := by
  let S := smithS p A r m
  let D := imDiagMat p A r m e
  let Dinv := diagInvMat D m
  have hSInt := local_smith_integral p A r m hp hA
  refine integralRect_intro p (matMul S Dinv r m m) r m ?_
  let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
  let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
  let e₂ := Syn.shift (Syn.shift e); let S₂ := smithS p₂ A₂ r₂ m₂
  let D₂ := imDiagMat p₂ A₂ r₂ m₂ e₂; let Dinv₂ := diagInvMat D₂ m₂
  let Δ := lt (var 0) m₂ :: lt (var 1) r₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ r₂ m₂ := by
    simpa only [Δ, p₂, A₂, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hS₂Int : Δ ⊢[PRAAx] integralRect p₂ S₂ r₂ m₂ := by
    simpa only [Δ, p₂, S₂, S, A₂, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, subst_smithS, Syn.shift] using hSInt.shift.shift.wk.wk
  have hWF : Δ ⊢[PRAAx] _ := wellFormedRect_at (wellFormedRect_matMul S₂ Dinv₂ r₂ m₂ m₂) Prf.hyp1 Prf.hyp0
  have hCell : Δ ⊢[PRAAx] rationalEq (cell (matMul S₂ Dinv₂ r₂ m₂ m₂) (var 1) (var 0))
      (multiply (pInvPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0))) (cell S₂ (var 1) (var 0))) := by
    have hm1 : Δ ⊢[PRAAx] rationalEq (cell (matMul S₂ Dinv₂ r₂ m₂ m₂) (var 1) (var 0))
        (multiply (cell S₂ (var 1) (var 0)) (entry (diagInvVec D₂ m₂) (var 0))) :=
      matMul_diag_right S₂ (diagInvVec D₂ m₂) r₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hdv : Δ ⊢[PRAAx] entry (diagInvVec D₂ m₂) (var 0) ≐ reciprocal (cell D₂ (var 0) (var 0)) :=
      diagInvVec_at D₂ m₂ (var 0) Prf.hyp0
    have hdd1 : Δ ⊢[PRAAx] cell D₂ (var 0) (var 0) ≐ entry (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 0) :=
      diagMat_diag m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 0) (var 0) Prf.hyp0 Prf.hyp0 (.eqRefl (var 0))
    have hdd : Δ ⊢[PRAAx] cell D₂ (var 0) (var 0) ≐ pPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0)) :=
      hdd1.eqTrans (imDiagVec_at p₂ A₂ r₂ m₂ e₂ (var 0) Prf.hyp0)
    exact rationalEq_trans hm1 (rationalEq_of_eq
      ((multiply_congr (.eqRefl (cell S₂ (var 1) (var 0)))
        (hdv.eqTrans (reciprocal_congr hdd))).eqTrans (multiply_commutative _ _)))
  have hintCell : Δ ⊢[PRAAx] integral p₂ (cell (matMul S₂ Dinv₂ r₂ m₂ m₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · let Δe := (var 1 ≐ var 0) :: Δ
      have hjMin : Δe ⊢[PRAAx] lt (var 0) (minNat r₂ m₂) :=
        lt_minNat_of_lt_lt (lt_congr Prf.hyp0 (.eqRefl r₂) Prf.hyp1.wk) Prf.hyp0.wk
      have himVal : Δe ⊢[PRAAx] imExp p₂ A₂ r₂ m₂ e₂ (var 0) ≐
          truncExp p₂ e₂ (cell S₂ (var 1) (var 0)) :=
        (condVal_one (isLt_of_lt hjMin)).eqTrans
          (by
            ipra_congr (truncExp (var 0) (var 1) (cell (var 2) (var 3) (var 4)) : PTm 5)
              with [.eqRefl p₂, .eqRefl e₂, .eqRefl S₂, Prf.hyp0.eqSymm, .eqRefl (var 0)]
              using [subst_truncExp, subst_cell])
      have hSceInt : Δe ⊢[PRAAx] integral p₂ (cell S₂ (var 1) (var 0)) :=
        integralRect_at hS₂Int.wk Prf.hyp1.wk Prf.hyp0.wk
      have hintMul := integral_mul_pInvPow_of_atLeast p₂ (truncExp p₂ e₂ (cell S₂ (var 1) (var 0)))
        (cell S₂ (var 1) (var 0)) hp₂.wk (truncExp_atLeast_x hp₂.wk hSceInt)
      have hintMulI : Δe ⊢[PRAAx] integral p₂
          (multiply (pInvPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0))) (cell S₂ (var 1) (var 0))) := by
        ipra_eqSubsts (integral (var 0) (multiply (pInvPow (var 0) (var 1)) (var 2)) : Fm PTm 3)
          with [.eqRefl p₂, himVal.eqSymm, .eqRefl (cell S₂ (var 1) (var 0))] from hintMul
          using [subst_integral, subst_multiply, subst_pInvPow]
      exact integral_of_rationalEq hp₂.wk hWF.wk hCell.wk hintMulI
    · let Δn := neg (var 1 ≐ var 0) :: Δ
      have hoff : Δn ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero :=
        local_smith_off_diag_zero p₂ A₂ r₂ m₂ (var 1) (var 0) hp₂.wk hA₂.wk
          Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      exact integral_zero_rationalEq hp₂.wk hWF.wk
        (rationalEq_trans hCell.wk (rationalEq_of_multiply_zero_right hoff))
  simpa only [Δ, S₂, S, Dinv₂, Dinv, D₂, D, p₂, A₂, r₂, m₂, e₂, Syn.shift, subst_matMul,
    subst_smithS, subst_diagInvMat, subst_imDiagMat] using hintCell

private theorem imDiag_PeD_integral (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (pPow p e) (diagInvMat (imDiagMat p A r m e) m) m m) m m := by
  let D := imDiagMat p A r m e
  let Dinv := diagInvMat D m
  refine integralRect_intro p (scaleMat (pPow p e) Dinv m m) m m ?_
  let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
  let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
  let e₂ := Syn.shift (Syn.shift e); let D₂ := imDiagMat p₂ A₂ r₂ m₂ e₂
  let Dinv₂ := diagInvMat D₂ m₂
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hWF : Δ ⊢[PRAAx] RationalNormalForm.wellFormed
      (cell (scaleMat (pPow p₂ e₂) Dinv₂ m₂ m₂) (var 1) (var 0)) :=
    wellFormedRect_at (wellFormedRect_scaleMat (pPow p₂ e₂) Dinv₂ m₂ m₂) Prf.hyp1 Prf.hyp0
  have hsc : Δ ⊢[PRAAx] cell (scaleMat (pPow p₂ e₂) Dinv₂ m₂ m₂) (var 1) (var 0) ≐
      multiply (pPow p₂ e₂) (cell Dinv₂ (var 1) (var 0)) :=
    scaleMat_at (pPow p₂ e₂) Dinv₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hintCell : Δ ⊢[PRAAx] integral p₂ (cell (scaleMat (pPow p₂ e₂) Dinv₂ m₂ m₂) (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · let Δe := (var 1 ≐ var 0) :: Δ
      have hdi : Δe ⊢[PRAAx] cell Dinv₂ (var 1) (var 0) ≐
          pInvPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0)) := by
        have d1 : Δe ⊢[PRAAx] cell (diagMat m₂ (diagInvVec D₂ m₂)) (var 1) (var 0) ≐
            entry (diagInvVec D₂ m₂) (var 1) :=
          diagMat_diag m₂ (diagInvVec D₂ m₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        have d2 : Δe ⊢[PRAAx] entry (diagInvVec D₂ m₂) (var 1) ≐
            reciprocal (cell D₂ (var 1) (var 1)) :=
          diagInvVec_at D₂ m₂ (var 1) Prf.hyp1.wk
        have d3 : Δe ⊢[PRAAx] cell D₂ (var 1) (var 1) ≐
            pPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0)) := by
          have hc1 : Δe ⊢[PRAAx] cell (diagMat m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂)) (var 1) (var 1) ≐
              entry (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) :=
            diagMat_diag m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) (var 1) Prf.hyp1.wk Prf.hyp1.wk (.eqRefl _)
          have hc2 : Δe ⊢[PRAAx] _ := (imDiagVec_at p₂ A₂ r₂ m₂ e₂ (var 1) Prf.hyp1.wk).eqTrans
            (by
              ipra_congr (pPow (var 0) (imExp (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
                with [.eqRefl p₂, .eqRefl A₂, .eqRefl r₂, .eqRefl m₂, .eqRefl e₂, Prf.hyp0]
                using [subst_pPow, subst_imExp])
          exact hc1.eqTrans hc2
        exact (d1.eqTrans d2).eqTrans (reciprocal_congr d3)
      have hEqMul : Δe ⊢[PRAAx] cell (scaleMat (pPow p₂ e₂) Dinv₂ m₂ m₂) (var 1) (var 0) ≐
          multiply (pInvPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0))) (pPow p₂ e₂) :=
        hsc.wk.eqTrans ((multiply_congr (.eqRefl _) hdi).eqTrans (multiply_commutative _ _))
      have hAtE' : Δe ⊢[PRAAx] atLeast p₂ (ZT.ofNat (imExp p₂ A₂ r₂ m₂ e₂ (var 0))) (pPow p₂ e₂) := by
        refine .impI ?_
        exact zle_congr (zt_eq_refl _) (zt_eq_symm (pPow_props p₂ e₂ hp₂.wk.wk).andE₂.andE₂)
          (zle_ofNat_le (imExp_le p₂ A₂ r₂ m₂ e₂ (var 0)))
      have hintP := integral_mul_pInvPow_of_atLeast p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 0))
        (pPow p₂ e₂) hp₂.wk hAtE'
      exact integral_congr (.eqRefl p₂) hEqMul.eqSymm hintP
    · let Δn := neg (var 1 ≐ var 0) :: Δ
      have hdi0 : Δn ⊢[PRAAx] cell Dinv₂ (var 1) (var 0) ≐ scalarZero :=
        diagMat_off m₂ (diagInvVec D₂ m₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have heq0 : Δn ⊢[PRAAx] rationalEq (cell (scaleMat (pPow p₂ e₂) Dinv₂ m₂ m₂) (var 1) (var 0))
          scalarZero :=
        rationalEq_of_eq (hsc.wk.eqTrans ((multiply_congr (.eqRefl _) hdi0).eqTrans (multiply_zero_right _)))
      exact integral_zero_rationalEq hp₂.wk hWF.wk heq0
  simpa only [Δ, p₂, e₂, A₂, r₂, Dinv₂, Dinv, D₂, D, m₂, Syn.shift, subst_scaleMat, subst_pPow,
    subst_diagInvMat, subst_imDiagMat] using hintCell

private theorem imLattice_det_val_ge_imDiag (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] zle
      (value p (determinant (matMul (imDiagMat p (matMul B Φ r r m) r m e)
        (smithRinv p (matMul B Φ r r m) r m) m m m) m))
      (value p (determinant (imLattice p B Φ r m e) m)) := by
  let A := matMul B Φ r r m
  let P0 := scaleMat (pPow p e) (identityMat m) m m
  let V := vcatMat A P0 r m m
  let L_im := imLattice p B Φ r m e
  let S := smithS p A r m
  let L := smithL p A r m
  let Linv := smithLinv p A r m
  let R := smithR p A r m
  let Rinv := smithRinv p A r m
  let D := imDiagMat p A r m e
  let Dinv := diagInvMat D m
  let T := matMul D Rinv m m m
  have hA := integralRect_matMul p B Φ r r m hp hB hΦ
  have hUniL := local_smith_unimodular_left p A r m hp hA
  have hUniR := local_smith_unimodular_right p A r m hp hA
  have hUniRsym := unimodular_symm p R Rinv m hUniR
  have hDetRinv := unimodular_det_unit p Rinv R m hp hUniRsym
  have hDetD := imDiagMat_det_val p A r m e hp
  have hDetT := det_val_mul_right hp hDetD.andE₁ hDetRinv.andE₁
  have hFac := local_smith_factorization p A r m hp hA
  have hDinv := imDiagMat_inv_pair (Γ := Γ) p A r m e hp
  have hLimNz := (isModLattice_imLattice p B Φ r m e hp hB hΦ).andE₂.andE₁
  let SD := matMul S Dinv r m m
  let U1 := matMul Linv SD r r m
  let PeD := scaleMat (pPow p e) Dinv m m
  let U2 := matMul R PeD m m m
  have hSDInt : Γ ⊢[PRAAx] integralRect p SD r m := imDiag_SD_integral p A r m e hp hA
  have hPeDInt : Γ ⊢[PRAAx] integralRect p PeD m m := imDiag_PeD_integral p A r m e hp
  have hU1Int : Γ ⊢[PRAAx] integralRect p U1 r m :=
    integralRect_matMul p Linv SD r r m hp hUniL.andE₂.andE₁ hSDInt
  have hU2Int : Γ ⊢[PRAAx] integralRect p U2 m m :=
    integralRect_matMul p R PeD m m m hp hUniR.andE₁ hPeDInt
  let U := vcatMat U1 U2 r m m
  have hUInt : Γ ⊢[PRAAx] integralRect p U (r + m) m := integralRect_vcatMat p U1 U2 r m m hU1Int hU2Int
  have hU1T : Γ ⊢[PRAAx] matEq (matMul U1 T r m m) A r m := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc Linv SD T r r m m
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv r r m (matMul_assoc S Dinv T r m m m)
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv r r m (matMul_congr_right S r m m
      (matEq_trans (matEq_symm (matMul_assoc Dinv D Rinv m m m m))
        (matEq_trans (matMul_congr_left Rinv m m m hDinv.andE₂) (matMul_id_left Rinv m m))))
    have q5 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv r r m (matMul_congr_left Rinv r m m hFac)
    have q6 : Γ ⊢[PRAAx] _ := matMul_congr_right Linv r r m
      (matEq_trans (matMul_assoc (matMul L A r r m) R Rinv r m m m)
        (matEq_trans (matMul_congr_right (matMul L A r r m) r m m hUniR.andE₂.andE₂.andE₁)
          (matMul_id_right (matMul L A r r m) r m)))
    have q7 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Linv L A r r r m)
    have q8 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left A r r m hUniL.andE₂.andE₂.andE₂)
      (matMul_id_left A r m)
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans q5 (matEq_trans q6 (matEq_trans q7 q8)))))
  have hU2T : Γ ⊢[PRAAx] matEq (matMul U2 T m m m) P0 m m := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc R PeD T m m m m
    have q2 : Γ ⊢[PRAAx] _ := scaleMat_mul_right (pPow p e) Dinv T m m m
    have q3 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
      (matEq_trans (matEq_symm (matMul_assoc Dinv D Rinv m m m m))
        (matEq_trans (matMul_congr_left Rinv m m m hDinv.andE₂) (matMul_id_left Rinv m m)))
    have q4 : Γ ⊢[PRAAx] _ := matEq_trans q2 q3
    have q5 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right R m m m q4)
      (matEq_trans (scaleMat_mul_left (pPow p e) R Rinv m m m)
        (scaleMat_congr_matEq (rationalEq_refl (pPow p e)) hUniR.andE₂.andE₂.andE₁))
    exact matEq_trans q1 q5
  have hVfac : Γ ⊢[PRAAx] matEq V (matMul U T (r + m) m m) (r + m) m :=
    matEq_trans (matEq_vcatMat (matEq_symm hU1T) (matEq_symm hU2T))
      (matEq_symm (matMul_vcat_left U1 U2 T r m m m))
  let K := rowBasisCoord p V (r + m) m
  let Qm := matMul K U m (r + m) m
  have hKInt := rowBasisCoord_integral p V (r + m) m hp (ipra_le_add_left m r)
  have hQmInt : Γ ⊢[PRAAx] integralRect p Qm m m := integralRect_matMul p K U m (r + m) m hp hKInt hUInt
  have hLfac : Γ ⊢[PRAAx] matEq L_im (matMul Qm T m m m) m m :=
    matEq_trans (matMul_congr_right K m (r + m) m hVfac)
      (matEq_symm (matMul_assoc K U T m (r + m) m m))
  have hSplit := det_val_split_mul hp hLfac hLimNz
  have hQmNN : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (determinant Qm m)) :=
    RationalDeterminantPrimeFloor.integral_nonnegative p Qm m hp (integralMatrix_of_integralRect hQmInt)
  have hL0 : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + value p (determinant T m)) (value p (determinant T m)) :=
    ZT.derive (by rw [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.zero_add])
  exact zle_congr hL0 (zt_eq_symm hSplit.andE₂.andE₂) (zle_add hQmNN (zle_refl _))

private theorem imDiag_w1_integral (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hSInt : Γ ⊢[PRAAx] integralRect p (smithS p A r m) r m) :
    Γ ⊢[PRAAx] integralRect p (diagMat m (w1Vec p A r m e)) m m := by
  let S := smithS p A r m
  refine integralRect_diagMat p m (w1Vec p A r m e) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e; let S₁ := smithS p₁ A₁ r₁ m₁
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hS₁Int : Δ ⊢[PRAAx] integralRect p₁ S₁ r₁ m₁ := by
    simpa only [Δ, p₁, S₁, S, A₁, r₁, m₁, Fm.shift, subst_integralRect, subst_smithS,
      Syn.shift] using hSInt.shift.wk
  have hw1 : Δ ⊢[PRAAx] _ := w1Vec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0
  have hintW : Δ ⊢[PRAAx] integral p₁ (entry (w1Vec p₁ A₁ r₁ m₁ e₁) (var 0)) := by
    refine .orE (lt_or_le (var 0) (minNat r₁ m₁)) ?_ ?_
    · let Δm := lt (var 0) (minNat r₁ m₁) :: Δ
      have hjr : Δm ⊢[PRAAx] lt (var 0) r₁ := lt_of_lt_of_le Prf.hyp0 (minNat_le_left r₁ m₁)
      have hSdiag : Δm ⊢[PRAAx] integral p₁ (cell S₁ (var 0) (var 0)) :=
        integralRect_at hS₁Int.wk hjr Prf.hyp0.wk
      refine .orE (lt_or_eq_of_le (zero_le (zabs (numeratorOf (cell S₁ (var 0) (var 0)))))) ?_ ?_
      · let Δnz := nonzero (cell S₁ (var 0) (var 0)) :: Δm
        refine .orE (lt_or_le (natVal p₁ (cell S₁ (var 0) (var 0))) e₁) ?_ ?_
        · let Δlt := lt (natVal p₁ (cell S₁ (var 0) (var 0))) e₁ :: Δnz
          have hbit : Δlt ⊢[PRAAx] _ := useRowBit_one Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
          have heq : Δlt ⊢[PRAAx] _ := hw1.wk.wk.wk.eqTrans (condVal_one hbit)
          let s := cell S₁ (var 0) (var 0)
          let v := natVal p₁ s
          have hpp : Δlt ⊢[PRAAx] _ := pPow_props p₁ v hp₁.wk.wk.wk
          have hnv : Δlt ⊢[PRAAx] _ := natVal_eq_value p₁ s hp₁.wk.wk.wk hSdiag.wk.wk Prf.hyp0.wk
          have hAtV : Δlt ⊢[PRAAx] atLeast p₁ (ZT.ofNat v) (pPow p₁ v) := by
            refine .impI ?_
            exact zle_congr (zt_eq_refl _) (zt_eq_symm hpp.wk.andE₂.andE₂) (zle_refl _)
          have hLeV : Δlt ⊢[PRAAx] zle (value p₁ s) (ZT.ofNat v) :=
            zle_congr hnv (zt_eq_refl _) (zle_refl _)
          have hdiv : Δlt ⊢[PRAAx] integral p₁ (multiply (pPow p₁ v) (reciprocal s)) :=
            integral_divide_of_atLeast hp₁.wk.wk.wk Prf.hyp0.wk hAtV hLeV
          exact integral_congr (.eqRefl p₁) heq.eqSymm hdiv
        · let Δge := le e₁ (natVal p₁ (cell S₁ (var 0) (var 0))) :: Δnz
          have heq : Δge ⊢[PRAAx] _ := hw1.wk.wk.wk.eqTrans (condVal_zero (useRowBit_zero_of_le_val Prf.hyp0))
          exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_zero p₁ hp₁.wk.wk.wk)
      · let Δz := (zero ≐ zabs (numeratorOf (cell S₁ (var 0) (var 0)))) :: Δm
        have heq : Δz ⊢[PRAAx] _ := hw1.wk.wk.eqTrans (condVal_zero (useRowBit_zero_of_num_zero Prf.hyp0.eqSymm))
        exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_zero p₁ hp₁.wk.wk)
    · let Δge := le (minNat r₁ m₁) (var 0) :: Δ
      have heq : Δge ⊢[PRAAx] _ := hw1.wk.eqTrans (condVal_zero (useRowBit_zero_of_le_minNat Prf.hyp0))
      exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_zero p₁ hp₁.wk)
  simpa only [Δ, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_w1Vec] using hintW

private theorem imDiag_w2_integral (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (diagMat m (w2Vec p A r m e)) m m := by
  refine integralRect_diagMat p m (w2Vec p A r m e) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p; let A₁ := Syn.shift A; let r₁ := Syn.shift r
  let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let Δ := lt (var 0) m₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hw2 : Δ ⊢[PRAAx] _ := w2Vec_at p₁ A₁ r₁ m₁ e₁ (var 0) Prf.hyp0
  have hintW : Δ ⊢[PRAAx] integral p₁ (entry (w2Vec p₁ A₁ r₁ m₁ e₁) (var 0)) := by
    refine .orE (lt_or_le (var 0) (minNat r₁ m₁)) ?_ ?_
    · let Δm := lt (var 0) (minNat r₁ m₁) :: Δ
      refine .orE (lt_or_eq_of_le (zero_le (zabs (numeratorOf (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0)))))) ?_ ?_
      · let Δnz := nonzero (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0)) :: Δm
        refine .orE (lt_or_le (natVal p₁ (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0))) e₁) ?_ ?_
        · let Δlt := lt (natVal p₁ (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0))) e₁ :: Δnz
          have heq : Δlt ⊢[PRAAx] _ := hw2.wk.wk.wk.eqTrans (condVal_one (useRowBit_one Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0))
          exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_zero p₁ hp₁.wk.wk.wk)
        · let Δge := le e₁ (natVal p₁ (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0))) :: Δnz
          have heq : Δge ⊢[PRAAx] _ := hw2.wk.wk.wk.eqTrans (condVal_zero (useRowBit_zero_of_le_val Prf.hyp0))
          exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_one p₁ hp₁.wk.wk.wk)
      · let Δz := (zero ≐ zabs (numeratorOf (cell (smithS p₁ A₁ r₁ m₁) (var 0) (var 0)))) :: Δm
        have heq : Δz ⊢[PRAAx] _ := hw2.wk.wk.eqTrans (condVal_zero (useRowBit_zero_of_num_zero Prf.hyp0.eqSymm))
        exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_one p₁ hp₁.wk.wk)
    · let Δge := le (minNat r₁ m₁) (var 0) :: Δ
      have heq : Δge ⊢[PRAAx] _ := hw2.wk.eqTrans (condVal_zero (useRowBit_zero_of_le_minNat Prf.hyp0))
      exact integral_congr (.eqRefl p₁) heq.eqSymm (integral_one p₁ hp₁.wk)
  simpa only [Δ, p₁, A₁, r₁, m₁, e₁, Syn.shift, subst_w2Vec] using hintW

private theorem imDiag_mid_eq (p A r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A r m) :
    Γ ⊢[PRAAx] matEq
      (matAdd
        (matMul (matMul (diagMat m (w1Vec p A r m e)) (subMat (identityMat (r + m)) zero zero m r) m m r)
          (smithS p A r m) m r m)
        (scaleMat (pPow p e) (diagMat m (w2Vec p A r m e)) m m) m m)
      (imDiagMat p A r m e) m m := by
  refine matEq_intro _ _ m m ?_
  let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
  let r₂ := Syn.shift (Syn.shift r); let m₂ := Syn.shift (Syn.shift m)
  let e₂ := Syn.shift (Syn.shift e)
  let S₂ := smithS p₂ A₂ r₂ m₂
  let W1₂ := diagMat m₂ (w1Vec p₂ A₂ r₂ m₂ e₂)
  let W2₂ := diagMat m₂ (w2Vec p₂ A₂ r₂ m₂ e₂)
  let E₂ := subMat (identityMat (r₂ + m₂)) zero zero m₂ r₂
  let D₂ := imDiagMat p₂ A₂ r₂ m₂ e₂
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ r₂ m₂ := by
    simpa only [Δ, p₂, A₂, r₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hAssocCell : Δ ⊢[PRAAx] rationalEq
      (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0))
      (cell (matMul W1₂ (matMul E₂ S₂ m₂ r₂ m₂) m₂ m₂ m₂) (var 1) (var 0)) :=
    matEq_at (matMul_assoc W1₂ E₂ S₂ m₂ m₂ r₂ m₂) Prf.hyp1 Prf.hyp0
  have hW1cell : Δ ⊢[PRAAx] rationalEq
      (cell (matMul W1₂ (matMul E₂ S₂ m₂ r₂ m₂) m₂ m₂ m₂) (var 1) (var 0))
      (multiply (entry (w1Vec p₂ A₂ r₂ m₂ e₂) (var 1))
        (cell (matMul E₂ S₂ m₂ r₂ m₂) (var 1) (var 0))) :=
    matMul_diag_left (w1Vec p₂ A₂ r₂ m₂ e₂) (matMul E₂ S₂ m₂ r₂ m₂) m₂ m₂
      (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hTerm1 := rationalEq_trans hAssocCell hW1cell
  have hTerm2eq : Δ ⊢[PRAAx] cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0) ≐
      multiply (pPow p₂ e₂) (cell W2₂ (var 1) (var 0)) :=
    scaleMat_at (pPow p₂ e₂) W2₂ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hAddCell : Δ ⊢[PRAAx] cell
      (matAdd (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂)
        (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) m₂ m₂) (var 1) (var 0) ≐
      add (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0))
        (cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0)) :=
    matAdd_at _ _ m₂ m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hEntry : Δ ⊢[PRAAx] rationalEq (cell
      (matAdd (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂)
        (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) m₂ m₂) (var 1) (var 0))
      (cell D₂ (var 1) (var 0)) := by
    refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
    · let Δe := (var 1 ≐ var 0) :: Δ
      have hDdiag : Δe ⊢[PRAAx] cell D₂ (var 1) (var 0) ≐
          pPow p₂ (imExp p₂ A₂ r₂ m₂ e₂ (var 1)) := by
        have d1 : Δe ⊢[PRAAx] cell (diagMat m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂)) (var 1) (var 0) ≐
            entry (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) :=
          diagMat_diag m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
        simpa only [D₂, imDiagMat] using d1.eqTrans (imDiagVec_at p₂ A₂ r₂ m₂ e₂ (var 1) Prf.hyp1.wk)
      have hW2diag : Δe ⊢[PRAAx] cell W2₂ (var 1) (var 0) ≐
          condVal (useRowBit p₂ A₂ r₂ m₂ e₂ (var 1)) scalarZero scalarOne :=
        (diagMat_diag m₂ (w2Vec p₂ A₂ r₂ m₂ e₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqTrans
          (w2Vec_at p₂ A₂ r₂ m₂ e₂ (var 1) Prf.hyp1.wk)
      have hw1 : Δe ⊢[PRAAx] entry (w1Vec p₂ A₂ r₂ m₂ e₂) (var 1) ≐
          condVal (useRowBit p₂ A₂ r₂ m₂ e₂ (var 1))
            (multiply (pPow p₂ (natVal p₂ (cell S₂ (var 1) (var 1))))
              (reciprocal (cell S₂ (var 1) (var 1)))) scalarZero :=
        w1Vec_at p₂ A₂ r₂ m₂ e₂ (var 1) Prf.hyp1.wk
      refine .orE (lt_or_le (var 1) r₂) ?_ ?_
      · let Δr := lt (var 1) r₂ :: Δe
        have hjMin : Δr ⊢[PRAAx] lt (var 1) (minNat r₂ m₂) :=
          lt_minNat_of_lt_lt Prf.hyp0 Prf.hyp1.wk.wk
        have hES : Δr ⊢[PRAAx] rationalEq (cell (matMul E₂ S₂ m₂ r₂ m₂) (var 1) (var 0))
            (cell S₂ (var 1) (var 0)) :=
          matMul_subId_left S₂ r₂ m₂ (var 1) (var 0) Prf.hyp0 Prf.hyp1.wk.wk Prf.hyp0.wk.wk
        have hSdiag : Δr ⊢[PRAAx] cell S₂ (var 1) (var 0) ≐ cell S₂ (var 1) (var 1) :=
          cell_congr (.eqRefl S₂) (.eqRefl (var 1)) Prf.hyp0.wk.eqSymm
        have hT1diag : Δr ⊢[PRAAx] rationalEq
            (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0))
            (multiply (entry (w1Vec p₂ A₂ r₂ m₂ e₂) (var 1)) (cell S₂ (var 1) (var 1))) :=
          rationalEq_trans hTerm1.wk.wk
            (rationalEq_multiply_congr (rationalEq_refl _)
              (rationalEq_trans hES (rationalEq_of_eq hSdiag)))
        refine .orE (lt_or_eq_of_le (zero_le (zabs (numeratorOf (cell S₂ (var 1) (var 1)))))) ?_ ?_
        · let Δnz := nonzero (cell S₂ (var 1) (var 1)) :: Δr
          refine .orE (lt_or_le (natVal p₂ (cell S₂ (var 1) (var 1))) e₂) ?_ ?_
          · let Δlt := lt (natVal p₂ (cell S₂ (var 1) (var 1))) e₂ :: Δnz
            have hbit : Δlt ⊢[PRAAx] useRowBit p₂ A₂ r₂ m₂ e₂ (var 1) ≐ one :=
              useRowBit_one hjMin.wk.wk Prf.hyp0.wk Prf.hyp0
            have hT1val : Δlt ⊢[PRAAx] rationalEq
                (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0))
                (pPow p₂ (natVal p₂ (cell S₂ (var 1) (var 1)))) := by
              have hw1One := hw1.wk.wk.wk.eqTrans (condVal_one hbit)
              have hm := (multiply_congr hw1One (.eqRefl _)).eqTrans
                ((multiply_associative _ _ _).eqTrans
                  ((multiply_congr (.eqRefl _) (multiply_reciprocal_left _ Prf.hyp0.wk)).eqTrans
                    (multiply_one_right _)))
              exact rationalEq_trans hT1diag.wk.wk (rationalEq_trans (rationalEq_of_eq hm) (rationalEq_recode _))
            have hT2zero : Δlt ⊢[PRAAx] rationalEq
                (cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0)) scalarZero :=
              rationalEq_of_eq (hTerm2eq.wk.wk.wk.wk.eqTrans
                ((multiply_congr (.eqRefl _) (hW2diag.wk.wk.wk.eqTrans (condVal_one hbit))).eqTrans
                  (multiply_zero_right _)))
            have hImVal : Δlt ⊢[PRAAx] imExp p₂ A₂ r₂ m₂ e₂ (var 1) ≐
                natVal p₂ (cell S₂ (var 1) (var 1)) :=
              (condVal_one (isLt_of_lt hjMin.wk.wk)).eqTrans
                ((truncExp_of_nonzero Prf.hyp0.wk).eqTrans (minNat_of_lt Prf.hyp0))
            have hDv : Δlt ⊢[PRAAx] cell D₂ (var 1) (var 0) ≐
                pPow p₂ (natVal p₂ (cell S₂ (var 1) (var 1))) :=
              hDdiag.wk.wk.wk.eqTrans
                (by
                  ipra_congr (pPow (var 0) (var 1) : PTm 2)
                    with [.eqRefl p₂, hImVal] using [subst_pPow])
            exact rationalEq_trans (rationalEq_of_eq hAddCell.wk.wk.wk.wk)
              (rationalEq_trans (rationalEq_add_congr hT1val hT2zero)
                (rationalEq_trans (rationalEq_add_zero_right _) (rationalEq_of_eq hDv.eqSymm)))
          · let Δge := le e₂ (natVal p₂ (cell S₂ (var 1) (var 1))) :: Δnz
            have hbit : Δge ⊢[PRAAx] useRowBit p₂ A₂ r₂ m₂ e₂ (var 1) ≐ zero :=
              useRowBit_zero_of_le_val Prf.hyp0
            have hT1zero : Δge ⊢[PRAAx] rationalEq
                (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0)) scalarZero :=
              rationalEq_trans hT1diag.wk.wk (rationalEq_of_multiply_zero_left
                (rationalEq_of_eq (hw1.wk.wk.wk.eqTrans (condVal_zero hbit))))
            have hT2val : Δge ⊢[PRAAx] rationalEq
                (cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0)) (pPow p₂ e₂) :=
              rationalEq_trans (rationalEq_of_eq (hTerm2eq.wk.wk.wk.wk.eqTrans
                ((multiply_congr (.eqRefl _) (hW2diag.wk.wk.wk.eqTrans (condVal_zero hbit))).eqTrans
                  (multiply_one_right _)))) (rationalEq_recode _)
            have hImVal : Δge ⊢[PRAAx] imExp p₂ A₂ r₂ m₂ e₂ (var 1) ≐ e₂ :=
              (condVal_one (isLt_of_lt hjMin.wk.wk)).eqTrans
                ((truncExp_of_nonzero Prf.hyp0.wk).eqTrans (minNat_of_le_right Prf.hyp0))
            have hDe : Δge ⊢[PRAAx] cell D₂ (var 1) (var 0) ≐ pPow p₂ e₂ :=
              hDdiag.wk.wk.wk.eqTrans
                (by
                  ipra_congr (pPow (var 0) (var 1) : PTm 2)
                    with [.eqRefl p₂, hImVal] using [subst_pPow])
            exact rationalEq_trans (rationalEq_of_eq hAddCell.wk.wk.wk.wk)
              (rationalEq_trans (rationalEq_add_congr hT1zero hT2val)
                (rationalEq_trans (rationalEq_add_zero_left _) (rationalEq_of_eq hDe.eqSymm)))
        · let Δz := (zero ≐ zabs (numeratorOf (cell S₂ (var 1) (var 1)))) :: Δr
          have hbit : Δz ⊢[PRAAx] useRowBit p₂ A₂ r₂ m₂ e₂ (var 1) ≐ zero :=
            useRowBit_zero_of_num_zero Prf.hyp0.eqSymm
          have hT1zero : Δz ⊢[PRAAx] rationalEq
              (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0)) scalarZero :=
            rationalEq_trans hT1diag.wk (rationalEq_of_multiply_zero_left
              (rationalEq_of_eq (hw1.wk.wk.eqTrans (condVal_zero hbit))))
          have hT2val : Δz ⊢[PRAAx] rationalEq
              (cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0)) (pPow p₂ e₂) :=
            rationalEq_trans (rationalEq_of_eq (hTerm2eq.wk.wk.wk.eqTrans
              ((multiply_congr (.eqRefl _) (hW2diag.wk.wk.eqTrans (condVal_zero hbit))).eqTrans
                (multiply_one_right _)))) (rationalEq_recode _)
          have hzS : Δz ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 1)) scalarZero :=
            rationalEq_zero_of_zabs_eq_zero Prf.hyp0.eqSymm
          have hImVal : Δz ⊢[PRAAx] imExp p₂ A₂ r₂ m₂ e₂ (var 1) ≐ e₂ :=
            (condVal_one (isLt_of_lt hjMin.wk)).eqTrans (truncExp_of_zero hzS)
          have hDe : Δz ⊢[PRAAx] cell D₂ (var 1) (var 0) ≐ pPow p₂ e₂ :=
            hDdiag.wk.wk.eqTrans
              (by
                ipra_congr (pPow (var 0) (var 1) : PTm 2)
                  with [.eqRefl p₂, hImVal] using [subst_pPow])
          exact rationalEq_trans (rationalEq_of_eq hAddCell.wk.wk.wk)
            (rationalEq_trans (rationalEq_add_congr hT1zero hT2val)
              (rationalEq_trans (rationalEq_add_zero_left _) (rationalEq_of_eq hDe.eqSymm)))
      · let ΔgeR := le r₂ (var 1) :: Δe
        have hleMin : ΔgeR ⊢[PRAAx] le (minNat r₂ m₂) (var 1) :=
          le_trans (minNat_le_left r₂ m₂) Prf.hyp0
        have hbit : ΔgeR ⊢[PRAAx] useRowBit p₂ A₂ r₂ m₂ e₂ (var 1) ≐ zero :=
          useRowBit_zero_of_le_minNat hleMin
        have hT1zero : ΔgeR ⊢[PRAAx] rationalEq
            (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0)) scalarZero :=
          rationalEq_trans hTerm1.wk.wk (rationalEq_of_multiply_zero_left
            (rationalEq_of_eq (hw1.wk.eqTrans (condVal_zero hbit))))
        have hT2val : ΔgeR ⊢[PRAAx] rationalEq
            (cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0)) (pPow p₂ e₂) :=
          rationalEq_trans (rationalEq_of_eq (hTerm2eq.wk.wk.eqTrans
            ((multiply_congr (.eqRefl _) (hW2diag.wk.eqTrans (condVal_zero hbit))).eqTrans
              (multiply_one_right _)))) (rationalEq_recode _)
        have hImVal : ΔgeR ⊢[PRAAx] imExp p₂ A₂ r₂ m₂ e₂ (var 1) ≐ e₂ :=
          condVal_zero (isLt_of_le hleMin)
        have hDe : ΔgeR ⊢[PRAAx] cell D₂ (var 1) (var 0) ≐ pPow p₂ e₂ :=
          hDdiag.wk.eqTrans
            (by
              ipra_congr (pPow (var 0) (var 1) : PTm 2)
                with [.eqRefl p₂, hImVal] using [subst_pPow])
        exact rationalEq_trans (rationalEq_of_eq hAddCell.wk.wk)
          (rationalEq_trans (rationalEq_add_congr hT1zero hT2val)
            (rationalEq_trans (rationalEq_add_zero_left _) (rationalEq_of_eq hDe.eqSymm)))
    · let Δn := neg (var 1 ≐ var 0) :: Δ
      have hD0 : Δn ⊢[PRAAx] cell D₂ (var 1) (var 0) ≐ scalarZero := by
        simpa only [D₂, imDiagMat] using
          diagMat_off m₂ (imDiagVec p₂ A₂ r₂ m₂ e₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have hW20 : Δn ⊢[PRAAx] cell W2₂ (var 1) (var 0) ≐ scalarZero :=
        diagMat_off m₂ (w2Vec p₂ A₂ r₂ m₂ e₂) (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0
      have hT20 : Δn ⊢[PRAAx] rationalEq (cell (scaleMat (pPow p₂ e₂) W2₂ m₂ m₂) (var 1) (var 0))
          scalarZero :=
        rationalEq_of_eq (hTerm2eq.wk.eqTrans ((multiply_congr (.eqRefl _) hW20).eqTrans (multiply_zero_right _)))
      have hT10 : Δn ⊢[PRAAx] rationalEq
          (cell (matMul (matMul W1₂ E₂ m₂ m₂ r₂) S₂ m₂ r₂ m₂) (var 1) (var 0)) scalarZero := by
        refine .orE (lt_or_le (var 1) r₂) ?_ ?_
        · let Δnr := lt (var 1) r₂ :: Δn
          have hES : Δnr ⊢[PRAAx] rationalEq (cell (matMul E₂ S₂ m₂ r₂ m₂) (var 1) (var 0))
              (cell S₂ (var 1) (var 0)) :=
            matMul_subId_left S₂ r₂ m₂ (var 1) (var 0) Prf.hyp0 Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          have hp₂' : Δnr ⊢[PRAAx] prime p₂ := by
            simpa only [Δnr, Δn, Δ, p₂, Fm.shift, List.map_map, Function.comp_apply,
              subst_prime, Syn.shift] using hp.shift.shift.wk.wk.wk.wk
          have hS0 : Δnr ⊢[PRAAx] rationalEq (cell S₂ (var 1) (var 0)) scalarZero :=
            local_smith_off_diag_zero p₂ A₂ r₂ m₂ (var 1) (var 0) hp₂' hA₂.wk.wk
              Prf.hyp0 Prf.hyp0.wk.wk Prf.hyp0.wk
          exact rationalEq_trans hTerm1.wk.wk
            (rationalEq_of_multiply_zero_right (rationalEq_trans hES hS0))
        · let Δng := le r₂ (var 1) :: Δn
          have hleMin : Δng ⊢[PRAAx] le (minNat r₂ m₂) (var 1) :=
            le_trans (minNat_le_left r₂ m₂) Prf.hyp0
          have hw10 : Δng ⊢[PRAAx] entry (w1Vec p₂ A₂ r₂ m₂ e₂) (var 1) ≐ scalarZero :=
            (w1Vec_at p₂ A₂ r₂ m₂ e₂ (var 1) Prf.hyp1.wk.wk).eqTrans
              (condVal_zero (useRowBit_zero_of_le_minNat hleMin))
          exact rationalEq_trans hTerm1.wk.wk (rationalEq_of_multiply_zero_left (rationalEq_of_eq hw10))
      exact rationalEq_trans (rationalEq_of_eq hAddCell.wk)
        (rationalEq_trans (rationalEq_add_congr hT10 hT20)
          (rationalEq_trans (rationalEq_add_zero_right _) (rationalEq_of_eq hD0.eqSymm)))
  simpa only [Δ, W1₂, W2₂, E₂, D₂, S₂, p₂, A₂, r₂, m₂, e₂, Syn.shift, subst_matAdd, subst_matMul,
    subst_diagMat, subst_w1Vec, subst_w2Vec, subst_subMat, subst_identityMat, PTm.subst_zero,
    PTm.subst_add, subst_scaleMat, subst_pPow, subst_smithS, subst_imDiagMat] using hEntry

private theorem imLattice_det_val_le_imDiag (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] zle
      (value p (determinant (imLattice p B Φ r m e) m))
      (value p (determinant (matMul (imDiagMat p (matMul B Φ r r m) r m e)
        (smithRinv p (matMul B Φ r r m) r m) m m m) m)) := by
  let A := matMul B Φ r r m
  let P0 := scaleMat (pPow p e) (identityMat m) m m
  let V := vcatMat A P0 r m m
  let L_im := imLattice p B Φ r m e
  let S := smithS p A r m
  let L := smithL p A r m
  let R := smithR p A r m
  let Rinv := smithRinv p A r m
  let D := imDiagMat p A r m e
  let T := matMul D Rinv m m m
  have hA := integralRect_matMul p B Φ r r m hp hB hΦ
  have hUniL := local_smith_unimodular_left p A r m hp hA
  have hUniR := local_smith_unimodular_right p A r m hp hA
  have hUniRsym := unimodular_symm p R Rinv m hUniR
  have hDetRinv := unimodular_det_unit p Rinv R m hp hUniRsym
  have hDetD := imDiagMat_det_val p A r m e hp
  have hDetT := det_val_mul_right hp hDetD.andE₁ hDetRinv.andE₁
  have hSInt := local_smith_integral p A r m hp hA
  have hFac := local_smith_factorization p A r m hp hA
  let W1 := diagMat m (w1Vec p A r m e)
  let W2 := diagMat m (w2Vec p A r m e)
  let E := subMat (identityMat (r + m)) zero zero m r
  have hW1Int : Γ ⊢[PRAAx] integralRect p W1 m m := imDiag_w1_integral p A r m e hp hSInt
  have hW2Int : Γ ⊢[PRAAx] integralRect p W2 m m := imDiag_w2_integral p A r m e hp
  have hEInt : Γ ⊢[PRAAx] integralRect p E m r :=
    integralRect_subMat_zero p (identityMat (r + m)) m r (r + m) (r + m)
      (ipra_le_add_left m r) (ipra_le_add_right r m) (integralRect_identityMat p (r + m) hp)
  let P1 := matMul (matMul W1 E m m r) L m r r
  let P2 := matMul W2 Rinv m m m
  let P := hcatMat P1 P2 m r m
  have hP1Int : Γ ⊢[PRAAx] integralRect p P1 m r :=
    integralRect_matMul p _ L m r r hp (integralRect_matMul p W1 E m m r hp hW1Int hEInt) hUniL.andE₁
  have hP2Int : Γ ⊢[PRAAx] integralRect p P2 m m :=
    integralRect_matMul p W2 Rinv m m m hp hW2Int hUniR.andE₂.andE₁
  have hPInt : Γ ⊢[PRAAx] integralRect p P m (r + m) :=
    integralRect_hcatMat p P1 P2 m r m hP1Int hP2Int
  have hMidEq : Γ ⊢[PRAAx] matEq
      (matAdd (matMul (matMul W1 E m m r) S m r m) (scaleMat (pPow p e) W2 m m) m m) D m m :=
    imDiag_mid_eq p A r m e hp hA
  have hPVT : Γ ⊢[PRAAx] matEq (matMul P V m (r + m) m) T m m := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat P1 P2 A P0 m r m m
    have q2 : Γ ⊢[PRAAx] matEq (matMul P1 A m r m)
        (matMul (matMul (matMul W1 E m m r) S m r m) Rinv m m m) m m := by
      have a1 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul W1 E m m r) L A m r r m
      have a2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul L A r r m) r m)
      have a3 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul L A r r m) r m m
        (matEq_symm hUniR.andE₂.andE₂.andE₁)
      have a4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul L A r r m) R Rinv r m m m)
      have a5 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv r m m (matEq_symm hFac)
      have hLA : Γ ⊢[PRAAx] _ := matEq_trans a2 (matEq_trans a3 (matEq_trans a4 a5))
      have a6 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul W1 E m m r) m r m hLA
      have a7 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul W1 E m m r) S Rinv m r m m)
      exact matEq_trans a1 (matEq_trans a6 a7)
    have q3 : Γ ⊢[PRAAx] matEq (matMul P2 P0 m m m)
        (matMul (scaleMat (pPow p e) W2 m m) Rinv m m m) m m := by
      have b1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pPow p e) P2 (identityMat m) m m m
      have b2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e)) (matMul_id_right P2 m m)
      have b3 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_right (pPow p e) W2 Rinv m m m)
      exact matEq_trans b1 (matEq_trans b2 b3)
    have q4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_add_left (matMul (matMul W1 E m m r) S m r m)
      (scaleMat (pPow p e) W2 m m) Rinv m m m)
    have q5 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv m m m hMidEq
    exact matEq_trans q1 (matEq_trans (matAdd_congr_matEq q2 q3) (matEq_trans q4 q5))
  have hDetPV := det_val_of_matEq hp hPVT hDetT.andE₁
  have hRow := rowLatticeVal_le_of_integral_comb p V P (r + m) m hp (ipra_le_add_left m r) hPInt hDetPV.andE₁
  have hBasisDet := rowBasis_det_val p V (r + m) m hp (ipra_le_add_left m r) hRow.andE₁
  exact zle_congr (zt_eq_symm hBasisDet.andE₂) hDetPV.andE₂ hRow.andE₂

theorem imLattice_det_val_eq_imDiag (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] integralRect p B r r) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] ZT.eq (value p (determinant (imLattice p B Φ r m e) m))
      (ZT.ofNat (imExpSum p (matMul B Φ r r m) r m e)) := by
  let A := matMul B Φ r r m
  let R := smithR p A r m
  let Rinv := smithRinv p A r m
  let D := imDiagMat p A r m e
  let T := matMul D Rinv m m m
  have hA := integralRect_matMul p B Φ r r m hp hB hΦ
  have hUniR := local_smith_unimodular_right p A r m hp hA
  have hDetRinv := unimodular_det_unit p Rinv R m hp (unimodular_symm p R Rinv m hUniR)
  have hDetD := imDiagMat_det_val p A r m e hp
  have hDetT := det_val_mul_right hp hDetD.andE₁ hDetRinv.andE₁
  have hValT : Γ ⊢[PRAAx] ZT.eq (value p (determinant T m)) (ZT.ofNat (imExpSum p A r m e)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hDetT.andE₂
    have e2 := ZT.toZ_eq hDetD.andE₂
    have e3 := ZT.toZ_eq hDetRinv.andE₂
    rw [ZT.toZ_add] at e1
    rw [e1, e2, e3]
    simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero]
  have hDir1 := imLattice_det_val_ge_imDiag p B Φ r m e hp hB hΦ
  have hDir2 := imLattice_det_val_le_imDiag p B Φ r m e hp hB hΦ
  exact zt_eq_trans (zle_antisymm hDir2 hDir1) hValT

theorem modLen_ker_add_im (p B Φ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hΦ : Γ ⊢[PRAAx] integralRect p Φ r m) :
    Γ ⊢[PRAAx] modLen p (kerLattice p B Φ r m e) r e + modLen p (imLattice p B Φ r m e) m e ≐
      modLen p B r e := by
  let K := kerLattice p B Φ r m e
  let I := imLattice p B Φ r m e
  have hK := isModLattice_kerLattice p B Φ r m e hp hB hΦ
  have hI := isModLattice_imLattice p B Φ r m e hp hB.andE₁ hΦ
  have hLK := toZ_modLen p K r e hp hK
  have hLI := toZ_modLen p I m e hp hI
  have hLB := toZ_modLen p B r e hp hB
  have hDetK := kerLattice_det_val p B Φ r m e hp hB.andE₁ hB.andE₂.andE₁ hΦ
  have hDetI := imLattice_det_val_eq_imDiag p B Φ r m e hp hB.andE₁ hΦ
  have hSumExp := natEq (kerExpSum_add_imExpSum (Γ := Γ) p (matMul B Φ r r m) r m e)
  refine eq_of_zt_ofNat (ZT.derive ?_)
  have eK := ZT.toZ_eq hLK
  have eI := ZT.toZ_eq hLI
  have eB := ZT.toZ_eq hLB
  have eDK := ZT.toZ_eq hDetK.andE₂
  have eDI := ZT.toZ_eq hDetI
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat] at eK eI eB eDK eDI ⊢
  simp only [Q.mk_add, map_add] at hSumExp ⊢
  linear_combination eK + eI - eB - eDK - eDI - hSumExp

/-! ### Section 2D: Quotient Preimage Map (`preimageMap`) and Tilting Target Lattice -/

/-- Pullback of a modulo-`p^e` inverse map: `Eφ · (p^e · L⁻¹)` (`r × m`), mapping into
`imLattice` modulo `p^e` via lifting coordinates or annihilation. -/
def preimageMap (p Eφ L r m e : PTm n) : PTm n :=
  matMul Eφ (scaleMat (pPow p e) (localSmithInv p L m) m m) r m m

ipra_subst preimageMap [subst_matMul, subst_scaleMat, subst_pPow, subst_localSmithInv]

theorem integralRect_preimageMap (p Eφ L r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L m e) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] integralRect p (preimageMap p Eφ L r m e) r m :=
  integralRect_matMul p Eφ _ r m m hp hEφ hL.andE₂.andE₂

theorem peDivRect_preimageMap_of_in_lattice (p C Eφ L k r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hMap : Γ ⊢[PRAAx] integralRect p (matMul (matMul C Eφ k r m) (localSmithInv p L m) k m m) k m) :
    Γ ⊢[PRAAx] peDivRect p e (matMul C (preimageMap p Eφ L r m e) k r m) k m := by
  let Linv := localSmithInv p L m
  have heq : Γ ⊢[PRAAx] matEq
      (scaleMat (pInvPow p e) (matMul C (preimageMap p Eφ L r m e) k r m) k m)
      (matMul (matMul C Eφ k r m) Linv k m m) k m := by
    have q1 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pInvPow p e))
      (matEq_trans (matEq_symm (matMul_assoc C Eφ (scaleMat (pPow p e) Linv m m) k r m m))
        (scaleMat_mul_left (pPow p e) (matMul C Eφ k r m) Linv k m m))
    have q2 : Γ ⊢[PRAAx] _ := scaleMat_pInvPow_pPow p e (matMul (matMul C Eφ k r m) Linv k m m) k m hp
    exact matEq_trans q1 q2
  exact integralRect_congr_matEq p _ _ k m hp (wellFormedRect_scaleMat _ _ k m) heq hMap

/-- Target lattice `B ∩ ker(Eγ) ∩ Eφ⁻¹(im(B·Eγ))` in the tilting comparison bound:
vectors in `ker(B, Eγ)` whose image under `Eφ` lies in `imLattice p B Eγ r m e`. -/
def tiltingTargetLattice (p B Eγ Eφ r m e : PTm n) : PTm n :=
  kerLattice p (kerLattice p B Eγ r m e) (preimageMap p Eφ (imLattice p B Eγ r m e) r m e) r m e

ipra_subst tiltingTargetLattice [subst_kerLattice, subst_preimageMap, subst_imLattice]

theorem isModLattice_tiltingTargetLattice (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] isModLattice p (tiltingTargetLattice p B Eγ Eφ r m e) r e :=
  isModLattice_kerLattice p (kerLattice p B Eγ r m e)
    (preimageMap p Eφ (imLattice p B Eγ r m e) r m e) r m e hp
    (isModLattice_kerLattice p B Eγ r m e hp hB hEγ)
    (integralRect_preimageMap p Eφ (imLattice p B Eγ r m e) r m e hp
      (isModLattice_imLattice p B Eγ r m e hp hB.andE₁ hEγ) hEφ)

theorem subModLattice_ker_tiltingTarget (p B B' Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hB' : Γ ⊢[PRAAx] isModLattice p B' r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p B' B r)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hMap : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul B' Eφ r r m) (localSmithInv p (imLattice p B Eγ r m e) m) r m m) r m) :
    Γ ⊢[PRAAx] subModLattice p (kerLattice p B' Eγ r m e) (tiltingTargetLattice p B Eγ Eφ r m e) r := by
  let K := kerLattice p B Eγ r m e
  let K' := kerLattice p B' Eγ r m e
  let L_γ := imLattice p B Eγ r m e
  let P_map := preimageMap p Eφ L_γ r m e
  have hK := isModLattice_kerLattice p B Eγ r m e hp hB hEγ
  have hL_γ := isModLattice_imLattice p B Eγ r m e hp hB.andE₁ hEγ
  have hP := integralRect_preimageMap p Eφ L_γ r m e hp hL_γ hEφ
  have hK'Int := kerLattice_integral p B' Eγ r m e hp hB'.andE₁ hEγ
  have hK'K := kerLattice_mono p B' B Eγ r m e hp hB' hB hsub hEγ
  let A' := matMul B' Eγ r r m
  let Q' := matMul (kerDiagMat p A' r m e) (smithL p A' r m) r r r
  have hQ'Int : Γ ⊢[PRAAx] integralRect p Q' r r :=
    integralRect_matMul p (kerDiagMat p A' r m e) (smithL p A' r m) r r r hp
      (integralRect_kerDiagMat p A' r m e hp)
      (local_smith_unimodular_left p A' r m hp (integralRect_matMul p B' Eγ r r m hp hB'.andE₁ hEγ)).andE₁
  have hMapK' : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul K' Eφ r r m) (localSmithInv p L_γ m) r m m) r m := by
    have heq : Γ ⊢[PRAAx] matEq (matMul (matMul K' Eφ r r m) (localSmithInv p L_γ m) r m m)
        (matMul Q' (matMul (matMul B' Eφ r r m) (localSmithInv p L_γ m) r m m) r r m) r m := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p L_γ m) r m m (matMul_assoc Q' B' Eφ r r r m)
      have q2 : Γ ⊢[PRAAx] _ := matMul_assoc Q' (matMul B' Eφ r r m) (localSmithInv p L_γ m) r r m m
      exact matEq_trans q1 q2
    exact integralRect_congr_matEq p _ _ r m hp (wellFormedRect_matMul _ _ r m m) heq
      (integralRect_matMul p Q' _ r r m hp hQ'Int hMap)
  have hAnn := peDivRect_preimageMap_of_in_lattice p K' Eφ L_γ r r m e hp hMapK'
  exact kerLattice_universal p K P_map K' r r m e hp hK hP hK'Int hK'K hAnn

theorem modLen_le_tiltingTarget (p B B' Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e) (hB' : Γ ⊢[PRAAx] isModLattice p B' r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p B' B r)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hMap : Γ ⊢[PRAAx] integralRect p
      (matMul (matMul B' Eφ r r m) (localSmithInv p (imLattice p B Eγ r m e) m) r m m) r m) :
    Γ ⊢[PRAAx] le (modLen p (kerLattice p B' Eγ r m e) r e)
      (modLen p (tiltingTargetLattice p B Eγ Eφ r m e) r e) :=
  modLen_le_of_subModLattice p (kerLattice p B' Eγ r m e) (tiltingTargetLattice p B Eγ Eφ r m e) r e
    hp (isModLattice_kerLattice p B' Eγ r m e hp hB' hEγ)
    (isModLattice_tiltingTargetLattice p B Eγ Eφ r m e hp hB hEγ hEφ)
    (subModLattice_ker_tiltingTarget p B B' Eγ Eφ r m e hp hB hB' hsub hEγ hEφ hMap)

/-! ## Section 3: Axiom Verification -/

#print axioms peDivRect_integral
#print axioms modLen_le_of_subModLattice
#print axioms sumModLatticeSeq_map_closed
#print axioms imLattice_lift_coord
#print axioms kerExpSum_add_imExpSum
#print axioms kerLattice_universal
#print axioms isModLattice_kerLattice
#print axioms imLattice_det_val_eq_imDiag
#print axioms modLen_ker_add_im
#print axioms modLen_le_tiltingTarget

end LeanProofs.IPRA.Analysis.RationalLocalModuleLength



