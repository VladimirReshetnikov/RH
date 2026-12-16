import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalModuleLength
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Constructive `p`-Local Eigenvalue Count and Good-Unit Selection

General `p`-local linear algebra module (outside `GRH/`), formalizing the counting half of
`New.Selmer.tilting` (`grh/.../Selmer/Descent.lean`) purely constructively in iPRA:

- **Section 0**: Natural-number rational scalars (`scalarOfNat`), mod-`p` unit differences
  (`scalarOfNat_sub_unit_ne`), valuation-unit cancellation (`atLeast_of_mul_unit`), and the
  characteristic matrix `charMat a U m := a I_m - U`.
- **Section 1**: Generic bounded bit-sum (`bitSum`), `idx`-th set-bit finder (`nthBitPos`),
  generic good-unit search (`firstGoodUnit`), bad-residue indicator (`badResidueBit`),
  prefix count (`badResidueCount`), and strictly increasing bad-residue enumeration
  (`nthBadResidue`).
- **Section 2**: Smith last-row eigenvector extraction for any bad residue
  (`smith_last_diag_atLeast_one`, `unimodular_row_not_peDiv`, `bad_residue_left_eigenvector`).
- **Section 3**: Lagrange diagonal filter and mod-`p` linear independence of extracted
  eigenvectors (`eigenMatrix_indep_mod_p`), proving `badResidueCount_le_dim`:
  at most `m` residues `a < p` make `p ∣ det(a I_m - U)` (or `det = 0`).
- **Section 4**: Explicit bounded unit-residue finders `exists_good_unit_single` (`m + 1 < p`)
  and `exists_good_unit_pair` (`2 m + 1 < p`).
- **Section 5**: `#print axioms` verification.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalEigenvalueCount

open_ipra
open LeanProofs.IPRA (one two inst2 inst3 subst_inst2 congrInst2 sumF sum_zero sum_succ sum_succ'
  rec2_zero rec2_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_one val_zero_of_not_dvd)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_ofNat zabs_neg)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero scalar_congr)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne
  embed subst_embed embed_eq_iff embed_congr embed_zero embed_multiply embed_canonical)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (add_congr multiply_congr negative_congr multiply_associative
  multiply_commutative multiply_add multiply_negative)
open RationalArithmetic (add multiply negative recode subst_add subst_multiply subst_negative
  multiply_guard)
open RationalDivision (divide subtract subtract_congr reciprocal subst_reciprocal
  reciprocal_congr multiply_reciprocal_right multiply_one_right multiply_zero_left
  multiply_zero_right add_zero_left add_zero_right subtract_self subtract_zero_right
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  rationalEq_add_congr rationalEq_subtract_congr rationalEq_multiply_congr
  rationalEq_zero_of_zabs_eq_zero zabs_eq_zero_of_rationalEq_zero)
open RationalRepresentations (represents_add represents_negative)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalNormalForm (normalize_well_formed)
open RationalDeterminantPrimeIntegral (integral integral_add integral_negative integral_multiply
  denominator_valuation_zero determinant_integral subst_integral)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply
  value_of_representation)
open RationalPrimeValuationOrder (not_dvd_one_of_prime nonzero_of_rationalEq value_one
  value_negative value_reciprocal atLeast_mono atLeast_zero_of_integral atLeast_of_rationalEq_zero
  atLeast_negative atLeast_multiply atLeast_divide zle_refl zle_congr zle_antisymm zle_add
  le_of_add_le_add_left)
open RationalMatrixAlgebra (isEq subst_isEq isEq_congr isEq_cases isEq_of_eq eq_of_isEq_one
  ne_of_isEq_zero isEq_of_ne isLt subst_isLt isLt_congr isLt_cases isLt_of_lt isLt_of_le
  condVal subst_condVal condVal_congr condVal_one condVal_zero cell_congr
  subst_succ_eq_shift subst_up_shift
  identityMat subst_identityMat identityMat_diag identityMat_off wellFormedRect_identityMat
  determinant_identityMat determinant_congr_matEq determinant_matMul
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_of_eq subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul matMul_cell_embedding qsum_single_term
  diagMat subst_diagMat diagMat_diag diagMat_off integralRect_diagMat
  matMul_diag_left matMul_diag_right
  wellFormedRect wellFormedRect_at wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr integralRect_congr_matEq
  integral_congr integral_zero integral_one integral_of_rationalEq
  integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect subst_integralRect
  unimodular)
open RationalBlockMatrices (subMat subst_subMat subMat_at)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at wellFormedRect_zeroMat
  integralRect_zeroMat matNeg subst_matNeg wellFormedRect_matNeg integralRect_matNeg
  matAdd subst_matAdd integralRect_matAdd matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc matMul_zero_left matMul_zero_right)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  matAdd_sub_cancel matSub_self matMul_sub_left matMul_sub_right)
open RationalLocalSmith (minNat subst_minNat minNat_self smithS smithL smithLinv smithR smithRinv
  subst_smithS subst_smithL subst_smithLinv subst_smithR subst_smithRinv
  local_smith_unimodular_left local_smith_unimodular_right local_smith_integral
  local_smith_factorization local_smith_off_diag_zero local_smith_diag_div
  isDiagMat isDiagMat_at isDiagMat_smithS diagValSum subst_diagValSum
  toZ_diagValSum_zero toZ_diagValSum_succ local_smith_square_nonzero_iff
  local_smith_square_det_val)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_one
  scaleMat_scaleMat integralRect_scaleMat localSmithInv subst_localSmithInv
  unimodular_of_det_val_zero)
open RationalLocalDefect (integralRect_subMat matEq_subMat matMul_subMat_rows matMul_subMat_cols
  matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (natVal subst_natVal matMul_add_left matMul_add_right)
open RationalLocalLifting (determinant_size_zero)
open RationalLocalModuleLength (pPow pInvPow subst_pInvPow pPow_props natVal_eq_value
  peDivRect subst_peDivRect peDivRect_congr_matEq peDivRect_zeroMat peDivRect_matNeg
  peDivRect_matAdd peDivRect_matSub peDivRect_matMul_left peDivRect_matMul_right peDivRect_at
  peDivRect_intro_atLeast)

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

private theorem le_of_eq_ipra {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b :=
  le_congr h.eqSymm (.eqRefl b) (le_refl b)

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

private theorem ipra_lt_succ_self (a : PTm n) : Γ ⊢[PRAAx] lt a (succ a) :=
  le_refl (succ a)

private theorem ipra_add_one (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (add_succ a zero).eqTrans (congrSucc (add_zero a))

private theorem ipra_lt_trans {a b c : PTm n} (h1 : Γ ⊢[PRAAx] lt a b)
    (h2 : Γ ⊢[PRAAx] lt b c) : Γ ⊢[PRAAx] lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

private theorem ipra_le_of_add_le_add_right {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (a + c) (b + c)) : Γ ⊢[PRAAx] le a b :=
  le_of_add_le_add_left (le_congr (add_comm a c) (add_comm b c) h)

private theorem ipra_ne_of_lt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] neg (a ≐ b) :=
  .impI (lt_irrefl b Fm.bot (lt_congr Prf.hyp0 (.eqRefl b) h.wk))

private theorem ipra_ne_of_gt {a b : PTm n} (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] neg (b ≐ a) :=
  .impI (lt_irrefl a Fm.bot (lt_congr (.eqRefl a) Prf.hyp0 h.wk))

private theorem ipra_pos_of_one_le {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] a ≐ succ (PTm.pred a) :=
  Common.pos_of_one_le h

private theorem ipra_pred_lt_of_pos {a : PTm n} (h : Γ ⊢[PRAAx] lt zero a) :
    Γ ⊢[PRAAx] lt (PTm.pred a) a :=
  lt_congr (.eqRefl (PTm.pred a)) (ipra_pos_of_one_le h).eqSymm (ipra_lt_succ_self (PTm.pred a))

private theorem ipra_pred_add_one {a : PTm n} (h : Γ ⊢[PRAAx] lt zero a) :
    Γ ⊢[PRAAx] PTm.pred a + one ≐ a :=
  (ipra_add_one (PTm.pred a)).eqTrans (ipra_pos_of_one_le h).eqSymm

private theorem atLeast_of_rationalEq {p x y : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] rationalEq x y) (hy : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k x := by
  refine .impI ?_
  let Δ := nonzero x :: Γ
  have hc := congr_value p y x hp.wk Prf.hyp0 (rationalEq_symm heq.wk)
  have hyv := Prf.impE hy.wk hc.andE₁
  exact zle_congr (zt_eq_refl k) hc.andE₂ hyv

private theorem not_dvd_of_one_le_lt {p c : PTm n} (hc : Γ ⊢[PRAAx] le one c)
    (hlt : Γ ⊢[PRAAx] lt c p) : Γ ⊢[PRAAx] neg (dvd p c) := by
  refine .impI ?_
  let Δ := dvd p c :: Γ
  have hpc := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_le'
    (Common.pos_of_one_le (le_trans hc.wk (le_of_lt hlt.wk))) Prf.hyp0 (Common.pos_of_one_le hc.wk)
  exact lt_irrefl c Fm.bot (lt_of_lt_of_le hlt.wk hpc)

private theorem natVal_zero_of_value_zero {p x : PTm n}
    (hv : Γ ⊢[PRAAx] ZT.eq (value p x) (ZT.ofNat zero)) : Γ ⊢[PRAAx] natVal p x ≐ zero :=
  le_of_eq_ipra ((add_zero _).eqSymm.eqTrans (hv.eqTrans (zero_add _)))

private theorem peDivRect_one_matMul_atLeast {p x y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] peDivRect p one x one one)
    (hy : Γ ⊢[PRAAx] rationalEq (cell x zero zero) y) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) y :=
  atLeast_of_rationalEq hp (rationalEq_symm hy)
    (peDivRect_at hp hx (zero_lt_succ zero) (zero_lt_succ zero))

private theorem matSub_anti (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub B A M N) (matNeg (matSub A B M N) M N) M N := by
  refine matEq_eq_matNeg_of_matAdd_zero ?_
  have p1 : Γ ⊢[PRAAx] _ := matAdd_assoc B (matNeg A M N) (matSub A B M N) M N
  have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_assoc (matNeg A M N) A (matNeg B M N) M N)
  have p3 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq
    (matEq_trans (matAdd_comm (matNeg A M N) A M N) (matAdd_neg_cancel A M N))
    (matEq_refl (matNeg B M N) M N)
  have p4 : Γ ⊢[PRAAx] _ := matAdd_zero_left (matNeg B M N) M N
  have pMid : Γ ⊢[PRAAx] _ := matEq_trans p2 (matEq_trans p3 p4)
  exact matEq_trans p1 (matEq_trans (matAdd_congr_matEq (matEq_refl B M N) pMid) (matAdd_neg_cancel B M N))

/-! ## Section 0: Natural-Number Rational Scalars (`scalarOfNat`) and `charMat` -/

/-- Canonical rational scalar representing the natural number `a`. -/
def scalarOfNat (a : PTm n) : PTm n := natCode a

ipra_subst scalarOfNat [subst_natCode]

theorem scalarOfNat_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] scalarOfNat a ≐ scalarOfNat b := by
  ipra_congr (scalarOfNat (var 0) : PTm 1) with [h] using [subst_scalarOfNat]

theorem wellFormed_scalarOfNat (a : PTm n) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (scalarOfNat a) :=
  normalize_well_formed (ZT.ofNat a) one (le_refl one)

theorem integral_scalarOfNat (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (scalarOfNat a) := by
  have hden : Γ ⊢[PRAAx] denominatorOf (scalarOfNat a) ≐ one :=
    normalize_unit_denominator (ZT.ofNat a)
  exact .impI (.impE (not_dvd_one_of_prime hp.wk)
    ((congrAp2 remF hden.wk (.eqRefl _)).eqSymm.eqTrans Prf.hyp0))

theorem scalarOfNat_represents (a : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (scalarOfNat a) (ZT.ofNat a) one :=
  natCode_represents a

theorem scalarOfNat_unit (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h1 : Γ ⊢[PRAAx] le one a) (hap : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] nonzero (scalarOfNat a) ⋏ ZT.eq (value p (scalarOfNat a)) (ZT.ofNat zero) := by
  have hnd : Γ ⊢[PRAAx] neg (dvd p a) := not_dvd_of_one_le_lt h1 hap
  have hv_a : Γ ⊢[PRAAx] val p a ≐ zero :=
    val_zero_of_not_dvd hp.andE₁ (ipra_pos_of_one_le h1) hnd
  have hv_1 : Γ ⊢[PRAAx] val p one ≐ zero := val_one hp.andE₁
  have hz_a : Γ ⊢[PRAAx] zabs (ZT.ofNat a) ≐ a := zabs_ofNat a
  have hnz : Γ ⊢[PRAAx] le one (zabs (ZT.ofNat a)) :=
    le_congr (.eqRefl one) hz_a.eqSymm h1
  have hvr : Γ ⊢[PRAAx] nonzero (scalarOfNat a) ⋏
      ZT.eq (value p (scalarOfNat a)) ⟨val p (zabs (ZT.ofNat a)), val p one⟩ :=
    value_of_representation p (scalarOfNat a) one (ZT.ofNat a) hp hnz (le_refl one)
      (scalarOfNat_represents (Γ := Γ) a)
  refine .andI hvr.andE₁ (ZT.derive ?_)
  have ev := ZT.toZ_eq hvr.andE₂
  have ea := natEq ((val_congr p hz_a).eqTrans hv_a)
  have e1 := natEq hv_1
  simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero] at ev ea e1 ⊢
  linear_combination ev + ea - e1

theorem scalarOfNat_sub_unit (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hab : Γ ⊢[PRAAx] lt a b) (hbp : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] nonzero (subtract (scalarOfNat a) (scalarOfNat b)) ⋏
      ZT.eq (value p (subtract (scalarOfNat a) (scalarOfNat b))) (ZT.ofNat zero) := by
  let d := PTm.monus b a
  have hd_pos : Γ ⊢[PRAAx] le one d :=
    ipra_le_of_add_le_add_right (c := a)
      (le_congr ((ipra_add_one a).eqSymm.eqTrans (add_comm a one))
        ((eq_add_of_le (le_of_lt hab)).eqTrans (add_comm a d)) hab)
  have hd_lt_p : Γ ⊢[PRAAx] lt d p :=
    lt_of_le_of_lt (le_congr (.eqRefl d) (eq_add_of_le (le_of_lt hab)).eqSymm (le_add_left d a)) hbp
  have hnd : Γ ⊢[PRAAx] neg (dvd p d) := not_dvd_of_one_le_lt hd_pos hd_lt_p
  have hv_d : Γ ⊢[PRAAx] val p d ≐ zero :=
    val_zero_of_not_dvd hp.andE₁ (ipra_pos_of_one_le hd_pos) hnd
  have hv_1 : Γ ⊢[PRAAx] val p one ≐ zero := val_one hp.andE₁
  have hrep_raw := represents_add (scalarOfNat a) (negative (scalarOfNat b))
    (ZT.ofNat a) (-ZT.ofNat b) one one
    (scalarOfNat_represents (Γ := Γ) a)
    (represents_negative (scalarOfNat b) (ZT.ofNat b) one (scalarOfNat_represents (Γ := Γ) b))
  have hnum_eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a * ZT.ofNat one + (-ZT.ofNat b) * ZT.ofNat one)
      (-ZT.ofNat d) := by
    apply ZT.derive
    have eAdd := natEq (eq_add_of_le (le_of_lt hab))
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_one, map_one]
    simp only [Q.mk_add, map_add] at eAdd
    linear_combination -eAdd
  have hrep : Γ ⊢[PRAAx] RationalArithmetic.represents (subtract (scalarOfNat a) (scalarOfNat b))
      (-ZT.ofNat d) one :=
    scalar_congr (.eqRefl _) hnum_eq (one_mul one) hrep_raw
  have hz_d : Γ ⊢[PRAAx] zabs (-ZT.ofNat d) ≐ d :=
    (zabs_neg (ZT.ofNat d)).eqTrans (zabs_ofNat d)
  have hnz_num : Γ ⊢[PRAAx] le one (zabs (-ZT.ofNat d)) :=
    le_congr (.eqRefl one) hz_d.eqSymm hd_pos
  have hvr : Γ ⊢[PRAAx] nonzero (subtract (scalarOfNat a) (scalarOfNat b)) ⋏
      ZT.eq (value p (subtract (scalarOfNat a) (scalarOfNat b)))
        ⟨val p (zabs (-ZT.ofNat d)), val p one⟩ :=
    value_of_representation p (subtract (scalarOfNat a) (scalarOfNat b))
      one (-ZT.ofNat d) hp hnz_num (le_refl one) hrep
  refine .andI hvr.andE₁ (ZT.derive ?_)
  have ev := ZT.toZ_eq hvr.andE₂
  have ed := natEq ((val_congr p hz_d).eqTrans hv_d)
  have e1 := natEq hv_1
  simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero] at ev ed e1 ⊢
  linear_combination ev + ed - e1

theorem scalarOfNat_sub_unit_ne (p a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hap : Γ ⊢[PRAAx] lt a p) (hbp : Γ ⊢[PRAAx] lt b p) (hne : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] nonzero (subtract (scalarOfNat a) (scalarOfNat b)) ⋏
      ZT.eq (value p (subtract (scalarOfNat a) (scalarOfNat b))) (ZT.ofNat zero) := by
  refine .orE (lt_or_le a b) ?_ ?_
  · exact scalarOfNat_sub_unit p a b hp.wk Prf.hyp0 hbp.wk
  · let Δ := le b a :: Γ
    have hlt : Δ ⊢[PRAAx] lt b a :=
      .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0
        (.botE _ (.impE hne.wk.wk Prf.hyp0.eqSymm))
    let d := PTm.monus a b
    have hd_pos : Δ ⊢[PRAAx] le one d :=
      ipra_le_of_add_le_add_right (c := b)
        (le_congr ((ipra_add_one b).eqSymm.eqTrans (add_comm b one))
          ((eq_add_of_le (le_of_lt hlt)).eqTrans (add_comm b d)) hlt)
    have hd_lt_p : Δ ⊢[PRAAx] lt d p :=
      lt_of_le_of_lt (le_congr (.eqRefl d) (eq_add_of_le (le_of_lt hlt)).eqSymm (le_add_left d b)) hap.wk
    have hnd : Δ ⊢[PRAAx] neg (dvd p d) := not_dvd_of_one_le_lt hd_pos hd_lt_p
    have hv_d : Δ ⊢[PRAAx] val p d ≐ zero :=
      val_zero_of_not_dvd hp.wk.andE₁ (ipra_pos_of_one_le hd_pos) hnd
    have hv_1 : Δ ⊢[PRAAx] val p one ≐ zero := val_one hp.wk.andE₁
    have hrep_raw := represents_add (scalarOfNat a) (negative (scalarOfNat b))
      (ZT.ofNat a) (-ZT.ofNat b) one one
      (scalarOfNat_represents (Γ := Δ) a)
      (represents_negative (scalarOfNat b) (ZT.ofNat b) one (scalarOfNat_represents (Γ := Δ) b))
    have hnum_eq : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat a * ZT.ofNat one + (-ZT.ofNat b) * ZT.ofNat one)
        (ZT.ofNat d) := by
      apply ZT.derive
      have eAdd := natEq (eq_add_of_le (le_of_lt hlt))
      simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_one, map_one]
      simp only [Q.mk_add, map_add] at eAdd
      linear_combination eAdd
    have hrep : Δ ⊢[PRAAx] RationalArithmetic.represents (subtract (scalarOfNat a) (scalarOfNat b))
        (ZT.ofNat d) one :=
      scalar_congr (.eqRefl _) hnum_eq (one_mul one) hrep_raw
    have hz_d : Δ ⊢[PRAAx] zabs (ZT.ofNat d) ≐ d := zabs_ofNat d
    have hnz_num : Δ ⊢[PRAAx] le one (zabs (ZT.ofNat d)) :=
      le_congr (.eqRefl one) hz_d.eqSymm hd_pos
    have hvr : Δ ⊢[PRAAx] nonzero (subtract (scalarOfNat a) (scalarOfNat b)) ⋏
        ZT.eq (value p (subtract (scalarOfNat a) (scalarOfNat b)))
          ⟨val p (zabs (ZT.ofNat d)), val p one⟩ :=
      value_of_representation p (subtract (scalarOfNat a) (scalarOfNat b))
        one (ZT.ofNat d) hp.wk hnz_num (le_refl one) hrep
    refine .andI hvr.andE₁ (ZT.derive ?_)
    have ev := ZT.toZ_eq hvr.andE₂
    have ed := natEq ((val_congr p hz_d).eqTrans hv_d)
    have e1 := natEq hv_1
    simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero] at ev ed e1 ⊢
    linear_combination ev + ed - e1

theorem atLeast_of_mul_unit {p x u : PTm n} {k : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] nonzero u ⋏ ZT.eq (value p u) (ZT.ofNat zero))
    (h : Γ ⊢[PRAAx] atLeast p k (multiply x u)) :
    Γ ⊢[PRAAx] atLeast p k x := by
  have hdiv := atLeast_divide hp hu.andE₁ h (zle_congr (zt_eq_refl _) hu.andE₂ (zle_refl _))
  have hbound : Γ ⊢[PRAAx] atLeast p k (divide (multiply x u) u) := by
    refine .impI ?_
    have hz := Prf.impE hdiv.wk Prf.hyp0
    have hL : (nonzero (divide (multiply x u) u) :: Γ) ⊢[PRAAx] ZT.eq (k - ZT.ofNat zero) k :=
      ZT.derive (by simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring)
    exact zle_congr hL (zt_eq_refl _) hz
  have hxeq : Γ ⊢[PRAAx] rationalEq x (divide (multiply x u) u) :=
    rationalEq_symm (rationalEq_trans
      (rationalEq_of_eq (multiply_associative x u (reciprocal u)))
      (rationalEq_trans
        (rationalEq_multiply_congr (rationalEq_refl x) (rationalEq_of_eq (multiply_reciprocal_right u hu.andE₁)))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right x)) (rationalEq_recode x))))
  exact atLeast_of_rationalEq hp hxeq hbound

/-- Characteristic matrix `a · I_m - U` for a natural residue `a`. -/
def charMat (a U m : PTm n) : PTm n :=
  matSub (scaleMat (scalarOfNat a) (identityMat m) m m) U m m

ipra_subst charMat [subst_matSub, subst_scaleMat, subst_scalarOfNat, subst_identityMat]

theorem integralRect_charMat (p a U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) :
    Γ ⊢[PRAAx] integralRect p (charMat a U m) m m :=
  integralRect_matAdd p (scaleMat (scalarOfNat a) (identityMat m) m m) (matNeg U m m) m m hp
    (integralRect_scaleMat p (scalarOfNat a) (identityMat m) m m hp (integral_scalarOfNat p a hp)
      (integralRect_identityMat p m hp))
    (integralRect_matNeg p U m m hp hU)

theorem matMul_charMat_right (v a U m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul v (charMat a U m) k m m)
      (matSub (scaleMat (scalarOfNat a) v k m) (matMul v U k m m) k m) k m := by
  have p1 : Γ ⊢[PRAAx] _ :=
    matMul_sub_right v (scaleMat (scalarOfNat a) (identityMat m) m m) U k m m
  have p2 : Γ ⊢[PRAAx] _ :=
    matEq_trans (scaleMat_mul_left (scalarOfNat a) v (identityMat m) k m m)
      (scaleMat_congr_matEq (rationalEq_refl (scalarOfNat a)) (matMul_id_right v k m))
  exact matEq_trans p1 (matSub_congr_matEq p2 (matEq_refl (matMul v U k m m) k m))

/-! ## Section 1: Generic Bit Sums, Enumeration, and `badResidueBit` -/

/-- Prefix sum `∑_{a < N} inst2 B a param` for any binary bit term `B : PTm 2`. -/
def bitSum (B : PTm 2) (param N : PTm n) : PTm n := ap2 (sumF B) N param

@[simp] theorem subst_bitSum {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N : PTm n) :
    Syn.subst σ (bitSum B param N) = bitSum B (Syn.subst σ param) (Syn.subst σ N) := by
  simp only [bitSum, subst_ap2]

theorem bitSum_congr (B : PTm 2) {p₁ p₂ N₁ N₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] bitSum B p₁ N₁ ≐ bitSum B p₂ N₂ := by
  ipra_congr (bitSum B (var 0) (var 1) : PTm 2) with [hp, hN] using [subst_bitSum]

theorem bitSum_zero (B : PTm 2) (param : PTm n) :
    Γ ⊢[PRAAx] bitSum B param zero ≐ zero :=
  sum_zero B param

theorem bitSum_succ (B : PTm 2) (param t : PTm n) :
    Γ ⊢[PRAAx] bitSum B param (succ t) ≐ bitSum B param t + inst2 B t param :=
  sum_succ B t param

theorem bitSum_mono (B : PTm 2) (param : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (bitSum B param a) (bitSum B param b) := by
  let a₁ := Syn.shift a; let p₁ := Syn.shift param
  let invB : BFm (n + 1) := BFm.le (bitSum B p₁ a₁) (bitSum B p₁ (a₁ + var 0))
  let invFm : Fm PTm (n + 1) := le (bitSum B p₁ a₁) (bitSum B p₁ (a₁ + var 0))
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · have e0 : Γ ⊢[PRAAx] bitSum B param a ≐ bitSum B param (a + zero) :=
        (bitSum_congr B (.eqRefl param) (add_zero a)).eqSymm
      simpa only [invFm, p₁, a₁, subst_le, subst_bitSum, PTm.subst_add, PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using le_of_eq_ipra e0
    · let Δ := invFm :: Γ.map Fm.shift
      have e1 : Δ ⊢[PRAAx] bitSum B p₁ (a₁ + succ (var 0)) ≐
          bitSum B p₁ (a₁ + var 0) + inst2 B (a₁ + var 0) p₁ :=
        (bitSum_congr B (.eqRefl p₁) (add_succ a₁ (var 0))).eqTrans (bitSum_succ B p₁ (a₁ + var 0))
      have hstep : Δ ⊢[PRAAx] le (bitSum B p₁ a₁) (bitSum B p₁ (a₁ + succ (var 0))) :=
        le_congr (.eqRefl _) e1.eqSymm (le_trans (Prf.hyp0 : Δ ⊢[PRAAx] _) (le_add_right _ _))
      simpa only [invFm, p₁, a₁, subst_le, subst_bitSum, PTm.subst_add, PTm.subst_succ,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using hstep
  have hDiff := eq_add_of_le (Γ := Γ) hab
  have hinst : Γ ⊢[PRAAx] le (bitSum B param a) (bitSum B param (a + PTm.monus b a)) := by
    simpa only [invFm, p₁, a₁, subst_le, subst_bitSum, PTm.subst_add, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hall.allE (PTm.monus b a)
  exact le_congr (.eqRefl _) (bitSum_congr B (.eqRefl param) hDiff.eqSymm) hinst

theorem bitSum_zero_of_all_zero (B : PTm 2) (param N : PTm n)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ inst2 B (var 0) (Syn.shift param) ≐ zero)) :
    Γ ⊢[PRAAx] bitSum B param N ≐ zero := by
  let p₁ := Syn.shift param; let N₁ := Syn.shift N
  let invB : BFm (n + 1) := BFm.imp (BFm.le (var 0) N₁) (BFm.eq (bitSum B p₁ (var 0)) zero)
  let invFm : Fm PTm (n + 1) := le (var 0) N₁ ⟶ bitSum B p₁ (var 0) ≐ zero
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      simpa only [invFm, p₁, N₁, Fm.subst_imp, subst_le, Fm.subst_eq, subst_bitSum,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using
        bitSum_zero B param
    · refine .impI ?_
      let Δ := le (succ (var 0)) N₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) N₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] bitSum B p₁ (var 0) ≐ zero := Prf.impE Prf.hyp1 (le_of_lt hlt)
      have hz₁ : Δ ⊢[PRAAx] lt (var 0) N₁ ⟶ inst2 B (var 0) p₁ ≐ zero := by
        have hs : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
            inst2 B (var 0) (Syn.shift p₁) ≐ zero) := by
          simpa only [Δ, p₁, N₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, Fm.subst_eq,
            subst_inst2, PTm.subst_zero, Syn.subst_var, Syn.up_zero, subst_up_shift,
            subst_succ_eq_shift] using hz.shift.wk.wk
        simpa only [Fm.subst_imp, subst_lt, Fm.subst_eq, subst_inst2, PTm.subst_zero,
          Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hs.allE (var 0)
      have hb0 := Prf.impE hz₁ hlt
      have hsucc := ((bitSum_succ B p₁ (var 0)).eqTrans (congrAdd hih hb0)).eqTrans (zero_add zero)
      simpa only [invFm, p₁, N₁, Fm.subst_imp, subst_le, Fm.subst_eq, subst_bitSum,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ, PTm.subst_zero] using hsucc
  have hfin : Γ ⊢[PRAAx] le N N ⟶ bitSum B param N ≐ zero := by
    simpa only [invFm, p₁, N₁, Fm.subst_imp, subst_le, Fm.subst_eq, subst_bitSum,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero] using hall.allE N
  exact Prf.impE hfin (le_refl N)

private def nthBitBase : PTm 1 := zero
private def nthBitStep (B : PTm 2) : PTm 3 :=
  let t := var 0; let acc := var 1; let param := fstT (var 2); let idx := sndT (var 2)
  condVal (isEq (bitSum B param t) idx) (condVal (isEq (inst2 B t param) one) t acc) acc

/-- Primitive-recursive index of the `idx`-th position `a < N` where `inst2 B a param ≐ one`. -/
def nthBitPrefix (B : PTm 2) (param idx t : PTm n) : PTm n :=
  ap2 (rec2 nthBitBase (nthBitStep B)) t (pairT param idx)

def nthBitPos (B : PTm 2) (param N idx : PTm n) : PTm n :=
  nthBitPrefix B param idx N

@[simp] theorem subst_nthBitPrefix {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param idx t : PTm n) :
    Syn.subst σ (nthBitPrefix B param idx t) =
      nthBitPrefix B (Syn.subst σ param) (Syn.subst σ idx) (Syn.subst σ t) := by
  simp only [nthBitPrefix, subst_ap2, subst_pairT]

@[simp] theorem subst_nthBitPos {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N idx : PTm n) :
    Syn.subst σ (nthBitPos B param N idx) =
      nthBitPos B (Syn.subst σ param) (Syn.subst σ N) (Syn.subst σ idx) :=
  subst_nthBitPrefix σ B param idx N

private theorem nthBitPrefix_zero (B : PTm 2) (param idx : PTm n) :
    Γ ⊢[PRAAx] nthBitPrefix B param idx zero ≐ zero :=
  (rec2_zero (Γ := Γ) nthBitBase (nthBitStep B) (pairT param idx)).eqTrans (by
    simp only [nthBitBase, PTm.subst_zero]; exact .eqRefl zero)

private theorem nthBitPrefix_succ (B : PTm 2) (param idx t : PTm n) :
    Γ ⊢[PRAAx] nthBitPrefix B param idx (succ t) ≐
      condVal (isEq (bitSum B param t) idx)
        (condVal (isEq (inst2 B t param) one) t (nthBitPrefix B param idx t))
        (nthBitPrefix B param idx t) := by
  have hs := rec2_succ (Γ := Γ) nthBitBase (nthBitStep B) t (pairT param idx)
  have hp : Γ ⊢[PRAAx] fstT (pairT param idx) ≐ param := fst_pair param idx
  have hi : Γ ⊢[PRAAx] sndT (pairT param idx) ≐ idx := snd_pair param idx
  simp only [nthBitStep, subst_condVal, subst_isEq, subst_bitSum, subst_inst2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, subst_one] at hs
  exact hs.eqTrans (condVal_congr (isEq_congr (bitSum_congr B hp (.eqRefl t)) hi)
    (condVal_congr (isEq_congr (congrInst2 B (.eqRefl t) hp) (.eqRefl one)) (.eqRefl t) (.eqRefl _))
    (.eqRefl _))

theorem nthBitPos_spec (B : PTm 2) (param N idx : PTm n)
    (hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (hidx : Γ ⊢[PRAAx] lt idx (bitSum B param N)) :
    let pos := nthBitPos B param N idx
    Γ ⊢[PRAAx] lt pos N ⋏ bitSum B param pos ≐ idx ⋏ inst2 B pos param ≐ one := by
  intro pos
  let p₁ := Syn.shift param; let N₁ := Syn.shift N; let i₁ := Syn.shift idx
  let invB : BFm (n + 1) :=
    BFm.imp (BFm.le (var 0) N₁)
      (BFm.or
        (BFm.and (BFm.le (bitSum B p₁ (var 0)) i₁) (BFm.eq (nthBitPrefix B p₁ i₁ (var 0)) zero))
        (BFm.and (BFm.lt i₁ (bitSum B p₁ (var 0)))
          (BFm.and (BFm.lt (nthBitPrefix B p₁ i₁ (var 0)) (var 0))
            (BFm.and (BFm.eq (bitSum B p₁ (nthBitPrefix B p₁ i₁ (var 0))) i₁)
              (BFm.eq (inst2 B (nthBitPrefix B p₁ i₁ (var 0)) p₁) one)))))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) N₁ ⟶
      (le (bitSum B p₁ (var 0)) i₁ ⋏ nthBitPrefix B p₁ i₁ (var 0) ≐ zero) ⋎
      (lt i₁ (bitSum B p₁ (var 0)) ⋏ lt (nthBitPrefix B p₁ i₁ (var 0)) (var 0) ⋏
        bitSum B p₁ (nthBitPrefix B p₁ i₁ (var 0)) ≐ i₁ ⋏
        inst2 B (nthBitPrefix B p₁ i₁ (var 0)) p₁ ≐ one)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      let Δ0 : List (Fm PTm n) := le zero N :: Γ
      have h0le : Δ0 ⊢[PRAAx] le (bitSum B param zero) idx :=
        le_congr (bitSum_zero B param).eqSymm (.eqRefl idx) (zero_le idx)
      have hp0 := nthBitPrefix_zero (Γ := Δ0) B param idx
      simpa only [invFm, p₁, N₁, i₁, Fm.subst_imp, Fm.subst_or, Fm.subst_and,
        subst_le, subst_lt, Fm.subst_eq, subst_bitSum, subst_nthBitPrefix, subst_inst2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero, subst_one] using
        .orI₁ (.andI h0le hp0)
    · refine .impI ?_
      let Δ := le (succ (var 0)) N₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) N₁ := Prf.hyp0
      have hih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] invFm) (le_of_lt hlt)
      have hbt : Δ ⊢[PRAAx] (inst2 B (var 0) p₁ ≐ zero) ⋎ (inst2 B (var 0) p₁ ≐ one) := by
        have hs : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
            (inst2 B (var 0) (Syn.shift p₁) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift p₁) ≐ one)) := by
          simpa only [Δ, p₁, N₁, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
            subst_lt, subst_inst2, PTm.subst_zero, subst_one, Syn.subst_var, Syn.up_zero,
            subst_up_shift, subst_succ_eq_shift] using hbits.shift.wk.wk
        have ha : Δ ⊢[PRAAx] lt (var 0) N₁ ⟶
            (inst2 B (var 0) p₁ ≐ zero) ⋎ (inst2 B (var 0) p₁ ≐ one) := by
          simpa only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2, PTm.subst_zero,
            subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hs.allE (var 0)
        exact Prf.impE ha hlt
      have hsucc := nthBitPrefix_succ (Γ := Δ) B p₁ i₁ (var 0)
      have hbs := bitSum_succ (Γ := Δ) B p₁ (var 0)
      have hGoal : Δ ⊢[PRAAx]
          (le (bitSum B p₁ (succ (var 0))) i₁ ⋏ nthBitPrefix B p₁ i₁ (succ (var 0)) ≐ zero) ⋎
          (lt i₁ (bitSum B p₁ (succ (var 0))) ⋏ lt (nthBitPrefix B p₁ i₁ (succ (var 0))) (succ (var 0)) ⋏
            bitSum B p₁ (nthBitPrefix B p₁ i₁ (succ (var 0))) ≐ i₁ ⋏
            inst2 B (nthBitPrefix B p₁ i₁ (succ (var 0))) p₁ ≐ one) := by
        refine .orE hih ?_ ?_
        · let Δ₁ := (le (bitSum B p₁ (var 0)) i₁ ⋏ nthBitPrefix B p₁ i₁ (var 0) ≐ zero) :: Δ
          have hS : Δ₁ ⊢[PRAAx] le (bitSum B p₁ (var 0)) i₁ := Prf.hyp0.andE₁
          have hP0 : Δ₁ ⊢[PRAAx] nthBitPrefix B p₁ i₁ (var 0) ≐ zero := Prf.hyp0.andE₂
          refine .orE (lt_or_eq_of_le hS) ?_ ?_
          · let Δ₁' := lt (bitSum B p₁ (var 0)) i₁ :: Δ₁
            have hstep : Δ₁' ⊢[PRAAx] nthBitPrefix B p₁ i₁ (succ (var 0)) ≐ zero :=
              hsucc.wk.wk.eqTrans ((condVal_zero (isEq_of_ne (ipra_ne_of_lt Prf.hyp0))).eqTrans hP0.wk)
            have hle' : Δ₁' ⊢[PRAAx] le (bitSum B p₁ (succ (var 0))) i₁ := by
              refine .orE hbt.wk.wk ?_ ?_
              · exact le_congr (hbs.wk.wk.wk.eqTrans ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _))).eqSymm
                  (.eqRefl i₁) (le_of_lt Prf.hyp0.wk)
              · exact le_congr (hbs.wk.wk.wk.eqTrans (congrAdd (.eqRefl _) Prf.hyp0)).eqSymm
                  (.eqRefl i₁) (le_congr (ipra_add_one _).eqSymm (.eqRefl i₁)
                    (Prf.hyp0.wk : ((inst2 B (var 0) p₁ ≐ one) :: Δ₁') ⊢[PRAAx] lt (bitSum B p₁ (var 0)) i₁))
            exact .orI₁ (.andI hle' hstep)
          · let Δ₁' := (bitSum B p₁ (var 0) ≐ i₁) :: Δ₁
            refine .orE hbt.wk.wk ?_ ?_
            · let Δ₀ := (inst2 B (var 0) p₁ ≐ zero) :: Δ₁'
              have hstep : Δ₀ ⊢[PRAAx] nthBitPrefix B p₁ i₁ (succ (var 0)) ≐ zero :=
                hsucc.wk.wk.wk.eqTrans
                  ((condVal_one (isEq_of_eq Prf.hyp0.wk)).eqTrans
                    ((condVal_zero (isEq_of_ne (ipra_ne_of_lt
                      (lt_congr Prf.hyp0.eqSymm (.eqRefl one) (zero_lt_succ zero))))).eqTrans hP0.wk.wk))
              have hle' : Δ₀ ⊢[PRAAx] le (bitSum B p₁ (succ (var 0))) i₁ :=
                le_congr ((hbs.wk.wk.wk.eqTrans (congrAdd Prf.hyp0.wk Prf.hyp0)).eqTrans (add_zero i₁)).eqSymm
                  (.eqRefl i₁) (le_refl i₁)
              exact .orI₁ (.andI hle' hstep)
            · let Δ₁'' := (inst2 B (var 0) p₁ ≐ one) :: Δ₁'
              have hstep : Δ₁'' ⊢[PRAAx] nthBitPrefix B p₁ i₁ (succ (var 0)) ≐ var 0 :=
                hsucc.wk.wk.wk.eqTrans
                  ((condVal_one (isEq_of_eq Prf.hyp0.wk)).eqTrans (condVal_one (isEq_of_eq Prf.hyp0)))
              have hlt' : Δ₁'' ⊢[PRAAx] lt i₁ (bitSum B p₁ (succ (var 0))) :=
                lt_congr (.eqRefl i₁)
                  ((hbs.wk.wk.wk.eqTrans (congrAdd Prf.hyp0.wk Prf.hyp0)).eqTrans (ipra_add_one i₁)).eqSymm
                  (ipra_lt_succ_self i₁)
              have hp1 : Δ₁'' ⊢[PRAAx] lt (nthBitPrefix B p₁ i₁ (succ (var 0))) (succ (var 0)) :=
                lt_congr hstep.eqSymm (.eqRefl _) (ipra_lt_succ_self (var 0))
              have hs1 : Δ₁'' ⊢[PRAAx] bitSum B p₁ (nthBitPrefix B p₁ i₁ (succ (var 0))) ≐ i₁ :=
                (bitSum_congr B (.eqRefl p₁) hstep).eqTrans Prf.hyp0.wk
              have hb1 : Δ₁'' ⊢[PRAAx] inst2 B (nthBitPrefix B p₁ i₁ (succ (var 0))) p₁ ≐ one :=
                (congrInst2 B hstep (.eqRefl p₁)).eqTrans Prf.hyp0
              exact .orI₂ (.andI hlt' (.andI hp1 (.andI hs1 hb1)))
        · let Δ₂ := (lt i₁ (bitSum B p₁ (var 0)) ⋏ lt (nthBitPrefix B p₁ i₁ (var 0)) (var 0) ⋏
              bitSum B p₁ (nthBitPrefix B p₁ i₁ (var 0)) ≐ i₁ ⋏
              inst2 B (nthBitPrefix B p₁ i₁ (var 0)) p₁ ≐ one) :: Δ
          have hltS : Δ₂ ⊢[PRAAx] lt i₁ (bitSum B p₁ (var 0)) := Prf.hyp0.andE₁
          have hP : Δ₂ ⊢[PRAAx] lt (nthBitPrefix B p₁ i₁ (var 0)) (var 0) := Prf.hyp0.andE₂.andE₁
          have hS : Δ₂ ⊢[PRAAx] bitSum B p₁ (nthBitPrefix B p₁ i₁ (var 0)) ≐ i₁ := Prf.hyp0.andE₂.andE₂.andE₁
          have hB : Δ₂ ⊢[PRAAx] inst2 B (nthBitPrefix B p₁ i₁ (var 0)) p₁ ≐ one := Prf.hyp0.andE₂.andE₂.andE₂
          have hstep : Δ₂ ⊢[PRAAx] nthBitPrefix B p₁ i₁ (succ (var 0)) ≐ nthBitPrefix B p₁ i₁ (var 0) :=
            hsucc.wk.eqTrans (condVal_zero (isEq_of_ne (ipra_ne_of_gt hltS)))
          have hltS' : Δ₂ ⊢[PRAAx] lt i₁ (bitSum B p₁ (succ (var 0))) :=
            lt_of_lt_of_le hltS (le_congr (.eqRefl _) hbs.wk.eqSymm (le_add_right _ _))
          have hP' : Δ₂ ⊢[PRAAx] lt (nthBitPrefix B p₁ i₁ (succ (var 0))) (succ (var 0)) :=
            lt_congr hstep.eqSymm (.eqRefl _) (ipra_lt_trans hP (ipra_lt_succ_self (var 0)))
          have hS' : Δ₂ ⊢[PRAAx] bitSum B p₁ (nthBitPrefix B p₁ i₁ (succ (var 0))) ≐ i₁ :=
            (bitSum_congr B (.eqRefl p₁) hstep).eqTrans hS
          have hB' : Δ₂ ⊢[PRAAx] inst2 B (nthBitPrefix B p₁ i₁ (succ (var 0))) p₁ ≐ one :=
            (congrInst2 B hstep (.eqRefl p₁)).eqTrans hB
          exact .orI₂ (.andI hltS' (.andI hP' (.andI hS' hB')))
      simpa only [invFm, p₁, N₁, i₁, Fm.subst_imp, Fm.subst_or, Fm.subst_and, subst_le, subst_lt,
        Fm.subst_eq, subst_bitSum, subst_nthBitPrefix, subst_inst2, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, PTm.subst_succ, PTm.subst_zero, subst_one] using hGoal
  have hN : Γ ⊢[PRAAx] (le (bitSum B param N) idx ⋏ pos ≐ zero) ⋎
      (lt idx (bitSum B param N) ⋏ lt pos N ⋏ bitSum B param pos ≐ idx ⋏ inst2 B pos param ≐ one) := by
    have ha : Γ ⊢[PRAAx] le N N ⟶
        ((le (bitSum B param N) idx ⋏ pos ≐ zero) ⋎
          (lt idx (bitSum B param N) ⋏ lt pos N ⋏ bitSum B param pos ≐ idx ⋏
            inst2 B pos param ≐ one)) := by
      simpa only [pos, nthBitPos, invFm, p₁, N₁, i₁, Fm.subst_imp, Fm.subst_or, Fm.subst_and,
        subst_le, subst_lt, Fm.subst_eq, subst_bitSum, subst_nthBitPrefix, subst_inst2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero, subst_one] using hall.allE N
    exact Prf.impE ha (le_refl N)
  exact .orE hN (.botE _ (lt_irrefl idx Fm.bot (lt_of_lt_of_le hidx.wk Prf.hyp0.andE₁))) Prf.hyp0.andE₂

theorem nthBitPos_strict_mono (B : PTm 2) (param N idx₁ idx₂ : PTm n)
    (hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (h12 : Γ ⊢[PRAAx] lt idx₁ idx₂) (h2N : Γ ⊢[PRAAx] lt idx₂ (bitSum B param N)) :
    Γ ⊢[PRAAx] lt (nthBitPos B param N idx₁) (nthBitPos B param N idx₂) := by
  have hs1 := nthBitPos_spec B param N idx₁ hbits (ipra_lt_trans h12 h2N)
  have hs2 := nthBitPos_spec B param N idx₂ hbits h2N
  refine .orE (lt_or_le (nthBitPos B param N idx₁) (nthBitPos B param N idx₂)) Prf.hyp0 ?_
  let Δ := le (nthBitPos B param N idx₂) (nthBitPos B param N idx₁) :: Γ
  have hle : Δ ⊢[PRAAx] le (bitSum B param (nthBitPos B param N idx₂))
      (bitSum B param (nthBitPos B param N idx₁)) :=
    bitSum_mono B param (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have hbad : Δ ⊢[PRAAx] le idx₂ idx₁ :=
    le_congr hs2.andE₂.andE₁.wk hs1.andE₂.andE₁.wk hle
  exact .botE _ (lt_irrefl idx₁ Fm.bot (lt_of_lt_of_le h12.wk hbad))

private def goodUnitBase : PTm 1 := one
private def goodUnitStep (B : PTm 2) : PTm 3 :=
  let t := var 0; let acc := var 1; let param := var 2
  condVal (isLt acc t) acc (condVal (isEq t zero) one (condVal (isEq (inst2 B t param) zero) t (succ t)))

def goodUnitPrefix (B : PTm 2) (param t : PTm n) : PTm n :=
  ap2 (rec2 goodUnitBase (goodUnitStep B)) t param

def firstGoodUnit (B : PTm 2) (param N : PTm n) : PTm n :=
  goodUnitPrefix B param N

@[simp] theorem subst_goodUnitPrefix {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param t : PTm n) :
    Syn.subst σ (goodUnitPrefix B param t) = goodUnitPrefix B (Syn.subst σ param) (Syn.subst σ t) := by
  simp only [goodUnitPrefix, subst_ap2]

@[simp] theorem subst_firstGoodUnit {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N : PTm n) :
    Syn.subst σ (firstGoodUnit B param N) = firstGoodUnit B (Syn.subst σ param) (Syn.subst σ N) :=
  subst_goodUnitPrefix σ B param N

private theorem goodUnitPrefix_zero (B : PTm 2) (param : PTm n) :
    Γ ⊢[PRAAx] goodUnitPrefix B param zero ≐ one :=
  (rec2_zero (Γ := Γ) goodUnitBase (goodUnitStep B) param).eqTrans (by
    simp only [goodUnitBase, subst_one]; exact .eqRefl one)

private theorem goodUnitPrefix_succ (B : PTm 2) (param t : PTm n) :
    Γ ⊢[PRAAx] goodUnitPrefix B param (succ t) ≐
      condVal (isLt (goodUnitPrefix B param t) t) (goodUnitPrefix B param t)
        (condVal (isEq t zero) one (condVal (isEq (inst2 B t param) zero) t (succ t))) := by
  simpa only [goodUnitPrefix, goodUnitStep, subst_condVal, subst_isLt, subst_isEq, subst_inst2,
    PTm.subst_succ, PTm.subst_zero, subst_one, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using
    rec2_succ (Γ := Γ) goodUnitBase (goodUnitStep B) t param

theorem firstGoodUnit_spec (B : PTm 2) (param N : PTm n)
    (hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (hroom : Γ ⊢[PRAAx] lt (bitSum B param N + one) N) :
    let u := firstGoodUnit B param N
    Γ ⊢[PRAAx] le one u ⋏ lt u N ⋏ inst2 B u param ≐ zero := by
  intro u
  have h1N : Γ ⊢[PRAAx] le one N :=
    le_trans (le_add_left one (bitSum B param N)) (le_of_lt hroom)
  let p₁ := Syn.shift param; let N₁ := Syn.shift N
  let invB : BFm (n + 1) :=
    BFm.imp (BFm.le (var 0) N₁)
      (BFm.imp (BFm.le one (var 0))
        (BFm.or
          (BFm.and (BFm.eq (goodUnitPrefix B p₁ (var 0)) (var 0)) (BFm.le (var 0) (bitSum B p₁ (var 0) + one)))
          (BFm.and (BFm.le one (goodUnitPrefix B p₁ (var 0)))
            (BFm.and (BFm.lt (goodUnitPrefix B p₁ (var 0)) (var 0))
              (BFm.eq (inst2 B (goodUnitPrefix B p₁ (var 0)) p₁) zero)))))
  let invFm : Fm PTm (n + 1) :=
    le (var 0) N₁ ⟶ le one (var 0) ⟶
      (goodUnitPrefix B p₁ (var 0) ≐ var 0 ⋏ le (var 0) (bitSum B p₁ (var 0) + one)) ⋎
      (le one (goodUnitPrefix B p₁ (var 0)) ⋏ lt (goodUnitPrefix B p₁ (var 0)) (var 0) ⋏
        inst2 B (goodUnitPrefix B p₁ (var 0)) p₁ ≐ zero)
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI (.impI ?_)
      let Δ0 : List (Fm PTm n) :=
        (le one (var 0)).subst (Syn.inst zero) :: (le (var 0) N₁).subst (Syn.inst zero) :: Γ
      have h10 : Δ0 ⊢[PRAAx] le one zero := by
        have h : Δ0 ⊢[PRAAx] (le one (var 0)).subst (Syn.inst zero) := Prf.hyp0
        simp only [subst_le, subst_one, Syn.subst_var, Syn.inst_zero, PTm.subst_zero] at h
        exact h
      exact .botE _ (lt_irrefl zero Fm.bot h10)
    · refine .impI (.impI ?_)
      let Δ := le one (succ (var 0)) :: le (succ (var 0)) N₁ :: invFm :: Γ.map Fm.shift
      have hsucc := goodUnitPrefix_succ (Γ := Δ) B p₁ (var 0)
      have hbs := bitSum_succ (Γ := Δ) B p₁ (var 0)
      have hGoal : Δ ⊢[PRAAx]
          (goodUnitPrefix B p₁ (succ (var 0)) ≐ succ (var 0) ⋏
            le (succ (var 0)) (bitSum B p₁ (succ (var 0)) + one)) ⋎
          (le one (goodUnitPrefix B p₁ (succ (var 0))) ⋏
            lt (goodUnitPrefix B p₁ (succ (var 0))) (succ (var 0)) ⋏
            inst2 B (goodUnitPrefix B p₁ (succ (var 0))) p₁ ≐ zero) := by
        refine .orE (zero_or_succ (var 0)) ?_ ?_
        · let Δ₀ := (var 0 ≐ zero) :: Δ
          have hp1 : Δ₀ ⊢[PRAAx] goodUnitPrefix B p₁ (var 0) ≐ one :=
            (congrAp2 (rec2 goodUnitBase (goodUnitStep B)) Prf.hyp0 (.eqRefl p₁)).eqTrans
              (goodUnitPrefix_zero B p₁)
          have his0 : Δ₀ ⊢[PRAAx] isLt (goodUnitPrefix B p₁ (var 0)) (var 0) ≐ zero :=
            isLt_of_le (le_congr Prf.hyp0.eqSymm hp1.eqSymm (zero_le one))
          have hstep : Δ₀ ⊢[PRAAx] goodUnitPrefix B p₁ (succ (var 0)) ≐ succ (var 0) :=
            hsucc.wk.eqTrans ((condVal_zero his0).eqTrans ((condVal_one (isEq_of_eq Prf.hyp0)).eqTrans
              (congrSucc Prf.hyp0).eqSymm))
          have hle1 : Δ₀ ⊢[PRAAx] le (succ (var 0)) (bitSum B p₁ (succ (var 0)) + one) :=
            le_congr (congrSucc Prf.hyp0).eqSymm (.eqRefl _) (le_add_left one _)
          exact .orI₁ (.andI hstep hle1)
        · let Δp := (var 0 ≐ succ (PTm.pred (var 0))) :: Δ
          have htPos : Δp ⊢[PRAAx] le one (var 0) := Order.zero_lt_of_eq_succ Prf.hyp0
          have hltN : Δp ⊢[PRAAx] lt (var 0) N₁ := Prf.hyp0.wk.wk
          have hih := Prf.impE (Prf.impE (Prf.hyp1.wk.wk : Δp ⊢[PRAAx] invFm) (le_of_lt hltN)) htPos
          have hbt : Δp ⊢[PRAAx] (inst2 B (var 0) p₁ ≐ zero) ⋎ (inst2 B (var 0) p₁ ≐ one) := by
            have hs : Δp ⊢[PRAAx] .all (lt (var 0) (Syn.shift N₁) ⟶
                (inst2 B (var 0) (Syn.shift p₁) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift p₁) ≐ one)) := by
              simpa only [Δp, Δ, p₁, N₁, Fm.shift, Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq,
                subst_lt, subst_inst2, PTm.subst_zero, subst_one, Syn.subst_var, Syn.up_zero,
                subst_up_shift, subst_succ_eq_shift] using hbits.shift.wk.wk.wk.wk
            have ha : Δp ⊢[PRAAx] lt (var 0) N₁ ⟶
                (inst2 B (var 0) p₁ ≐ zero) ⋎ (inst2 B (var 0) p₁ ≐ one) := by
              simpa only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_inst2, PTm.subst_zero,
                subst_one, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hs.allE (var 0)
            exact Prf.impE ha hltN
          have hne0 : Δp ⊢[PRAAx] neg (var 0 ≐ zero) := ipra_ne_of_gt htPos
          refine .orE hih ?_ ?_
          · let Δ₁ := (goodUnitPrefix B p₁ (var 0) ≐ var 0 ⋏ le (var 0) (bitSum B p₁ (var 0) + one)) :: Δp
            have hft : Δ₁ ⊢[PRAAx] goodUnitPrefix B p₁ (var 0) ≐ var 0 := Prf.hyp0.andE₁
            have hbound : Δ₁ ⊢[PRAAx] le (var 0) (bitSum B p₁ (var 0) + one) := Prf.hyp0.andE₂
            have hnotlt : Δ₁ ⊢[PRAAx] isLt (goodUnitPrefix B p₁ (var 0)) (var 0) ≐ zero :=
              isLt_of_le (le_of_eq_ipra hft.eqSymm)
            refine .orE hbt.wk ?_ ?_
            · let Δz := (inst2 B (var 0) p₁ ≐ zero) :: Δ₁
              have hstep : Δz ⊢[PRAAx] goodUnitPrefix B p₁ (succ (var 0)) ≐ var 0 :=
                hsucc.wk.wk.wk.eqTrans
                  ((condVal_zero hnotlt.wk).eqTrans
                    ((condVal_zero (isEq_of_ne hne0.wk.wk)).eqTrans (condVal_one (isEq_of_eq Prf.hyp0))))
              have h1 : Δz ⊢[PRAAx] le one (goodUnitPrefix B p₁ (succ (var 0))) :=
                le_congr (.eqRefl one) hstep.eqSymm htPos.wk.wk
              have h2 : Δz ⊢[PRAAx] lt (goodUnitPrefix B p₁ (succ (var 0))) (succ (var 0)) :=
                lt_congr hstep.eqSymm (.eqRefl _) (ipra_lt_succ_self (var 0))
              have h3 : Δz ⊢[PRAAx] inst2 B (goodUnitPrefix B p₁ (succ (var 0))) p₁ ≐ zero :=
                (congrInst2 B hstep (.eqRefl p₁)).eqTrans Prf.hyp0
              exact .orI₂ (.andI h1 (.andI h2 h3))
            · let Δo := (inst2 B (var 0) p₁ ≐ one) :: Δ₁
              have hstep : Δo ⊢[PRAAx] goodUnitPrefix B p₁ (succ (var 0)) ≐ succ (var 0) :=
                hsucc.wk.wk.wk.eqTrans
                  ((condVal_zero hnotlt.wk).eqTrans
                    ((condVal_zero (isEq_of_ne hne0.wk.wk)).eqTrans
                      (condVal_zero (isEq_of_ne (ipra_ne_of_gt
                        (lt_congr (.eqRefl zero) Prf.hyp0.eqSymm (zero_lt_succ zero)))))))
              have hle' : Δo ⊢[PRAAx] le (succ (var 0)) (bitSum B p₁ (succ (var 0)) + one) := by
                have hsum1 : Δo ⊢[PRAAx] bitSum B p₁ (succ (var 0)) + one ≐ (bitSum B p₁ (var 0) + one) + one :=
                  (congrAdd (hbs.wk.wk.wk.eqTrans (congrAdd (.eqRefl _) Prf.hyp0)) (.eqRefl one)).eqTrans
                    ((add_assoc _ _ _).eqTrans ((congrAdd (.eqRefl _) (add_comm one one)).eqTrans (add_assoc _ _ _).eqSymm))
                exact le_congr (ipra_add_one (var 0)) hsum1.eqSymm (add_le_add_right one hbound.wk)
              exact .orI₁ (.andI hstep hle')
          · let Δ₂ := (le one (goodUnitPrefix B p₁ (var 0)) ⋏
                lt (goodUnitPrefix B p₁ (var 0)) (var 0) ⋏
                inst2 B (goodUnitPrefix B p₁ (var 0)) p₁ ≐ zero) :: Δp
            have h1 : Δ₂ ⊢[PRAAx] le one (goodUnitPrefix B p₁ (var 0)) := Prf.hyp0.andE₁
            have h2 : Δ₂ ⊢[PRAAx] lt (goodUnitPrefix B p₁ (var 0)) (var 0) := Prf.hyp0.andE₂.andE₁
            have h3 : Δ₂ ⊢[PRAAx] inst2 B (goodUnitPrefix B p₁ (var 0)) p₁ ≐ zero := Prf.hyp0.andE₂.andE₂
            have hstep : Δ₂ ⊢[PRAAx] goodUnitPrefix B p₁ (succ (var 0)) ≐ goodUnitPrefix B p₁ (var 0) :=
              hsucc.wk.wk.eqTrans (condVal_one (isLt_of_lt h2))
            have h1' : Δ₂ ⊢[PRAAx] le one (goodUnitPrefix B p₁ (succ (var 0))) :=
              le_congr (.eqRefl one) hstep.eqSymm h1
            have h2' : Δ₂ ⊢[PRAAx] lt (goodUnitPrefix B p₁ (succ (var 0))) (succ (var 0)) :=
              lt_congr hstep.eqSymm (.eqRefl _) (ipra_lt_trans h2 (ipra_lt_succ_self (var 0)))
            have h3' : Δ₂ ⊢[PRAAx] inst2 B (goodUnitPrefix B p₁ (succ (var 0))) p₁ ≐ zero :=
              (congrInst2 B hstep (.eqRefl p₁)).eqTrans h3
            exact .orI₂ (.andI h1' (.andI h2' h3'))
      simpa only [invFm, p₁, N₁, Fm.subst_imp, Fm.subst_or, Fm.subst_and, subst_le, subst_lt,
        Fm.subst_eq, subst_bitSum, subst_goodUnitPrefix, subst_inst2, PTm.subst_add,
        PTm.subst_zero, PTm.subst_succ, subst_one, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift] using hGoal
  have hN : Γ ⊢[PRAAx] (u ≐ N ⋏ le N (bitSum B param N + one)) ⋎
      (le one u ⋏ lt u N ⋏ inst2 B u param ≐ zero) := by
    have ha : Γ ⊢[PRAAx] le N N ⟶ le one N ⟶
        ((u ≐ N ⋏ le N (bitSum B param N + one)) ⋎
          (le one u ⋏ lt u N ⋏ inst2 B u param ≐ zero)) := by
      simpa only [u, firstGoodUnit, invFm, p₁, N₁, Fm.subst_imp, Fm.subst_or, Fm.subst_and,
        subst_le, subst_lt, Fm.subst_eq, subst_bitSum, subst_goodUnitPrefix, subst_inst2,
        PTm.subst_add, PTm.subst_zero, subst_one, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hall.allE N
    exact Prf.impE (Prf.impE ha (le_refl N)) h1N
  exact .orE hN (.botE _ (lt_irrefl N Fm.bot
    (lt_of_le_of_lt (Prf.hyp0 : ((u ≐ N ⋏ le N (bitSum B param N + one)) :: Γ) ⊢[PRAAx] _).andE₂ hroom.wk)))
    Prf.hyp0

/-- Bad residue bit: `1` iff `charMat a U m` has `p ∣ det` (including `det = 0`), `0` iff `det` is a `p`-unit. -/
def badResidueBit (p U m a : PTm n) : PTm n :=
  let d := determinant (charMat a U m) m
  condVal (isEq (zabs (numeratorOf d)) zero) one (condVal (isLt zero (natVal p d)) one zero)

ipra_subst badResidueBit [subst_condVal, subst_isEq, subst_isLt, subst_zabs, subst_numeratorOf,
  subst_determinant, subst_charMat, subst_natVal, ConciseIPRA.PTm.subst_zero, subst_one]

theorem badResidueBit_congr {p p' U U' m m' a a' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hU : Γ ⊢[PRAAx] U ≐ U')
    (hm : Γ ⊢[PRAAx] m ≐ m') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] badResidueBit p U m a ≐ badResidueBit p' U' m' a' := by
  ipra_congr (badResidueBit (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hp, hU, hm, ha]

theorem badResidueBit_zero_or_one (p U m a : PTm n) :
    Γ ⊢[PRAAx] (badResidueBit p U m a ≐ zero) ⋎ (badResidueBit p U m a ≐ one) := by
  let d := determinant (charMat a U m) m
  refine .orE (isEq_cases (zabs (numeratorOf d)) zero) ?_ ?_
  · refine .orE (isLt_cases zero (natVal p d)) ?_ ?_
    · exact .orI₁ ((condVal_zero Prf.hyp0.wk).eqTrans (condVal_zero Prf.hyp0))
    · exact .orI₂ ((condVal_zero Prf.hyp0.wk).eqTrans (condVal_one Prf.hyp0))
  · exact .orI₂ (condVal_one Prf.hyp0)

theorem badResidueBit_zero_imp (p U m a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m)
    (h0 : Γ ⊢[PRAAx] badResidueBit p U m a ≐ zero) :
    Γ ⊢[PRAAx] nonzero (determinant (charMat a U m) m) ⋏
      ZT.eq (value p (determinant (charMat a U m) m)) (ZT.ofNat zero) := by
  let d := determinant (charMat a U m) m
  have hdInt : Γ ⊢[PRAAx] integral p d :=
    determinant_integral p (charMat a U m) m hp
      (integralMatrix_of_integralRect (integralRect_charMat p a U m hp hU))
  refine .orE (zero_or_succ (zabs (numeratorOf d))) ?_ ?_
  · have hb1 : ((zabs (numeratorOf d) ≐ zero) :: Γ) ⊢[PRAAx] badResidueBit p U m a ≐ one :=
      condVal_one (isEq_of_eq Prf.hyp0)
    exact .botE _ (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) (hb1.eqSymm.eqTrans h0.wk) (zero_lt_succ zero)))
  · let Δ := (zabs (numeratorOf d) ≐ succ (PTm.pred (zabs (numeratorOf d)))) :: Γ
    have hnz : Δ ⊢[PRAAx] nonzero d := Order.zero_lt_of_eq_succ Prf.hyp0
    have hnv : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p d)) (value p d) :=
      natVal_eq_value p d hp.wk hdInt.wk hnz
    refine .orE (zero_or_succ (natVal p d)) ?_ ?_
    · have hv0 : ((natVal p d ≐ zero) :: Δ) ⊢[PRAAx] ZT.eq (value p d) (ZT.ofNat zero) :=
        zt_eq_trans (zt_eq_symm hnv.wk)
          (ZT.derive (by rw [ZT.toZ_ofNat, ZT.toZ_ofNat, natEq Prf.hyp0]))
      exact .andI hnz.wk hv0
    · have hb1 : ((natVal p d ≐ succ (PTm.pred (natVal p d))) :: Δ) ⊢[PRAAx] badResidueBit p U m a ≐ one :=
        (condVal_zero (isEq_of_ne (ipra_ne_of_gt hnz.wk))).eqTrans
          (condVal_one (isLt_of_lt (Order.zero_lt_of_eq_succ Prf.hyp0)))
      exact .botE _ (lt_irrefl zero Fm.bot
        (lt_congr (.eqRefl zero) (hb1.eqSymm.eqTrans h0.wk.wk) (zero_lt_succ zero)))

theorem badResidueBit_one_imp (p U m a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m)
    (h1 : Γ ⊢[PRAAx] badResidueBit p U m a ≐ one) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (determinant (charMat a U m) m) := by
  let d := determinant (charMat a U m) m
  have hdInt : Γ ⊢[PRAAx] integral p d :=
    determinant_integral p (charMat a U m) m hp
      (integralMatrix_of_integralRect (integralRect_charMat p a U m hp hU))
  refine .orE (zero_or_succ (zabs (numeratorOf d))) ?_ ?_
  · exact atLeast_of_rationalEq_zero p d (ZT.ofNat one) (rationalEq_zero_of_zabs_eq_zero Prf.hyp0)
  · let Δ := (zabs (numeratorOf d) ≐ succ (PTm.pred (zabs (numeratorOf d)))) :: Γ
    have hnz : Δ ⊢[PRAAx] nonzero d := Order.zero_lt_of_eq_succ Prf.hyp0
    have hnv : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p d)) (value p d) :=
      natVal_eq_value p d hp.wk hdInt.wk hnz
    refine .orE (zero_or_succ (natVal p d)) ?_ ?_
    · have hb0 : ((natVal p d ≐ zero) :: Δ) ⊢[PRAAx] badResidueBit p U m a ≐ zero :=
        (condVal_zero (isEq_of_ne (ipra_ne_of_gt hnz.wk))).eqTrans
          (condVal_zero (isLt_of_le (le_of_eq_ipra Prf.hyp0)))
      exact .botE _ (lt_irrefl zero Fm.bot
        (lt_congr (.eqRefl zero) (h1.wk.wk.eqSymm.eqTrans hb0) (zero_lt_succ zero)))
    · have hle1 : ((natVal p d ≐ succ (PTm.pred (natVal p d))) :: Δ) ⊢[PRAAx] le one (natVal p d) :=
        Order.zero_lt_of_eq_succ Prf.hyp0
      refine .impI ?_
      exact zle_congr (zt_eq_refl _) hnv.wk.wk (zle_ofNat_le hle1.wk)

theorem badResidueBit_zero_of_unit (p U m a : PTm n)
    (hunit : Γ ⊢[PRAAx] nonzero (determinant (charMat a U m) m) ⋏
      ZT.eq (value p (determinant (charMat a U m) m)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] badResidueBit p U m a ≐ zero := by
  have hnv0 := natVal_zero_of_value_zero hunit.andE₂
  exact (condVal_zero (isEq_of_ne (ipra_ne_of_gt hunit.andE₁))).eqTrans
    (condVal_zero (isLt_of_le (le_of_eq_ipra hnv0)))

theorem charMat_unimodular_of_good (p a U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m)
    (hgood : Γ ⊢[PRAAx] badResidueBit p U m a ≐ zero) :
    Γ ⊢[PRAAx] unimodular p (charMat a U m) (localSmithInv p (charMat a U m) m) m := by
  have hunit := badResidueBit_zero_imp p U m a hp hU hgood
  exact unimodular_of_det_val_zero p (charMat a U m) m hp
    (integralRect_charMat p a U m hp hU) hunit.andE₁ hunit.andE₂

theorem badResidueBit_dim_zero (p a U : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] badResidueBit p U zero a ≐ zero :=
  badResidueBit_zero_of_unit p U zero a (determinant_size_zero p (charMat a U zero) hp)

/-- Binary body for `badResidueBit` taking `param = pairT p (pairT U m)`. -/
def badResidueBody : PTm 2 :=
  let a := var 0; let p := fstT (var 1); let U := fstT (sndT (var 1)); let m := sndT (sndT (var 1))
  badResidueBit p U m a

def badResidueParam (p U m : PTm n) : PTm n := pairT p (pairT U m)
ipra_subst badResidueParam [subst_pairT]

private theorem badResidueParam_unpack (p U m : PTm n) :
    Γ ⊢[PRAAx] fstT (badResidueParam p U m) ≐ p ⋏
      fstT (sndT (badResidueParam p U m)) ≐ U ⋏
      sndT (sndT (badResidueParam p U m)) ≐ m := by
  have s1 : Γ ⊢[PRAAx] sndT (badResidueParam p U m) ≐ pairT U m := snd_pair p (pairT U m)
  exact .andI (fst_pair p _)
    (.andI ((congrFst s1).eqTrans (fst_pair U m)) ((congrSnd s1).eqTrans (snd_pair U m)))

theorem badResidueBody_at (p U m a : PTm n) :
    Γ ⊢[PRAAx] inst2 badResidueBody a (badResidueParam p U m) ≐ badResidueBit p U m a := by
  have u := badResidueParam_unpack (Γ := Γ) p U m
  simp only [badResidueBody, inst2, subst_badResidueBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact badResidueBit_congr u.andE₁ u.andE₂.andE₁ u.andE₂.andE₂ (.eqRefl a)

/-- Number of bad residues `a < N` for `charMat a U m` modulo `p`. -/
def badResidueCount (p U m N : PTm n) : PTm n :=
  bitSum badResidueBody (badResidueParam p U m) N

ipra_subst badResidueCount [subst_bitSum, subst_badResidueParam]

theorem badResidueCount_zero (p U m : PTm n) :
    Γ ⊢[PRAAx] badResidueCount p U m zero ≐ zero :=
  bitSum_zero badResidueBody _

theorem badResidueCount_succ (p U m t : PTm n) :
    Γ ⊢[PRAAx] badResidueCount p U m (succ t) ≐
      badResidueCount p U m t + badResidueBit p U m t :=
  (bitSum_succ badResidueBody _ t).eqTrans (congrAdd (.eqRefl _) (badResidueBody_at p U m t))

theorem badResidueCount_mono (p U m : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (badResidueCount p U m a) (badResidueCount p U m b) :=
  bitSum_mono badResidueBody _ hab

theorem badResidueCount_dim_zero (p U N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] badResidueCount p U zero N ≐ zero := by
  refine bitSum_zero_of_all_zero badResidueBody _ N (.allI (.impI ?_))
  let p₁ := Syn.shift p; let U₁ := Syn.shift U
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have h1 := (badResidueBody_at (Γ := Δ) p₁ U₁ zero (var 0)).eqTrans (badResidueBit_dim_zero p₁ (var 0) U₁ hp₁)
  simpa only [Δ, p₁, U₁, Syn.shift, subst_badResidueParam, PTm.subst_zero] using h1

/-- Increasing enumeration of bad residues `0 ≤ a_0 < a_1 < ⋯ < N`. -/
def nthBadResidue (p U m N idx : PTm n) : PTm n :=
  nthBitPos badResidueBody (badResidueParam p U m) N idx

ipra_subst nthBadResidue [subst_nthBitPos, subst_badResidueParam]

theorem nthBadResidue_spec (p U m N idx : PTm n)
    (hidx : Γ ⊢[PRAAx] lt idx (badResidueCount p U m N)) :
    let a := nthBadResidue p U m N idx
    Γ ⊢[PRAAx] lt a N ⋏ badResidueCount p U m a ≐ idx ⋏ badResidueBit p U m a ≐ one := by
  intro a
  have hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐ zero) ⋎
      (inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐ one)) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let U₁ := Syn.shift U; let m₁ := Syn.shift m
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hbody := badResidueBody_at (Γ := Δ) p₁ U₁ m₁ (var 0)
    have hc := badResidueBit_zero_or_one (Γ := Δ) p₁ U₁ m₁ (var 0)
    have hres : Δ ⊢[PRAAx] (inst2 badResidueBody (var 0) (badResidueParam p₁ U₁ m₁) ≐ zero) ⋎
        (inst2 badResidueBody (var 0) (badResidueParam p₁ U₁ m₁) ≐ one) :=
      .orE hc (.orI₁ (hbody.wk.eqTrans Prf.hyp0)) (.orI₂ (hbody.wk.eqTrans Prf.hyp0))
    simpa only [Δ, p₁, U₁, m₁, Syn.shift, subst_badResidueParam] using hres
  have hs := nthBitPos_spec badResidueBody (badResidueParam p U m) N idx hbits hidx
  have hbit1 : Γ ⊢[PRAAx] badResidueBit p U m a ≐ one :=
    (badResidueBody_at p U m a).eqSymm.eqTrans hs.andE₂.andE₂
  exact .andI hs.andE₁ (.andI hs.andE₂.andE₁ hbit1)

theorem nthBadResidue_strict_mono (p U m N idx₁ idx₂ : PTm n)
    (h12 : Γ ⊢[PRAAx] lt idx₁ idx₂) (h2N : Γ ⊢[PRAAx] lt idx₂ (badResidueCount p U m N)) :
    Γ ⊢[PRAAx] lt (nthBadResidue p U m N idx₁) (nthBadResidue p U m N idx₂) := by
  have hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐ zero) ⋎
      (inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐ one)) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let U₁ := Syn.shift U; let m₁ := Syn.shift m
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hbody := badResidueBody_at (Γ := Δ) p₁ U₁ m₁ (var 0)
    have hc := badResidueBit_zero_or_one (Γ := Δ) p₁ U₁ m₁ (var 0)
    have hres : Δ ⊢[PRAAx] (inst2 badResidueBody (var 0) (badResidueParam p₁ U₁ m₁) ≐ zero) ⋎
        (inst2 badResidueBody (var 0) (badResidueParam p₁ U₁ m₁) ≐ one) :=
      .orE hc (.orI₁ (hbody.wk.eqTrans Prf.hyp0)) (.orI₂ (hbody.wk.eqTrans Prf.hyp0))
    simpa only [Δ, p₁, U₁, m₁, Syn.shift, subst_badResidueParam] using hres
  exact nthBitPos_strict_mono badResidueBody (badResidueParam p U m) N idx₁ idx₂ hbits h12 h2N

/-! ## Section 2: Smith Last-Row Eigenvector Extraction -/

private theorem matMul_isDiag_left (S B m K i j : PTm n)
    (hS : Γ ⊢[PRAAx] isDiagMat S m) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul S B m m K) i j) (multiply (cell S i i) (cell B i j)) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody i (scalarData (matrix S m m) (matrix B m K) i j) ≐
      embed (multiply (cell S i i) (cell B i j)) :=
    (scalar_body_at (Γ := Γ) (matrix S m m) (matrix B m K) i j i).eqTrans
      ((qmul_congr (matrix_lookup S m m i i hi hi) (matrix_lookup B m K i j hi hj)).eqTrans
        (embed_multiply (cell S i i) (cell B i j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix S m m) (matrix B m K) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let S₁ := Syn.shift S; let B₁ := Syn.shift B; let m₁ := Syn.shift m
    let K₁ := Syn.shift K; let i₁ := Syn.shift i; let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ i₁) :: lt k m₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ m₁ := by
      simpa only [Δ, i₁, m₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
    have hS₁ : Δ ⊢[PRAAx] isDiagMat S₁ m₁ := by
      simpa only [Δ, S₁, m₁, Fm.shift, RationalLocalSmith.subst_isDiagMat, Syn.shift] using hS.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (i₁ ≐ k) :=
      .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ i₁)).wk Prf.hyp0.eqSymm)
    have hS0 : Δ ⊢[PRAAx] cell (matrix S₁ m₁ m₁) i₁ k ≐ qzero :=
      (matrix_lookup S₁ m₁ m₁ i₁ k hi₁ Prf.hyp1).eqTrans
        (((embed_eq_iff (cell S₁ i₁ k) scalarZero).iffMpr
          (isDiagMat_at hS₁ hi₁ Prf.hyp1 hne)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix S₁ m₁ m₁) (matrix B₁ m₁ K₁) i₁ j₁ k
    simpa only [Δ, S₁, B₁, m₁, K₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr hS0 (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum : Γ ⊢[PRAAx] scalarDot (matrix S m m) (matrix B m K) m i j ≐
      embed (multiply (cell S i i) (cell B i j)) :=
    qsum_single_term scalarBody m i (scalarData (matrix S m m) (matrix B m K) i j)
      (embed (multiply (cell S i i) (cell B i j))) hi (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding S B m m K i j hi hj).eqTrans hsum)

private theorem subst_diagValSum_pos {l : ℕ} (σ : Fin n → PTm l) (p A m : PTm n) :
    Syn.subst σ (diagValSum p A m).pos =
      (diagValSum (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m)).pos :=
  congrArg ZT.pos (subst_diagValSum σ p A m)

private theorem subst_diagValSum_neg {l : ℕ} (σ : Fin n → PTm l) (p A m : PTm n) :
    Syn.subst σ (diagValSum p A m).neg =
      (diagValSum (Syn.subst σ p) (Syn.subst σ A) (Syn.subst σ m)).neg :=
  congrArg ZT.neg (subst_diagValSum σ p A m)

private theorem diagValSum_zero_of_all_zero (p S m : PTm n)
    (hS : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      nonzero (cell (Syn.shift S) (var 0) (var 0)) ⋏
        ZT.eq (value (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))) (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (diagValSum p S m) (ZT.ofNat zero) := by
  let p₁ := Syn.shift p; let S₁ := Syn.shift S; let m₁ := Syn.shift m
  let invB : BFm (n + 1) :=
    BFm.imp (BFm.le (var 0) m₁)
      (BFm.eq (diagValSum p₁ S₁ (var 0)).pos (diagValSum p₁ S₁ (var 0)).neg)
  let invFm : Fm PTm (n + 1) :=
    le (var 0) m₁ ⟶ (diagValSum p₁ S₁ (var 0)).pos ≐ (diagValSum p₁ S₁ (var 0)).neg
  have hall : Γ ⊢[PRAAx] .all invFm := by
    refine induction_of_formula (P := invFm) invB rfl ?_ ?_
    · refine .impI ?_
      let Δ0 := (le (var 0) m₁).subst (Syn.inst zero) :: Γ
      have h0 : Δ0 ⊢[PRAAx] ZT.eq (diagValSum p S zero) (ZT.ofNat zero) :=
        ZT.derive (by simp only [toZ_diagValSum_zero, ZT.toZ_ofNat, Q.mk_zero, map_zero])
      have heq0 : Δ0 ⊢[PRAAx] (diagValSum p S zero).pos ≐ (diagValSum p S zero).neg :=
        (add_zero _).eqSymm.eqTrans (h0.eqTrans (zero_add _))
      simpa only [Δ0, invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, Fm.subst_eq,
        subst_diagValSum_pos, subst_diagValSum_neg, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, PTm.subst_zero] using heq0
    · refine .impI ?_
      let Δ := le (succ (var 0)) m₁ :: invFm :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) m₁ := Prf.hyp0
      have hih : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ S₁ (var 0)) (ZT.ofNat zero) :=
        ZT.derive (by
          have e := natEq (Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] invFm) (le_of_lt hlt))
          simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, _root_.sub_zero]
          linear_combination e)
      have hcell : Δ ⊢[PRAAx] nonzero (cell S₁ (var 0) (var 0)) ⋏
          ZT.eq (value p₁ (cell S₁ (var 0) (var 0))) (ZT.ofNat zero) :=
        Prf.impE (hS.allOpen.wk.wk : Δ ⊢[PRAAx] _) hlt
      have hsucc : Δ ⊢[PRAAx] ZT.eq (diagValSum p₁ S₁ (succ (var 0))) (ZT.ofNat zero) := by
        apply ZT.derive
        rw [toZ_diagValSum_succ, ZT.toZ_eq hih, ZT.toZ_eq hcell.andE₂, ZT.toZ_ofNat, Q.mk_zero,
          map_zero, _root_.zero_add]
      have heqs : Δ ⊢[PRAAx] (diagValSum p₁ S₁ (succ (var 0))).pos ≐
          (diagValSum p₁ S₁ (succ (var 0))).neg :=
        (add_zero _).eqSymm.eqTrans (hsucc.eqTrans (zero_add _))
      simpa only [invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, Fm.subst_eq,
        subst_diagValSum_pos, subst_diagValSum_neg, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, PTm.subst_succ] using heqs
  have hfin : Γ ⊢[PRAAx] (diagValSum p S m).pos ≐ (diagValSum p S m).neg := by
    have ha : Γ ⊢[PRAAx] le m m ⟶ (diagValSum p S m).pos ≐ (diagValSum p S m).neg := by
      simpa only [invFm, p₁, S₁, m₁, Fm.subst_imp, subst_le, Fm.subst_eq,
        subst_diagValSum_pos, subst_diagValSum_neg, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hall.allE m
    exact Prf.impE ha (le_refl m)
  exact ZT.derive (by
    have e := natEq hfin
    simp only [ZT.toZ, ZT.ofNat, Q.mk_zero, map_zero, _root_.sub_zero]
    linear_combination e)

theorem smith_last_diag_atLeast_one (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A m m) (hm : Γ ⊢[PRAAx] lt zero m)
    (hdet : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (determinant A m)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell (smithS p A m m) (PTm.pred m) (PTm.pred m)) := by
  let S := smithS p A m m
  let sLast := cell S (PTm.pred m) (PTm.pred m)
  have hSInt := local_smith_integral p A m m hp hA
  have hpm : Γ ⊢[PRAAx] lt (PTm.pred m) m := ipra_pred_lt_of_pos hm
  have hsLastInt : Γ ⊢[PRAAx] integral p sLast := integralRect_at hSInt hpm hpm
  refine .orE (zero_or_succ (zabs (numeratorOf sLast))) ?_ ?_
  · exact atLeast_of_rationalEq_zero p sLast (ZT.ofNat one) (rationalEq_zero_of_zabs_eq_zero Prf.hyp0)
  · let Δ := (zabs (numeratorOf sLast) ≐ succ (PTm.pred (zabs (numeratorOf sLast)))) :: Γ
    have hnzLast : Δ ⊢[PRAAx] nonzero sLast := Order.zero_lt_of_eq_succ Prf.hyp0
    have hnv : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (natVal p sLast)) (value p sLast) :=
      natVal_eq_value p sLast hp.wk hsLastInt.wk hnzLast
    refine .orE (zero_or_succ (natVal p sLast)) ?_ ?_
    · let Δ₀ := (natVal p sLast ≐ zero) :: Δ
      have hvLast0 : Δ₀ ⊢[PRAAx] ZT.eq (value p sLast) (ZT.ofNat zero) :=
        zt_eq_trans (zt_eq_symm hnv.wk)
          (ZT.derive (by rw [ZT.toZ_ofNat, ZT.toZ_ofNat, natEq Prf.hyp0]))
      have hAllDiag : Δ₀ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
          nonzero (cell (Syn.shift S) (var 0) (var 0)) ⋏
            ZT.eq (value (Syn.shift p) (cell (Syn.shift S) (var 0) (var 0))) (ZT.ofNat zero)) := by
        refine .allI (.impI ?_)
        let p₁ := Syn.shift p; let A₁ := Syn.shift A; let m₁ := Syn.shift m
        let S₁ := smithS p₁ A₁ m₁ m₁; let sLast₁ := cell S₁ (PTm.pred m₁) (PTm.pred m₁)
        let Δ' := lt (var 0) m₁ :: Δ₀.map Fm.shift
        have hp₁ : Δ' ⊢[PRAAx] prime p₁ := by
          simpa only [Δ', p₁, Fm.shift, subst_prime, Syn.shift] using hp.wk.wk.shift.wk
        have hA₁ : Δ' ⊢[PRAAx] integralRect p₁ A₁ m₁ m₁ := by
          simpa only [Δ', p₁, A₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hA.wk.wk.shift.wk
        have hS₁Int := local_smith_integral p₁ A₁ m₁ m₁ hp₁ hA₁
        have hm₁ : Δ' ⊢[PRAAx] lt zero m₁ := by
          simpa only [Δ', m₁, Fm.shift, subst_lt, PTm.subst_zero, Syn.shift] using hm.wk.wk.shift.wk
        have hpm₁ : Δ' ⊢[PRAAx] lt (PTm.pred m₁) m₁ := ipra_pred_lt_of_pos hm₁
        have hlePred : Δ' ⊢[PRAAx] le (var 0) (PTm.pred m₁) :=
          Order.le_of_lt_succ (lt_congr (.eqRefl (var 0)) (ipra_pos_of_one_le hm₁) Prf.hyp0)
        have hdiv := local_smith_diag_div p₁ A₁ m₁ m₁ (var 0) (PTm.pred m₁) hp₁ hA₁
          (lt_congr (.eqRefl _) (minNat_self m₁).eqSymm Prf.hyp0)
          (lt_congr (.eqRefl _) (minNat_self m₁).eqSymm hpm₁) hlePred
        have hnzL₁ : Δ' ⊢[PRAAx] nonzero sLast₁ := by
          simpa only [Δ', sLast₁, sLast, S₁, S, p₁, A₁, m₁, Fm.shift, subst_nonzero, subst_cell,
            subst_smithS, PTm.subst_pred, Syn.shift] using (hnzLast.wk : Δ₀ ⊢[PRAAx] _).shift.wk
        have hvL0₁ : Δ' ⊢[PRAAx] ZT.eq (value p₁ sLast₁) (ZT.ofNat zero) := by
          simpa only [Δ', sLast₁, sLast, S₁, S, p₁, A₁, m₁, Fm.shift, ZT.subst_eq, subst_value,
            subst_cell, subst_smithS, PTm.subst_pred, ZT.subst_ofNat, PTm.subst_zero,
            Syn.shift] using hvLast0.shift.wk
        have hnzt : Δ' ⊢[PRAAx] nonzero (cell S₁ (var 0) (var 0)) := by
          refine .orE (zero_or_succ (zabs (numeratorOf (cell S₁ (var 0) (var 0))))) ?_
            (Order.zero_lt_of_eq_succ Prf.hyp0)
          have hrz := Prf.impE hdiv.andE₂.wk (rationalEq_zero_of_zabs_eq_zero Prf.hyp0)
          exact .botE _ (lt_irrefl zero Fm.bot
            (le_congr (.eqRefl one) (zabs_eq_zero_of_rationalEq_zero hrz) hnzL₁.wk))
        have hle0 : Δ' ⊢[PRAAx] zle (value p₁ (cell S₁ (var 0) (var 0))) (ZT.ofNat zero) :=
          zle_congr (zt_eq_refl _) hvL0₁ (Prf.impE hdiv.andE₁ hnzL₁)
        have hge0 : Δ' ⊢[PRAAx] zle (ZT.ofNat zero) (value p₁ (cell S₁ (var 0) (var 0))) :=
          Prf.impE (atLeast_zero_of_integral hp₁ (integralRect_at hS₁Int Prf.hyp0 Prf.hyp0)) hnzt
        have heq0 : Δ' ⊢[PRAAx] ZT.eq (value p₁ (cell S₁ (var 0) (var 0))) (ZT.ofNat zero) :=
          zle_antisymm hle0 hge0
        simpa only [Δ', S₁, S, p₁, A₁, m₁, Syn.shift, subst_smithS] using .andI hnzt heq0
      have hSnzAll : Δ₀ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
          nonzero (cell (Syn.shift S) (var 0) (var 0))) :=
        .allI (.impI (Prf.impE hAllDiag.allOpen.wk Prf.hyp0).andE₁)
      have hdetNz : Δ₀ ⊢[PRAAx] nonzero (determinant A m) :=
        (local_smith_square_nonzero_iff p A m hp.wk.wk hA.wk.wk).iffMpr hSnzAll
      have hdetVal := (local_smith_square_det_val p A m hp.wk.wk hA.wk.wk hdetNz).andE₂
      have hsum0 := diagValSum_zero_of_all_zero p S m hAllDiag
      have hdet0 : Δ₀ ⊢[PRAAx] ZT.eq (value p (determinant A m)) (ZT.ofNat zero) :=
        zt_eq_trans hdetVal hsum0
      have h1le0 := zle_congr (zt_eq_refl (ZT.ofNat one)) hdet0 (Prf.impE hdet.wk.wk hdetNz)
      exact .botE _ (lt_irrefl zero Fm.bot (le_of_zle_ofNat h1le0))
    · have hle1 : ((natVal p sLast ≐ succ (PTm.pred (natVal p sLast))) :: Δ) ⊢[PRAAx] le one (natVal p sLast) :=
        Order.zero_lt_of_eq_succ Prf.hyp0
      refine .impI ?_
      exact zle_congr (zt_eq_refl _) hnv.wk.wk (zle_ofNat_le hle1.wk)

theorem unimodular_row_not_peDiv (p L Linv k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] unimodular p L Linv k) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] neg (peDivRect p one (subMat L i zero one k) one k) := by
  refine .impI ?_
  let Δ := peDivRect p one (subMat L i zero one k) one k :: Γ
  let row := subMat L i zero one k
  let col := subMat Linv zero i k one
  have hle_i : Δ ⊢[PRAAx] le (i + one) k :=
    le_congr (ipra_add_one i).eqSymm (.eqRefl k) hi.wk
  have hcolInt : Δ ⊢[PRAAx] integralRect p col k one :=
    integralRect_subMat p Linv zero i k one k k
      (le_congr (zero_add k).eqSymm (.eqRefl k) (le_refl k)) hle_i hU.wk.andE₂.andE₁
  have hprodDiv : Δ ⊢[PRAAx] peDivRect p one (matMul row col one k one) one one :=
    peDivRect_matMul_right hp.wk Prf.hyp0 hcolInt
  have h1 : Δ ⊢[PRAAx] matEq (matMul row col one k one) (subMat (matMul L col k k one) i zero one one) one one :=
    matMul_subMat_rows L col i one k k one hle_i
  have h2 : Δ ⊢[PRAAx] matEq (matMul L col k k one) (subMat (matMul L Linv k k k) zero i k one) k one :=
    matMul_subMat_cols L Linv k k i one k hle_i
  have h3 : Δ ⊢[PRAAx] matEq (subMat (matMul L Linv k k k) zero i k one)
      (subMat (identityMat k) zero i k one) k one := by
    refine matEq_intro _ _ k one ?_
    let L₂ := Syn.shift (Syn.shift L); let Li₂ := Syn.shift (Syn.shift Linv)
    let i₂ := Syn.shift (Syn.shift i); let k₂ := Syn.shift (Syn.shift k)
    let Δ' := lt (var 0) one :: lt (var 1) k₂ :: Δ.map (Fm.shift ∘ Fm.shift)
    have hhi : Δ' ⊢[PRAAx] lt i₂ k₂ := by
      simpa only [Δ', i₂, k₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
        hi.wk.shift.shift.wk.wk
    have hMul : Δ' ⊢[PRAAx] matEq (matMul L₂ Li₂ k₂ k₂ k₂) (identityMat k₂) k₂ k₂ := by
      simpa only [Δ', L₂, Li₂, k₂, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
        subst_matMul, subst_identityMat, Syn.shift] using hU.wk.andE₂.andE₂.andE₁.shift.shift.wk.wk
    have h01 : Δ' ⊢[PRAAx] (var 0 : PTm (n + 2)) ≐ zero :=
      le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _)
    have hjc : Δ' ⊢[PRAAx] lt (i₂ + var 0) k₂ :=
      lt_congr ((congrAdd (.eqRefl i₂) h01).eqTrans (add_zero i₂)).eqSymm (.eqRefl k₂) hhi
    have hc1 := subMat_at (Γ := Δ') (matMul L₂ Li₂ k₂ k₂ k₂) zero i₂ k₂ one (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hc2 := subMat_at (Γ := Δ') (identityMat k₂) zero i₂ k₂ one (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hl := rationalEq_of_eq (hc1.eqTrans (cell_congr (.eqRefl _) (zero_add _) (.eqRefl _)))
    have hr := rationalEq_of_eq (hc2.eqTrans (cell_congr (.eqRefl _) (zero_add _) (.eqRefl _)))
    have hm := matEq_at hMul Prf.hyp1 hjc
    simpa only [Δ', L₂, Li₂, i₂, k₂, Syn.shift, subst_subMat, subst_matMul, subst_identityMat,
      PTm.subst_zero, subst_one] using rationalEq_trans hl (rationalEq_trans hm (rationalEq_symm hr))
  have hCellOne : Δ ⊢[PRAAx] rationalEq (cell (matMul row col one k one) zero zero) scalarOne := by
    have hA1 := matEq_at h1 (zero_lt_succ zero) (zero_lt_succ zero)
    have h12 : Δ ⊢[PRAAx] rationalEq (cell (matMul row col one k one) zero zero)
        (cell (matMul L col k k one) i zero) := by
      have c1 := subMat_at (Γ := Δ) (matMul L col k k one) i zero one one zero zero (zero_lt_succ zero) (zero_lt_succ zero)
      have c2 := cell_congr (Γ := Δ) (.eqRefl (matMul L col k k one)) (add_zero i) (zero_add zero)
      exact rationalEq_trans hA1 (rationalEq_of_eq (c1.eqTrans c2))
    have h23 := matEq_at (matEq_trans h2 h3) hi.wk (zero_lt_succ zero)
    have h3id : Δ ⊢[PRAAx] cell (subMat (identityMat k) zero i k one) i zero ≐ scalarOne := by
      have c1 := subMat_at (Γ := Δ) (identityMat k) zero i k one i zero hi.wk (zero_lt_succ zero)
      have c2 := cell_congr (Γ := Δ) (.eqRefl (identityMat k)) (zero_add i) (add_zero i)
      exact c1.eqTrans (c2.eqTrans (identityMat_diag k i i hi.wk hi.wk (.eqRefl i)))
    exact rationalEq_trans h12 (rationalEq_trans h23 (rationalEq_of_eq h3id))
  have hOneDiv := peDivRect_one_matMul_atLeast hp.wk hprodDiv hCellOne
  have hv1 := value_one (Γ := Δ) p hp.wk
  exact lt_irrefl zero Fm.bot (le_of_zle_ofNat (zle_congr (zt_eq_refl _) hv1.andE₂ (Prf.impE hOneDiv hv1.andE₁)))

/-- Left eigenvector row vector (`1 × m`) of `charMat a U m` modulo `p`. -/
def eigenRow (p a U m : PTm n) : PTm n :=
  subMat (smithL p (charMat a U m) m m) (PTm.pred m) zero one m

/-- Dual column (`m × 1`) paired with `eigenRow`: `eigenRow · eigenDualCol = I_1`. -/
def eigenDualCol (p a U m : PTm n) : PTm n :=
  subMat (smithLinv p (charMat a U m) m m) zero (PTm.pred m) m one

ipra_subst eigenRow [subst_subMat, subst_smithL, subst_charMat, PTm.subst_pred, PTm.subst_zero,
  subst_one]
ipra_subst eigenDualCol [subst_subMat, subst_smithLinv, subst_charMat, PTm.subst_pred, PTm.subst_zero,
  subst_one]

theorem bad_residue_left_eigenvector (p a U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) (hm : Γ ⊢[PRAAx] lt zero m)
    (hbad : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (determinant (charMat a U m) m)) :
    Γ ⊢[PRAAx] integralRect p (eigenRow p a U m) one m ⋏
      integralRect p (eigenDualCol p a U m) m one ⋏
      peDivRect p one
        (matSub (matMul (eigenRow p a U m) U one m m)
          (scaleMat (scalarOfNat a) (eigenRow p a U m) one m) one m) one m ⋏
      matEq (matMul (eigenRow p a U m) (eigenDualCol p a U m) one m one) (identityMat one) one one := by
  let A := charMat a U m
  let L := smithL p A m m
  let Linv := smithLinv p A m m
  let Rinv := smithRinv p A m m
  let S := smithS p A m m
  have hAInt := integralRect_charMat p a U m hp hU
  have hUniL := local_smith_unimodular_left p A m m hp hAInt
  have hUniR := local_smith_unimodular_right p A m m hp hAInt
  have hSInt := local_smith_integral p A m m hp hAInt
  have hFac := local_smith_factorization p A m m hp hAInt
  have hIsDiag := isDiagMat_smithS p A m hp hAInt
  have hsLast := smith_last_diag_atLeast_one p A m hp hAInt hm hbad
  have hpm_le : Γ ⊢[PRAAx] le (PTm.pred m + one) m :=
    le_of_eq_ipra (ipra_pred_add_one hm)
  have hpm : Γ ⊢[PRAAx] lt (PTm.pred m) m := ipra_pred_lt_of_pos hm
  have hRowInt : Γ ⊢[PRAAx] integralRect p (eigenRow p a U m) one m :=
    integralRect_subMat p L (PTm.pred m) zero one m m m hpm_le
      (le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)) hUniL.andE₁
  have hColInt : Γ ⊢[PRAAx] integralRect p (eigenDualCol p a U m) m one :=
    integralRect_subMat p Linv zero (PTm.pred m) m one m m
      (le_congr (zero_add m).eqSymm (.eqRefl m) (le_refl m)) hpm_le hUniL.andE₂.andE₁
  have hLA_eq_SR : Γ ⊢[PRAAx] matEq (matMul L A m m m) (matMul S Rinv m m m) m m := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left Rinv m m m hFac
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul L A m m m) (smithR p A m m) Rinv m m m m
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul L A m m m) m m m hUniR.andE₂.andE₂.andE₁
    have p4 : Γ ⊢[PRAAx] _ := matMul_id_right (matMul L A m m m) m m
    exact matEq_symm (matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4)))
  have hRowA_eq : Γ ⊢[PRAAx] matEq (matMul (eigenRow p a U m) A one m m)
      (subMat (matMul S Rinv m m m) (PTm.pred m) zero one m) one m := by
    have hr := matMul_subMat_rows L A (PTm.pred m) one m m m hpm_le
    refine matEq_trans hr (matEq_intro _ _ one m ?_)
    let L₁ := Syn.shift (Syn.shift L); let A₁ := Syn.shift (Syn.shift A)
    let S₁ := Syn.shift (Syn.shift S); let R₁ := Syn.shift (Syn.shift Rinv)
    let m₁ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) m₁ :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
    have hpm₁ : Δ ⊢[PRAAx] lt (PTm.pred m₁) m₁ := by
      simpa only [Δ, m₁, Fm.shift, List.map_map, Function.comp_apply, subst_lt, PTm.subst_pred,
        Syn.shift] using hpm.shift.shift.wk.wk
    have hEq₁ : Δ ⊢[PRAAx] matEq (matMul L₁ A₁ m₁ m₁ m₁) (matMul S₁ R₁ m₁ m₁ m₁) m₁ m₁ := by
      simpa only [Δ, L₁, A₁, S₁, R₁, m₁, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
        subst_matMul, Syn.shift] using hLA_eq_SR.shift.shift.wk.wk
    have h01 : Δ ⊢[PRAAx] (var 1 : PTm (n + 2)) ≐ zero := le_antisymm (Order.le_of_lt_succ Prf.hyp1) (zero_le _)
    have hir : Δ ⊢[PRAAx] lt (PTm.pred m₁ + var 1) m₁ :=
      lt_congr ((congrAdd (.eqRefl _) h01).eqTrans (add_zero _)).eqSymm (.eqRefl m₁) hpm₁
    have hhj : Δ ⊢[PRAAx] lt (zero + var 0) m₁ :=
      lt_congr (zero_add (var 0)).eqSymm (.eqRefl m₁) Prf.hyp0
    have c1 := subMat_at (Γ := Δ) (matMul L₁ A₁ m₁ m₁ m₁) (PTm.pred m₁) zero one m₁ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have c2 := subMat_at (Γ := Δ) (matMul S₁ R₁ m₁ m₁ m₁) (PTm.pred m₁) zero one m₁ (var 1) (var 0) Prf.hyp1 Prf.hyp0
    have hm := matEq_at hEq₁ hir hhj
    simpa only [Δ, L₁, A₁, S₁, R₁, m₁, Syn.shift, subst_subMat, subst_matMul, PTm.subst_pred,
      PTm.subst_zero, subst_one] using
      rationalEq_trans (rationalEq_of_eq c1) (rationalEq_trans hm (rationalEq_symm (rationalEq_of_eq c2)))
  have hRowA_div : Γ ⊢[PRAAx] peDivRect p one (matMul (eigenRow p a U m) A one m m) one m := by
    refine peDivRect_congr_matEq hp hRowA_eq (peDivRect_intro_atLeast p one _ one m hp ?_)
    let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
    let m₂ := Syn.shift (Syn.shift m); let S₂ := smithS p₂ A₂ m₂ m₂
    let R₂ := smithRinv p₂ A₂ m₂ m₂
    let Δ := lt (var 0) m₂ :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hm₂ : Δ ⊢[PRAAx] lt zero m₂ := by
      simpa only [Δ, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, PTm.subst_zero,
        Syn.shift] using hm.shift.shift.wk.wk
    have hpm₂ : Δ ⊢[PRAAx] lt (PTm.pred m₂) m₂ := ipra_pred_lt_of_pos hm₂
    have hdiag₂ : Δ ⊢[PRAAx] isDiagMat S₂ m₂ := by
      simpa only [Δ, S₂, S, p₂, A₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        RationalLocalSmith.subst_isDiagMat, subst_smithS, Syn.shift] using hIsDiag.shift.shift.wk.wk
    have hRInt₂ : Δ ⊢[PRAAx] integralRect p₂ R₂ m₂ m₂ := by
      simpa only [Δ, R₂, Rinv, p₂, A₂, m₂, Fm.shift, List.map_map, Function.comp_apply,
        subst_integralRect, subst_smithRinv, Syn.shift] using hUniR.andE₂.andE₁.shift.shift.wk.wk
    have hsLast₂ : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (cell S₂ (PTm.pred m₂) (PTm.pred m₂)) := by
      simpa only [Δ, S₂, S, p₂, A₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_atLeast,
        ZT.subst_ofNat, subst_cell, subst_smithS, PTm.subst_pred, subst_one,
        Syn.shift] using hsLast.shift.shift.wk.wk
    have h01 : Δ ⊢[PRAAx] (var 1 : PTm (n + 2)) ≐ zero := le_antisymm (Order.le_of_lt_succ Prf.hyp1) (zero_le _)
    have c1 := (subMat_at (matMul S₂ R₂ m₂ m₂ m₂) (PTm.pred m₂) zero one m₂ (var 1) (var 0)
      Prf.hyp1 Prf.hyp0).eqTrans (cell_congr (.eqRefl _) ((congrAdd (.eqRefl _) h01).eqTrans (add_zero _))
      (zero_add _))
    have hmd := matMul_isDiag_left S₂ R₂ m₂ m₂ (PTm.pred m₂) (var 0) hdiag₂ hpm₂ Prf.hyp0
    have hR0 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat zero) (cell R₂ (PTm.pred m₂) (var 0)) :=
      atLeast_zero_of_integral hp₂ (integralRect_at hRInt₂ hpm₂ Prf.hyp0)
    have hmul := atLeast_multiply hp₂ hsLast₂ hR0
    have hm1 : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one)
        (multiply (cell S₂ (PTm.pred m₂) (PTm.pred m₂)) (cell R₂ (PTm.pred m₂) (var 0))) := by
      refine .impI ?_
      let Δnz : List (Fm PTm (n + 2)) :=
        nonzero (multiply (cell S₂ (PTm.pred m₂) (PTm.pred m₂)) (cell R₂ (PTm.pred m₂) (var 0))) :: Δ
      have hz := Prf.impE hmul.wk (Prf.hyp0 : Δnz ⊢[PRAAx] _)
      have hL : Δnz ⊢[PRAAx] ZT.eq (ZT.ofNat one + ZT.ofNat zero) (ZT.ofNat one) :=
        ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero, _root_.add_zero])
      exact zle_congr hL (zt_eq_refl _) hz
    have hres := atLeast_of_rationalEq hp₂ (rationalEq_trans (rationalEq_of_eq c1) hmd) hm1
    simpa only [Δ, p₂, A₂, m₂, S₂, R₂, S, Rinv, Syn.shift, subst_subMat, subst_matMul,
      subst_smithS, subst_smithRinv, PTm.subst_pred, PTm.subst_zero, subst_one] using hres
  have hDiffDiv : Γ ⊢[PRAAx] peDivRect p one
      (matSub (matMul (eigenRow p a U m) U one m m)
        (scaleMat (scalarOfNat a) (eigenRow p a U m) one m) one m) one m := by
    have hm_eq := matMul_charMat_right (Γ := Γ) (eigenRow p a U m) a U m one
    have hNegDiv := peDivRect_matNeg hp (peDivRect_congr_matEq hp (matEq_symm hm_eq) hRowA_div)
    have hDoubleNeg : Γ ⊢[PRAAx] matEq
        (matSub (matMul (eigenRow p a U m) U one m m)
          (scaleMat (scalarOfNat a) (eigenRow p a U m) one m) one m)
        (matNeg (matSub (scaleMat (scalarOfNat a) (eigenRow p a U m) one m)
          (matMul (eigenRow p a U m) U one m m) one m) one m) one m :=
      matSub_anti (scaleMat (scalarOfNat a) (eigenRow p a U m) one m)
        (matMul (eigenRow p a U m) U one m m) one m
    exact peDivRect_congr_matEq hp hDoubleNeg hNegDiv
  have hDual : Γ ⊢[PRAAx] matEq (matMul (eigenRow p a U m) (eigenDualCol p a U m) one m one)
      (identityMat one) one one := by
    have h1 := matMul_subMat_rows L (eigenDualCol p a U m) (PTm.pred m) one m m one hpm_le
    have h2 := matMul_subMat_cols L Linv m m (PTm.pred m) one m hpm_le
    refine matEq_trans h1 (matEq_intro _ _ one one ?_)
    let L₁ := Syn.shift (Syn.shift L); let Li₁ := Syn.shift (Syn.shift Linv)
    let m₁ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) one :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
    have h01 : Δ ⊢[PRAAx] (var 1 : PTm (n + 2)) ≐ zero := le_antisymm (Order.le_of_lt_succ Prf.hyp1) (zero_le _)
    have h00 : Δ ⊢[PRAAx] (var 0 : PTm (n + 2)) ≐ zero := le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _)
    have hpm₁ : Δ ⊢[PRAAx] lt (PTm.pred m₁) m₁ := by
      simpa only [Δ, m₁, Fm.shift, List.map_map, Function.comp_apply, subst_lt, PTm.subst_pred,
        Syn.shift] using hpm.shift.shift.wk.wk
    have hU₁ : Δ ⊢[PRAAx] matEq (matMul L₁ Li₁ m₁ m₁ m₁) (identityMat m₁) m₁ m₁ := by
      simpa only [Δ, L₁, Li₁, m₁, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
        subst_matMul, subst_identityMat, Syn.shift] using hUniL.andE₂.andE₂.andE₁.shift.shift.wk.wk
    have h2₁ : Δ ⊢[PRAAx] matEq (matMul L₁ (subMat Li₁ zero (PTm.pred m₁) m₁ one) m₁ m₁ one)
        (subMat (matMul L₁ Li₁ m₁ m₁ m₁) zero (PTm.pred m₁) m₁ one) m₁ one := by
      simpa only [Δ, L₁, Li₁, m₁, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
        subst_matMul, subst_subMat, PTm.subst_pred, PTm.subst_zero, subst_one,
        Syn.shift] using h2.shift.shift.wk.wk
    have cSub := (subMat_at (matMul L₁ (subMat Li₁ zero (PTm.pred m₁) m₁ one) m₁ m₁ one)
      (PTm.pred m₁) zero one one (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) ((congrAdd (.eqRefl _) h01).eqTrans (add_zero _))
        ((zero_add _).eqTrans h00))
    have e2 := matEq_at h2₁ hpm₁ (zero_lt_succ zero)
    have cSub2 := (subMat_at (matMul L₁ Li₁ m₁ m₁ m₁) zero (PTm.pred m₁) m₁ one
      (PTm.pred m₁) zero hpm₁ (zero_lt_succ zero)).eqTrans
      (cell_congr (.eqRefl _) (zero_add _) (add_zero _))
    have eId := matEq_at hU₁ hpm₁ hpm₁
    have cId := identityMat_diag m₁ (PTm.pred m₁) (PTm.pred m₁) hpm₁ hpm₁ (.eqRefl _)
    have cId1 := identityMat_diag one (var 1) (var 0) Prf.hyp1 Prf.hyp0 (h01.eqTrans h00.eqSymm)
    have hRes := rationalEq_trans (rationalEq_of_eq cSub)
      (rationalEq_trans e2 (rationalEq_trans (rationalEq_of_eq cSub2)
        (rationalEq_trans eId (rationalEq_of_eq (cId.eqTrans cId1.eqSymm)))))
    simpa only [Δ, L₁, Li₁, m₁, eigenDualCol, Syn.shift, subst_subMat, subst_matMul,
      subst_identityMat, PTm.subst_pred, PTm.subst_zero, subst_one] using hRes
  exact .andI hRowInt (.andI hColInt (.andI hDiffDiv hDual))

/-! ## Section 3: Eigenvalue Row Matrix, Intertwining Mod `p`, and `badResidueCount_le_dim` -/

/-! ### Algebraic, `BFm`, and congruence helpers -/

private theorem eq_zero_of_lt_one {a : PTm n} (h : Γ ⊢[PRAAx] lt a one) : Γ ⊢[PRAAx] a ≐ zero :=
  .orE (lt_or_le zero a)
    (.botE _ (lt_irrefl one Fm.bot
      (le_trans (Common.succ_le_succ (Prf.hyp0 : (lt zero a :: Γ) ⊢[PRAAx] le one a)) h.wk)))
    (le_antisymm Prf.hyp0 (zero_le a))

private theorem multiply_subtract (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply a (subtract b c) ≐ subtract (multiply a b) (multiply a c) :=
  (multiply_add a b (negative c)).eqTrans (add_congr (.eqRefl _) (multiply_negative a c))

private theorem two_mul_eq (a : PTm n) : Γ ⊢[PRAAx] two * a ≐ a + a :=
  (LeanProofs.IPRA.succ_mul one a).eqTrans (congrAdd (LeanProofs.IPRA.one_mul a) (.eqRefl a))

private theorem matMul_congr_matEq {A A' B B' M K N : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' M K) (hB : Γ ⊢[PRAAx] matEq B B' K N) :
    Γ ⊢[PRAAx] matEq (matMul A B M K N) (matMul A' B' M K N) M N :=
  matEq_trans (matMul_congr_left B M K N hA) (matMul_congr_right A' M K N hB)

private theorem matSub_split (A B C M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A B M N) (matAdd (matSub A C M N) (matSub C B M N) M N) M N := by
  have p1 : Γ ⊢[PRAAx] matEq (matAdd (matSub A C M N) (matSub C B M N) M N)
      (matAdd A (matAdd (matNeg C M N) (matSub C B M N) M N) M N) M N :=
    matAdd_assoc A (matNeg C M N) (matSub C B M N) M N
  have p2 : Γ ⊢[PRAAx] matEq (matAdd (matNeg C M N) (matSub C B M N) M N)
      (matAdd (matAdd (matNeg C M N) C M N) (matNeg B M N) M N) M N :=
    matEq_symm (matAdd_assoc (matNeg C M N) C (matNeg B M N) M N)
  have p3 : Γ ⊢[PRAAx] matEq (matAdd (matAdd (matNeg C M N) C M N) (matNeg B M N) M N)
      (matAdd (zeroMat M N) (matNeg B M N) M N) M N :=
    matAdd_congr_matEq
      (matEq_trans (matAdd_comm (matNeg C M N) C M N) (matAdd_neg_cancel C M N))
      (matEq_refl (matNeg B M N) M N)
  have p4 : Γ ⊢[PRAAx] matEq (matAdd (zeroMat M N) (matNeg B M N) M N) (matNeg B M N) M N :=
    matAdd_zero_left (matNeg B M N) M N
  have pMid := matEq_trans p2 (matEq_trans p3 p4)
  exact matEq_symm (matEq_trans p1 (matAdd_congr_matEq (matEq_refl A M N) pMid))

private theorem matSub_recover (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq B (matSub A (matSub A B M N) M N) M N :=
  matEq_symm (matEq_trans
    (matEq_trans (matAdd_congr_matEq (matEq_refl A M N) (matEq_symm (matSub_anti A B M N)))
      (matAdd_comm A (matSub B A M N) M N))
    (matAdd_sub_cancel B A M N))

private theorem integralRect_matSub {p A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matSub A B M N) M N :=
  integralRect_matAdd p A (matNeg B M N) M N hp hA (integralRect_matNeg p B M N hp hB)

private theorem peDivRect_scale_integral {p e s A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] integral p s) (hA : Γ ⊢[PRAAx] peDivRect p e A M N) :
    Γ ⊢[PRAAx] peDivRect p e (scaleMat s A M N) M N := by
  have heq : Γ ⊢[PRAAx] matEq (scaleMat (pInvPow p e) (scaleMat s A M N) M N)
      (scaleMat s (scaleMat (pInvPow p e) A M N) M N) M N :=
    matEq_trans (scaleMat_scaleMat (pInvPow p e) s A M N)
      (matEq_trans
        (scaleMat_congr_matEq (rationalEq_of_eq (multiply_commutative (pInvPow p e) s)) (matEq_refl A M N))
        (matEq_symm (scaleMat_scaleMat s (pInvPow p e) A M N)))
  exact integralRect_congr_matEq p _ _ M N hp (wellFormedRect_scaleMat _ _ M N) heq
    (integralRect_scaleMat p s (scaleMat (pInvPow p e) A M N) M N hp hs hA)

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

private def integralRectRowB {m : ℕ} (p A N i : PTm m) : BFm m :=
  .all N (integralB (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))

private def integralRectB {m : ℕ} (p A M N : PTm m) : BFm m :=
  .all M (integralRectRowB (Syn.shift p) (Syn.shift A) (Syn.shift N) (var 0))

private def peDivRectB {m : ℕ} (p e E M N : PTm m) : BFm m :=
  integralRectB p (scaleMat (pInvPow p e) E M N) M N

private theorem formula_integralB {m : ℕ} (p x : PTm m) :
    formula (integralB p x) = integral p x := rfl

private theorem formula_rationalEqB {m : ℕ} (a b : PTm m) :
    formula (rationalEqB a b) = rationalEq a b := rfl

private theorem formula_nonzeroB {m : ℕ} (x : PTm m) :
    formula (nonzeroB x) = nonzero x := rfl

private theorem formula_ztEqB {m : ℕ} (u v : ZT m) :
    formula (ztEqB u v) = ZT.eq u v := rfl

private theorem formula_atLeastB {m : ℕ} (p : PTm m) (k : ZT m) (x : PTm m) :
    formula (atLeastB p k x) = atLeast p k x := rfl

private theorem formula_integralRectB {m : ℕ} (p A M N : PTm m) :
    formula (integralRectB p A M N) = integralRect p A M N := rfl

private theorem formula_peDivRectB {m : ℕ} (p e E M N : PTm m) :
    formula (peDivRectB p e E M N) = peDivRect p e E M N := rfl

private theorem nthBadResidue_congr {p p' U U' m m' N N' idx idx' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hU : Γ ⊢[PRAAx] U ≐ U')
    (hm : Γ ⊢[PRAAx] m ≐ m') (hN : Γ ⊢[PRAAx] N ≐ N') (hidx : Γ ⊢[PRAAx] idx ≐ idx') :
    Γ ⊢[PRAAx] nthBadResidue p U m N idx ≐ nthBadResidue p' U' m' N' idx' := by
  ipra_congr (nthBadResidue (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, hU, hm, hN, hidx] using [subst_nthBadResidue]

private theorem eigenRow_congr {p p' a a' U U' m m' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a')
    (hU : Γ ⊢[PRAAx] U ≐ U') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] eigenRow p a U m ≐ eigenRow p' a' U' m' := by
  ipra_congr (eigenRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hp, ha, hU, hm] using [subst_eigenRow]

/-! ### Stacking bad-residue left eigenvectors and intertwining mod `p` -/

private def eigenMatParam (p U m N : PTm n) : PTm n :=
  pairT p (pairT U (pairT m N))

ipra_subst eigenMatParam [subst_pairT]

private theorem eigenMatParam_unpack (p U m N : PTm n) :
    let param := eigenMatParam p U m N
    Γ ⊢[PRAAx] fstT param ≐ p ⋏ fstT (sndT param) ≐ U ⋏
      fstT (sndT (sndT param)) ≐ m ⋏ sndT (sndT (sndT param)) ≐ N := by
  intro param
  have hp : Γ ⊢[PRAAx] fstT param ≐ p := fst_pair p _
  have hs1 : Γ ⊢[PRAAx] sndT param ≐ pairT U (pairT m N) := snd_pair p _
  have hU : Γ ⊢[PRAAx] fstT (sndT param) ≐ U := (congrFst hs1).eqTrans (fst_pair U _)
  have hs2 : Γ ⊢[PRAAx] sndT (sndT param) ≐ pairT m N := (congrSnd hs1).eqTrans (snd_pair U _)
  have hm : Γ ⊢[PRAAx] fstT (sndT (sndT param)) ≐ m := (congrFst hs2).eqTrans (fst_pair m N)
  have hN : Γ ⊢[PRAAx] sndT (sndT (sndT param)) ≐ N := (congrSnd hs2).eqTrans (snd_pair m N)
  exact .andI hp (.andI hU (.andI hm hN))

private def eigenMatBody : PTm 3 :=
  let i := var 0; let j := var 1; let param := var 2
  let p := fstT param
  let U := fstT (sndT param)
  let m := fstT (sndT (sndT param))
  let N := sndT (sndT (sndT param))
  cell (eigenRow p (nthBadResidue p U m N i) U m) zero j

/-- The `k × m` matrix stacking `eigenRow p (nthBadResidue p U m N i) U m` for `i < k`. -/
def eigenMatrix (p U m N : PTm n) : PTm n :=
  table eigenMatBody (badResidueCount p U m N) m (eigenMatParam p U m N)

ipra_subst eigenMatrix [subst_table, subst_badResidueCount, subst_eigenMatParam]

theorem eigenMatrix_at (p U m N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (badResidueCount p U m N)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (eigenMatrix p U m N) i j ≐
      cell (eigenRow p (nthBadResidue p U m N i) U m) zero j := by
  refine (table_lookup eigenMatBody (badResidueCount p U m N) m (eigenMatParam p U m N) i j hi hj).eqTrans ?_
  have un := eigenMatParam_unpack (Γ := Γ) p U m N
  have hp := un.andE₁
  have hU := un.andE₂.andE₁
  have hm := un.andE₂.andE₂.andE₁
  have hN := un.andE₂.andE₂.andE₂
  simp only [eigenMatBody, inst3, subst_cell, subst_eigenRow, subst_nthBadResidue,
    subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact cell_congr (eigenRow_congr hp (nthBadResidue_congr hp hU hm hN (.eqRefl i)) hU hm)
    (.eqRefl zero) (.eqRefl j)

theorem integralRect_eigenMatrix (p U m N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) (hm : Γ ⊢[PRAAx] lt zero m) :
    Γ ⊢[PRAAx] integralRect p (eigenMatrix p U m N) (badResidueCount p U m N) m := by
  refine integralRect_intro p (eigenMatrix p U m N) (badResidueCount p U m N) m ?_
  let p₂ := Syn.shift (Syn.shift p); let U₂ := Syn.shift (Syn.shift U)
  let m₂ := Syn.shift (Syn.shift m); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) m₂ :: lt (var 1) (badResidueCount p₂ U₂ m₂ N₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hU₂ : Δ ⊢[PRAAx] integralRect p₂ U₂ m₂ m₂ := by
    simpa only [Δ, p₂, U₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
      Syn.shift] using hU.shift.shift.wk.wk
  have hm₂ : Δ ⊢[PRAAx] lt zero m₂ := by
    simpa only [Δ, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, PTm.subst_zero,
      Syn.shift] using hm.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) (badResidueCount p₂ U₂ m₂ N₂) := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  have hspec := nthBadResidue_spec p₂ U₂ m₂ N₂ (var 1) hi
  have hbad := badResidueBit_one_imp p₂ U₂ m₂ (nthBadResidue p₂ U₂ m₂ N₂ (var 1)) hp₂ hU₂
    hspec.andE₂.andE₂
  have heig := bad_residue_left_eigenvector p₂ (nthBadResidue p₂ U₂ m₂ N₂ (var 1)) U₂ m₂ hp₂ hU₂ hm₂ hbad
  have hcell := eigenMatrix_at p₂ U₂ m₂ N₂ (var 1) (var 0) hi hj
  have hint := integral_congr (.eqRefl p₂) hcell.eqSymm
    (integralRect_at heig.andE₁ (zero_lt_succ zero) hj)
  simpa only [Δ, p₂, U₂, m₂, N₂, Syn.shift, subst_eigenMatrix, subst_badResidueCount] using hint

theorem eigenMatrix_row_eq (p U m N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (badResidueCount p U m N)) :
    Γ ⊢[PRAAx] matEq (subMat (eigenMatrix p U m N) i zero one m)
      (eigenRow p (nthBadResidue p U m N i) U m) one m := by
  refine matEq_intro _ _ one m ?_
  let p₂ := Syn.shift (Syn.shift p); let U₂ := Syn.shift (Syn.shift U)
  let m₂ := Syn.shift (Syn.shift m); let N₂ := Syn.shift (Syn.shift N)
  let i₂ := Syn.shift (Syn.shift i)
  let Δ := lt (var 0) m₂ :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
  have hi₂ : Δ ⊢[PRAAx] lt i₂ (badResidueCount p₂ U₂ m₂ N₂) := by
    simpa only [Δ, p₂, U₂, m₂, N₂, i₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_lt, subst_badResidueCount, Syn.shift] using hi.shift.shift.wk.wk
  have h01 : Δ ⊢[PRAAx] var 1 ≐ zero := eq_zero_of_lt_one Prf.hyp1
  have hsub := (subMat_at (eigenMatrix p₂ U₂ m₂ N₂) i₂ zero one m₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (cell_congr (.eqRefl _) ((congrAdd (.eqRefl i₂) h01).eqTrans (add_zero i₂)) (zero_add (var 0)))
  have hres := rationalEq_of_eq (hsub.eqTrans
    ((eigenMatrix_at p₂ U₂ m₂ N₂ i₂ (var 0) hi₂ Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) h01.eqSymm (.eqRefl (var 0)))))
  simpa only [Δ, p₂, U₂, m₂, N₂, i₂, Syn.shift, subst_subMat, subst_eigenMatrix,
    subst_eigenRow, subst_nthBadResidue, PTm.subst_zero, subst_one] using hres

private def eigenValVecBody : PTm 2 :=
  let i := var 0; let param := var 1
  let p := fstT param
  let U := fstT (sndT param)
  let m := fstT (sndT (sndT param))
  let N := sndT (sndT (sndT param))
  scalarOfNat (nthBadResidue p U m N i)

/-- Sequence of bad-residue eigenvalues `scalarOfNat (nthBadResidue p U m N i)`. -/
def eigenValVec (p U m N : PTm n) : PTm n :=
  sequence eigenValVecBody (badResidueCount p U m N) (eigenMatParam p U m N)

ipra_subst eigenValVec [subst_sequence, subst_badResidueCount, subst_eigenMatParam]

/-- Diagonal `k × k` matrix of bad-residue eigenvalues `Λ`. -/
def eigenDiagMat (p U m N : PTm n) : PTm n :=
  diagMat (badResidueCount p U m N) (eigenValVec p U m N)

ipra_subst eigenDiagMat [subst_diagMat, subst_badResidueCount, subst_eigenValVec]

theorem eigenValVec_at (p U m N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (badResidueCount p U m N)) :
    Γ ⊢[PRAAx] entry (eigenValVec p U m N) i ≐
      scalarOfNat (nthBadResidue p U m N i) := by
  refine (sequence_decode eigenValVecBody hi).eqTrans ?_
  have un := eigenMatParam_unpack (Γ := Γ) p U m N
  have hp := un.andE₁
  have hU := un.andE₂.andE₁
  have hm := un.andE₂.andE₂.andE₁
  have hN := un.andE₂.andE₂.andE₂
  simp only [eigenValVecBody, inst2, subst_scalarOfNat, subst_nthBadResidue, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact scalarOfNat_congr (nthBadResidue_congr hp hU hm hN (.eqRefl i))

theorem integralRect_eigenDiagMat (p U m N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (eigenDiagMat p U m N) (badResidueCount p U m N)
      (badResidueCount p U m N) := by
  refine integralRect_diagMat p (badResidueCount p U m N) (eigenValVec p U m N) hp (.allI (.impI ?_))
  let p₁ := Syn.shift p; let U₁ := Syn.shift U; let m₁ := Syn.shift m; let N₁ := Syn.shift N
  let Δ := lt (var 0) (badResidueCount p₁ U₁ m₁ N₁) :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 0) (badResidueCount p₁ U₁ m₁ N₁) := Prf.hyp0
  have hdec := eigenValVec_at p₁ U₁ m₁ N₁ (var 0) hi
  have hint := integral_congr (.eqRefl p₁) hdec.eqSymm
    (integral_scalarOfNat p₁ (nthBadResidue p₁ U₁ m₁ N₁ (var 0)) hp₁)
  simpa only [Δ, p₁, U₁, m₁, N₁, Syn.shift, subst_badResidueCount, subst_eigenValVec] using hint

theorem eigenMatrix_intertwine_mod_p (p U m N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) (hm : Γ ⊢[PRAAx] lt zero m) :
    let k := badResidueCount p U m N
    let V := eigenMatrix p U m N
    let Λ := eigenDiagMat p U m N
    Γ ⊢[PRAAx] peDivRect p one (matSub (matMul V U k m m) (matMul Λ V k k m) k m) k m := by
  intro k V Λ
  refine peDivRect_intro_atLeast p one (matSub (matMul V U k m m) (matMul Λ V k k m) k m) k m hp ?_
  let p₂ := Syn.shift (Syn.shift p); let U₂ := Syn.shift (Syn.shift U)
  let m₂ := Syn.shift (Syn.shift m); let N₂ := Syn.shift (Syn.shift N)
  let k₂ := badResidueCount p₂ U₂ m₂ N₂
  let V₂ := eigenMatrix p₂ U₂ m₂ N₂
  let Λ₂ := eigenDiagMat p₂ U₂ m₂ N₂
  let Δ := lt (var 0) m₂ :: lt (var 1) k₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hU₂ : Δ ⊢[PRAAx] integralRect p₂ U₂ m₂ m₂ := by
    simpa only [Δ, p₂, U₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
      Syn.shift] using hU.shift.shift.wk.wk
  have hm₂ : Δ ⊢[PRAAx] lt zero m₂ := by
    simpa only [Δ, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, PTm.subst_zero,
      Syn.shift] using hm.shift.shift.wk.wk
  have hkBound : Δ ⊢[PRAAx] lt (var 1) k₂ := by
    simpa only [k₂, subst_badResidueCount, Syn.shift] using (Prf.hyp1 : Δ ⊢[PRAAx] _)
  have hspec := nthBadResidue_spec p₂ U₂ m₂ N₂ (var 1) hkBound
  let a := nthBadResidue p₂ U₂ m₂ N₂ (var 1)
  have hbad := badResidueBit_one_imp p₂ U₂ m₂ a hp₂ hU₂ hspec.andE₂.andE₂
  have heig := bad_residue_left_eigenvector p₂ a U₂ m₂ hp₂ hU₂ hm₂ hbad
  let row := eigenRow p₂ a U₂ m₂
  have hrow := eigenMatrix_row_eq p₂ U₂ m₂ N₂ (var 1) hkBound
  have hsubEq := matMul_subMat_rows V₂ U₂ (var 1) one k₂ m₂ m₂
    (le_congr (ipra_add_one (var 1)).eqSymm (.eqRefl k₂) hkBound)
  have hMulSub := matEq_trans (matEq_symm (matMul_congr_left U₂ one m₂ m₂ hrow)) hsubEq
  have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  have hz1 : Δ ⊢[PRAAx] lt zero one := zero_lt_succ zero
  have hcSub : Δ ⊢[PRAAx] cell (subMat (matMul V₂ U₂ k₂ m₂ m₂) (var 1) zero one m₂) zero (var 0) ≐
      cell (matMul V₂ U₂ k₂ m₂ m₂) (var 1) (var 0) :=
    (subMat_at (matMul V₂ U₂ k₂ m₂ m₂) (var 1) zero one m₂ zero (var 0) hz1 hj).eqTrans
      (cell_congr (.eqRefl _) (add_zero (var 1)) (zero_add (var 0)))
  have hVU_req : Δ ⊢[PRAAx] rationalEq (cell (matMul V₂ U₂ k₂ m₂ m₂) (var 1) (var 0))
      (cell (matMul row U₂ one m₂ m₂) zero (var 0)) :=
    rationalEq_symm (rationalEq_trans (matEq_at hMulSub hz1 hj) (rationalEq_of_eq hcSub))
  have hLV_diag := matMul_diag_left (eigenValVec p₂ U₂ m₂ N₂) V₂ k₂ m₂ (var 1) (var 0) hkBound hj
  have hLV_val := rationalEq_of_eq (multiply_congr (eigenValVec_at p₂ U₂ m₂ N₂ (var 1) hkBound)
    (eigenMatrix_at p₂ U₂ m₂ N₂ (var 1) (var 0) hkBound hj))
  have hScale_eq := rationalEq_of_eq
    (scaleMat_at (scalarOfNat a) row one m₂ zero (var 0) hz1 hj)
  have hLV_req : Δ ⊢[PRAAx] rationalEq (cell (matMul Λ₂ V₂ k₂ k₂ m₂) (var 1) (var 0))
      (cell (scaleMat (scalarOfNat a) row one m₂) zero (var 0)) :=
    rationalEq_trans hLV_diag (rationalEq_trans hLV_val (rationalEq_symm hScale_eq))
  have hCell_req : Δ ⊢[PRAAx] rationalEq
      (cell (matSub (matMul V₂ U₂ k₂ m₂ m₂) (matMul Λ₂ V₂ k₂ k₂ m₂) k₂ m₂) (var 1) (var 0))
      (cell (matSub (matMul row U₂ one m₂ m₂) (scaleMat (scalarOfNat a) row one m₂) one m₂) zero (var 0)) := by
    have eL := rationalEq_of_eq (matSub_at (matMul V₂ U₂ k₂ m₂ m₂) (matMul Λ₂ V₂ k₂ k₂ m₂) k₂ m₂
      (var 1) (var 0) hkBound hj)
    have eR := rationalEq_of_eq (matSub_at (matMul row U₂ one m₂ m₂) (scaleMat (scalarOfNat a) row one m₂)
      one m₂ zero (var 0) hz1 hj)
    exact rationalEq_trans eL (rationalEq_trans (rationalEq_subtract_congr hVU_req hLV_req) (rationalEq_symm eR))
  have hAt : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one)
      (cell (matSub (matMul row U₂ one m₂ m₂) (scaleMat (scalarOfNat a) row one m₂) one m₂) zero (var 0)) :=
    peDivRect_at hp₂ heig.andE₂.andE₂.andE₁ hz1 hj
  have hRes := atLeast_of_rationalEq hp₂ hCell_req hAt
  simpa only [Δ, p₂, U₂, m₂, N₂, k₂, V₂, Λ₂, k, V, Λ, Syn.shift, subst_atLeast, subst_cell,
    subst_matSub, subst_matMul, subst_eigenMatrix, subst_eigenDiagMat, subst_badResidueCount,
    ZT.subst_ofNat, subst_one] using hRes

/-! ### Lagrange diagonal filter and mod-`p` linear independence -/

private def filterParam (p U m N i c : PTm n) : PTm n :=
  pairT (pairT p U) (pairT (pairT m N) (pairT i c))

ipra_subst filterParam [subst_pairT]

private theorem filterParam_unpack (p U m N i c : PTm n) :
    let param := filterParam p U m N i c
    Γ ⊢[PRAAx] fstT (fstT param) ≐ p ⋏ sndT (fstT param) ≐ U ⋏
      fstT (fstT (sndT param)) ≐ m ⋏ sndT (fstT (sndT param)) ≐ N ⋏
      fstT (sndT (sndT param)) ≐ i ⋏ sndT (sndT (sndT param)) ≐ c := by
  intro param
  have hL : Γ ⊢[PRAAx] fstT param ≐ pairT p U := fst_pair _ _
  have hR : Γ ⊢[PRAAx] sndT param ≐ pairT (pairT m N) (pairT i c) := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT param) ≐ p := (congrFst hL).eqTrans (fst_pair p U)
  have hU : Γ ⊢[PRAAx] sndT (fstT param) ≐ U := (congrSnd hL).eqTrans (snd_pair p U)
  have hmN : Γ ⊢[PRAAx] fstT (sndT param) ≐ pairT m N := (congrFst hR).eqTrans (fst_pair _ _)
  have hic : Γ ⊢[PRAAx] sndT (sndT param) ≐ pairT i c := (congrSnd hR).eqTrans (snd_pair _ _)
  have hm : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ m := (congrFst hmN).eqTrans (fst_pair m N)
  have hN : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ N := (congrSnd hmN).eqTrans (snd_pair m N)
  have hi : Γ ⊢[PRAAx] fstT (sndT (sndT param)) ≐ i := (congrFst hic).eqTrans (fst_pair i c)
  have hc : Γ ⊢[PRAAx] sndT (sndT (sndT param)) ≐ c := (congrSnd hic).eqTrans (snd_pair i c)
  exact .andI hp (.andI hU (.andI hm (.andI hN (.andI hi hc))))

private def filterUnitParam (p U m N i : PTm n) : PTm n :=
  pairT (pairT p U) (pairT (pairT m N) i)

ipra_subst filterUnitParam [subst_pairT]

private theorem filterUnitParam_unpack (p U m N i : PTm n) :
    let param := filterUnitParam p U m N i
    Γ ⊢[PRAAx] fstT (fstT param) ≐ p ⋏ sndT (fstT param) ≐ U ⋏
      fstT (fstT (sndT param)) ≐ m ⋏ sndT (fstT (sndT param)) ≐ N ⋏
      sndT (sndT param) ≐ i := by
  intro param
  have hL : Γ ⊢[PRAAx] fstT param ≐ pairT p U := fst_pair _ _
  have hR : Γ ⊢[PRAAx] sndT param ≐ pairT (pairT m N) i := snd_pair _ _
  have hp : Γ ⊢[PRAAx] fstT (fstT param) ≐ p := (congrFst hL).eqTrans (fst_pair p U)
  have hU : Γ ⊢[PRAAx] sndT (fstT param) ≐ U := (congrSnd hL).eqTrans (snd_pair p U)
  have hmN : Γ ⊢[PRAAx] fstT (sndT param) ≐ pairT m N := (congrFst hR).eqTrans (fst_pair _ _)
  have hm : Γ ⊢[PRAAx] fstT (fstT (sndT param)) ≐ m := (congrFst hmN).eqTrans (fst_pair m N)
  have hN : Γ ⊢[PRAAx] sndT (fstT (sndT param)) ≐ N := (congrSnd hmN).eqTrans (snd_pair m N)
  have hi : Γ ⊢[PRAAx] sndT (sndT param) ≐ i := (congrSnd hR).eqTrans (snd_pair _ _)
  exact .andI hp (.andI hU (.andI hm (.andI hN hi)))

private def filterRowBase : PTm 1 := sndT (sndT (sndT (var 0)))

private def filterRowStep : PTm 3 :=
  let t := var 0; let acc := var 1; let param := var 2
  let p := fstT (fstT param)
  let U := sndT (fstT param)
  let m := fstT (fstT (sndT param))
  let N := sndT (fstT (sndT param))
  let i := fstT (sndT (sndT param))
  let k := badResidueCount p U m N
  let Λ := eigenDiagMat p U m N
  let a := nthBadResidue p U m N t
  condVal (isEq t i) acc (matSub (matMul acc Λ one k k) (scaleMat (scalarOfNat a) acc one k) one k)

/-- Prefix Lagrange row filter `c ∏_{s < t, s ≠ i} (Λ - a_s I_k)`. -/
def filterRowPrefix (p U m N i c t : PTm n) : PTm n :=
  ap2 (rec2 filterRowBase filterRowStep) t (filterParam p U m N i c)

ipra_subst filterRowPrefix [subst_ap2, subst_filterParam]

private theorem filterRowPrefix_zero (p U m N i c : PTm n) :
    Γ ⊢[PRAAx] filterRowPrefix p U m N i c zero ≐ c := by
  have un := filterParam_unpack (Γ := Γ) p U m N i c
  refine (rec2_zero (Γ := Γ) filterRowBase filterRowStep (filterParam p U m N i c)).eqTrans ?_
  simpa only [filterRowBase, subst_sndT, Syn.subst_var, Matrix.cons_val_zero] using
    un.andE₂.andE₂.andE₂.andE₂.andE₂

private theorem filterRowPrefix_succ (p U m N i c t : PTm n) :
    Γ ⊢[PRAAx] filterRowPrefix p U m N i c (succ t) ≐
      condVal (isEq t i) (filterRowPrefix p U m N i c t)
        (matSub
          (matMul (filterRowPrefix p U m N i c t) (eigenDiagMat p U m N) one
            (badResidueCount p U m N) (badResidueCount p U m N))
          (scaleMat (scalarOfNat (nthBadResidue p U m N t)) (filterRowPrefix p U m N i c t) one
            (badResidueCount p U m N))
          one (badResidueCount p U m N)) := by
  have un := filterParam_unpack (Γ := Γ) p U m N i c
  have hp := un.andE₁
  have hU := un.andE₂.andE₁
  have hm := un.andE₂.andE₂.andE₁
  have hN := un.andE₂.andE₂.andE₂.andE₁
  have hi := un.andE₂.andE₂.andE₂.andE₂.andE₁
  have hrec : Γ ⊢[PRAAx] filterRowPrefix p U m N i c (succ t) ≐
      Syn.subst ![t, filterRowPrefix p U m N i c t, filterParam p U m N i c] filterRowStep :=
    rec2_succ (Γ := Γ) filterRowBase filterRowStep t (filterParam p U m N i c)
  refine hrec.eqTrans ?_
  simp only [filterRowStep, subst_condVal, subst_isEq, subst_matSub, subst_matMul,
    subst_eigenDiagMat, subst_scaleMat, subst_scalarOfNat, subst_nthBadResidue, subst_badResidueCount,
    subst_fstT, subst_sndT, subst_one, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine condVal_congr (isEq_congr (.eqRefl t) hi) (.eqRefl _) ?_
  ipra_congr
    (matSub (matMul (var 5) (eigenDiagMat (var 0) (var 1) (var 2) (var 3)) one
        (badResidueCount (var 0) (var 1) (var 2) (var 3))
        (badResidueCount (var 0) (var 1) (var 2) (var 3)))
      (scaleMat (scalarOfNat (nthBadResidue (var 0) (var 1) (var 2) (var 3) (var 4))) (var 5) one
        (badResidueCount (var 0) (var 1) (var 2) (var 3)))
      one (badResidueCount (var 0) (var 1) (var 2) (var 3)) : PTm 6)
    with [hp, hU, hm, hN, .eqRefl t, .eqRefl (filterRowPrefix p U m N i c t)]
    using [subst_matSub, subst_matMul, subst_eigenDiagMat, subst_scaleMat, subst_scalarOfNat,
      subst_nthBadResidue, subst_badResidueCount, subst_one]

private def filterUnitBase : PTm 1 := scalarOne

private def filterUnitStep : PTm 3 :=
  let t := var 0; let acc := var 1; let param := var 2
  let p := fstT (fstT param)
  let U := sndT (fstT param)
  let m := fstT (fstT (sndT param))
  let N := sndT (fstT (sndT param))
  let i := sndT (sndT param)
  condVal (isEq t i) acc
    (multiply acc (subtract (scalarOfNat (nthBadResidue p U m N i)) (scalarOfNat (nthBadResidue p U m N t))))

/-- Scalar product `∏_{s < t, s ≠ i} (a_i - a_s)` of `p`-adic units. -/
def filterUnitPrefix (p U m N i t : PTm n) : PTm n :=
  ap2 (rec2 filterUnitBase filterUnitStep) t (filterUnitParam p U m N i)

ipra_subst filterUnitPrefix [subst_ap2, subst_filterUnitParam]

private theorem filterUnitPrefix_zero (p U m N i : PTm n) :
    Γ ⊢[PRAAx] filterUnitPrefix p U m N i zero ≐ scalarOne :=
  (rec2_zero (Γ := Γ) filterUnitBase filterUnitStep (filterUnitParam p U m N i)).eqTrans (by
    simp only [filterUnitBase, subst_scalarOne]; exact .eqRefl scalarOne)

private theorem subst_subtract {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    Syn.subst σ (subtract a b) = subtract (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [subtract, subst_add, subst_negative]

private theorem filterUnitPrefix_succ (p U m N i t : PTm n) :
    Γ ⊢[PRAAx] filterUnitPrefix p U m N i (succ t) ≐
      condVal (isEq t i) (filterUnitPrefix p U m N i t)
        (multiply (filterUnitPrefix p U m N i t)
          (subtract (scalarOfNat (nthBadResidue p U m N i)) (scalarOfNat (nthBadResidue p U m N t)))) := by
  have un := filterUnitParam_unpack (Γ := Γ) p U m N i
  have hp := un.andE₁
  have hU := un.andE₂.andE₁
  have hm := un.andE₂.andE₂.andE₁
  have hN := un.andE₂.andE₂.andE₂.andE₁
  have hi := un.andE₂.andE₂.andE₂.andE₂
  have hrec : Γ ⊢[PRAAx] filterUnitPrefix p U m N i (succ t) ≐
      Syn.subst ![t, filterUnitPrefix p U m N i t, filterUnitParam p U m N i] filterUnitStep :=
    rec2_succ (Γ := Γ) filterUnitBase filterUnitStep t (filterUnitParam p U m N i)
  refine hrec.eqTrans ?_
  simp only [filterUnitStep, subst_condVal, subst_isEq, subst_multiply, subst_subtract,
    subst_scalarOfNat, subst_nthBadResidue, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine condVal_congr (isEq_congr (.eqRefl t) hi) (.eqRefl _) ?_
  ipra_congr
    (multiply (var 5) (subtract (scalarOfNat (nthBadResidue (var 0) (var 1) (var 2) (var 3) (var 4)))
      (scalarOfNat (nthBadResidue (var 0) (var 1) (var 2) (var 3) (var 6)))) : PTm 7)
    with [hp, hU, hm, hN, hi, .eqRefl (filterUnitPrefix p U m N i t), .eqRefl t]
    using [subst_multiply, subst_subtract, subst_scalarOfNat, subst_nthBadResidue]

private theorem filterRowStep_cell_eq (p U m N w t j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (badResidueCount p U m N)) :
    let k := badResidueCount p U m N
    let Λ := eigenDiagMat p U m N
    let a_t := nthBadResidue p U m N t
    let a_j := nthBadResidue p U m N j
    let wStep := matSub (matMul w Λ one k k) (scaleMat (scalarOfNat a_t) w one k) one k
    Γ ⊢[PRAAx] rationalEq (cell wStep zero j)
      (multiply (cell w zero j) (subtract (scalarOfNat a_j) (scalarOfNat a_t))) := by
  intro k Λ a_t a_j wStep
  have hz1 : Γ ⊢[PRAAx] lt zero one := zero_lt_succ zero
  have eSub := matSub_at (matMul w Λ one k k) (scaleMat (scalarOfNat a_t) w one k) one k zero j hz1 hj
  have eMul := matMul_diag_right w (eigenValVec p U m N) one k zero j hz1 hj
  have eVal : Γ ⊢[PRAAx] rationalEq (multiply (cell w zero j) (entry (eigenValVec p U m N) j))
      (multiply (cell w zero j) (scalarOfNat a_j)) :=
    rationalEq_of_eq (multiply_congr (.eqRefl _) (eigenValVec_at p U m N j hj))
  have eScale := rationalEq_of_eq
    ((scaleMat_at (scalarOfNat a_t) w one k zero j hz1 hj).eqTrans
      (multiply_commutative (scalarOfNat a_t) (cell w zero j)))
  have eDist : Γ ⊢[PRAAx] rationalEq
      (multiply (cell w zero j) (subtract (scalarOfNat a_j) (scalarOfNat a_t)))
      (subtract (multiply (cell w zero j) (scalarOfNat a_j))
        (multiply (cell w zero j) (scalarOfNat a_t))) :=
    rationalEq_of_eq (multiply_subtract (cell w zero j) (scalarOfNat a_j) (scalarOfNat a_t))
  exact rationalEq_trans (rationalEq_of_eq eSub)
    (rationalEq_trans (rationalEq_subtract_congr (rationalEq_trans eMul eVal) eScale)
      (rationalEq_symm eDist))

private theorem filterRow_step_props (p U m N c i t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hU : Γ ⊢[PRAAx] integralRect p U m m)
    (hm : Γ ⊢[PRAAx] lt zero m) (hNp : Γ ⊢[PRAAx] le N p)
    (hi : Γ ⊢[PRAAx] lt i (badResidueCount p U m N))
    (ht : Γ ⊢[PRAAx] lt t (badResidueCount p U m N))
    (hne : Γ ⊢[PRAAx] neg (t ≐ i))
    (hwInt : Γ ⊢[PRAAx] integralRect p (filterRowPrefix p U m N i c t) one (badResidueCount p U m N))
    (hwvDiv : Γ ⊢[PRAAx] peDivRect p one (matMul (filterRowPrefix p U m N i c t)
      (eigenMatrix p U m N) one (badResidueCount p U m N) m) one m)
    (hPrev : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift t) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      atLeast (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift (filterRowPrefix p U m N i c t)) zero (var 0))))
    (hDiag : Γ ⊢[PRAAx] rationalEq (cell (filterRowPrefix p U m N i c t) zero i)
      (multiply (cell c zero i) (filterUnitPrefix p U m N i t)))
    (hUnit : Γ ⊢[PRAAx] nonzero (filterUnitPrefix p U m N i t) ⋏
      ZT.eq (value p (filterUnitPrefix p U m N i t)) (ZT.ofNat zero)) :
    let w' := filterRowPrefix p U m N i c (succ t)
    let u' := filterUnitPrefix p U m N i (succ t)
    Γ ⊢[PRAAx] integralRect p w' one (badResidueCount p U m N) ⋏
      peDivRect p one (matMul w' (eigenMatrix p U m N) one (badResidueCount p U m N) m) one m ⋏
      .all (lt (var 0) (Syn.shift (succ t)) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
        atLeast (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift w') zero (var 0))) ⋏
      rationalEq (cell w' zero i) (multiply (cell c zero i) u') ⋏
      (nonzero u' ⋏ ZT.eq (value p u') (ZT.ofNat zero)) := by
  intro w' u'
  let k := badResidueCount p U m N
  let V := eigenMatrix p U m N
  let Λ := eigenDiagMat p U m N
  let w := filterRowPrefix p U m N i c t
  let u := filterUnitPrefix p U m N i t
  let a_t := nthBadResidue p U m N t
  let a_i := nthBadResidue p U m N i
  let wStep := matSub (matMul w Λ one k k) (scaleMat (scalarOfNat a_t) w one k) one k
  let uStep := multiply u (subtract (scalarOfNat a_i) (scalarOfNat a_t))
  have hw'Eq : Γ ⊢[PRAAx] w' ≐ wStep :=
    (filterRowPrefix_succ p U m N i c t).eqTrans (condVal_zero (isEq_of_ne hne))
  have hu'Eq : Γ ⊢[PRAAx] u' ≐ uStep :=
    (filterUnitPrefix_succ p U m N i t).eqTrans (condVal_zero (isEq_of_ne hne))
  have hwStepInt : Γ ⊢[PRAAx] integralRect p wStep one k :=
    integralRect_matSub hp
      (integralRect_matMul p w Λ one k k hp hwInt (integralRect_eigenDiagMat p U m N hp))
      (integralRect_scaleMat p (scalarOfNat a_t) w one k hp (integral_scalarOfNat p a_t hp) hwInt)
  have hw'Int : Γ ⊢[PRAAx] integralRect p w' one k :=
    integralRect_congr (.eqRefl p) hw'Eq.eqSymm (.eqRefl one) (.eqRefl k) hwStepInt
  have hStepVDiv : Γ ⊢[PRAAx] peDivRect p one (matMul wStep V one k m) one m := by
    let M_A := matMul (matMul w Λ one k k) V one k m
    let M_B := matMul (scaleMat (scalarOfNat a_t) w one k) V one k m
    let M_C := matMul (matMul w V one k m) U one m m
    have hDist : Γ ⊢[PRAAx] matEq (matMul wStep V one k m) (matSub M_A M_B one m) one m :=
      matMul_sub_left (matMul w Λ one k k) (scaleMat (scalarOfNat a_t) w one k) V one k m
    have hSplit : Γ ⊢[PRAAx] _ := matSub_split M_A M_B M_C one m
    have hC_assoc : Γ ⊢[PRAAx] matEq M_C (matMul w (matMul V U k m m) one k m) one m :=
      matMul_assoc w V U one k m m
    have hA_assoc : Γ ⊢[PRAAx] matEq M_A (matMul w (matMul Λ V k k m) one k m) one m :=
      matMul_assoc w Λ V one k k m
    have hCA_eq : Γ ⊢[PRAAx] matEq (matSub M_C M_A one m)
        (matMul w (matSub (matMul V U k m m) (matMul Λ V k k m) k m) one k m) one m :=
      matEq_trans (matSub_congr_matEq hC_assoc hA_assoc)
        (matEq_symm (matMul_sub_right w (matMul V U k m m) (matMul Λ V k k m) one k m))
    have hCA_div : Γ ⊢[PRAAx] peDivRect p one (matSub M_C M_A one m) one m :=
      peDivRect_congr_matEq hp hCA_eq
        (peDivRect_matMul_left hp hwInt (eigenMatrix_intertwine_mod_p p U m N hp hU hm))
    have hAC_div : Γ ⊢[PRAAx] peDivRect p one (matSub M_A M_C one m) one m :=
      peDivRect_congr_matEq hp (matSub_anti M_C M_A one m) (peDivRect_matNeg hp hCA_div)
    have hC_div : Γ ⊢[PRAAx] peDivRect p one M_C one m :=
      peDivRect_matMul_right hp hwvDiv hU
    have hB_div : Γ ⊢[PRAAx] peDivRect p one M_B one m :=
      peDivRect_congr_matEq hp (scaleMat_mul_right (scalarOfNat a_t) w V one k m)
        (peDivRect_scale_integral hp (integral_scalarOfNat p a_t hp) hwvDiv)
    have hCB_div : Γ ⊢[PRAAx] peDivRect p one (matSub M_C M_B one m) one m :=
      peDivRect_matSub hp hC_div hB_div
    exact peDivRect_congr_matEq hp (matEq_trans hDist hSplit) (peDivRect_matAdd hp hAC_div hCB_div)
  have hw'VDiv : Γ ⊢[PRAAx] peDivRect p one (matMul w' V one k m) one m :=
    peDivRect_congr_matEq hp (matMul_congr_left V one k m (matEq_of_eq hw'Eq)) hStepVDiv
  have hPrev' : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ t)) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      atLeast (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift w') zero (var 0))) := by
    refine .allI (.impI (.impI ?_))
    let p₁ := Syn.shift p; let U₁ := Syn.shift U; let m₁ := Syn.shift m
    let N₁ := Syn.shift N; let c₁ := Syn.shift c; let i₁ := Syn.shift i; let t₁ := Syn.shift t
    let k₁ := badResidueCount p₁ U₁ m₁ N₁
    let w₁ := filterRowPrefix p₁ U₁ m₁ N₁ i₁ c₁ t₁
    let w'₁ := filterRowPrefix p₁ U₁ m₁ N₁ i₁ c₁ (succ t₁)
    let wStep₁ := matSub (matMul w₁ (eigenDiagMat p₁ U₁ m₁ N₁) one k₁ k₁)
      (scaleMat (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ t₁)) w₁ one k₁) one k₁
    let Δ₁ := neg (var 0 ≐ i₁) :: lt (var 0) (succ t₁) :: Γ.map Fm.shift
    have hp₁ : Δ₁ ⊢[PRAAx] prime p₁ := by
      simpa only [Δ₁, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
    have hw'₁Eq : Δ₁ ⊢[PRAAx] w'₁ ≐ wStep₁ := by
      simpa only [Δ₁, w'₁, wStep₁, w₁, k₁, p₁, U₁, m₁, N₁, i₁, c₁, t₁, w', wStep, w, k, Λ, a_t,
        Fm.shift, Fm.subst_eq, subst_filterRowPrefix, subst_matSub, subst_matMul,
        subst_eigenDiagMat, subst_scaleMat, subst_scalarOfNat, subst_nthBadResidue,
        subst_badResidueCount, PTm.subst_succ, PTm.subst_zero, subst_one, Syn.shift] using
        hw'Eq.shift.wk.wk
    have hle_t : Δ₁ ⊢[PRAAx] le (var 0) t₁ := Common.le_of_lt_succ Prf.hyp1
    have ht₁ : Δ₁ ⊢[PRAAx] lt t₁ k₁ := by
      simpa only [Δ₁, t₁, k₁, p₁, U₁, m₁, N₁, Fm.shift, subst_lt, subst_badResidueCount,
        Syn.shift] using ht.shift.wk.wk
    have hj_lt_k : Δ₁ ⊢[PRAAx] lt (var 0) k₁ := lt_of_le_of_lt hle_t ht₁
    have hStepCell := filterRowStep_cell_eq p₁ U₁ m₁ N₁ w₁ t₁ (var 0) hj_lt_k
    have hCellReq : Δ₁ ⊢[PRAAx] rationalEq (cell w'₁ zero (var 0))
        (multiply (cell w₁ zero (var 0))
          (subtract (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ (var 0)))
            (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ t₁)))) :=
      rationalEq_trans (rationalEq_of_eq (cell_congr hw'₁Eq (.eqRefl zero) (.eqRefl (var 0)))) hStepCell
    have hOut : Δ₁ ⊢[PRAAx] atLeast p₁ (ZT.ofNat one) (cell w'₁ zero (var 0)) := by
      refine .orE (lt_or_le (var 0) t₁) ?_ ?_
      · let ΔA := lt (var 0) t₁ :: Δ₁
        have hpA : ΔA ⊢[PRAAx] prime p₁ := hp₁.wk
        have hPrevShift : (Γ.map Fm.shift) ⊢[PRAAx] .all (lt (var 0) (Syn.shift t₁) ⟶
            neg (var 0 ≐ Syn.shift i₁) ⟶
            atLeast (Syn.shift p₁) (ZT.ofNat one) (cell (Syn.shift w₁) zero (var 0))) := by
          simpa only [p₁, t₁, i₁, w₁, w, U₁, m₁, N₁, c₁, Fm.shift, Fm.subst_all, Fm.subst_imp,
            subst_lt, subst_neg, Fm.subst_eq, subst_atLeast, subst_cell, subst_filterRowPrefix,
            ZT.subst_ofNat, subst_one, PTm.subst_zero, Syn.subst_var, Syn.up_zero,
            subst_up_shift, subst_succ_eq_shift] using hPrev.shift
        have hInst : (Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) t₁ ⟶ neg (var 0 ≐ i₁) ⟶
            atLeast p₁ (ZT.ofNat one) (cell w₁ zero (var 0)) := by
          simpa only [Fm.subst_imp, subst_lt, subst_neg, Fm.subst_eq, subst_atLeast, subst_cell,
            ZT.subst_ofNat, subst_one, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
            Syn.subst_inst_shift] using hPrevShift.allE (var 0)
        have hAtW : ΔA ⊢[PRAAx] atLeast p₁ (ZT.ofNat one) (cell w₁ zero (var 0)) :=
          (hInst.wk.wk.wk.impE Prf.hyp0).impE Prf.hyp1
        have hDiffInt : ΔA ⊢[PRAAx] integral p₁
            (subtract (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ (var 0)))
              (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ t₁))) :=
          integral_add p₁ _ _ hpA (integral_scalarOfNat p₁ _ hpA)
            (integral_negative p₁ _ hpA (integral_scalarOfNat p₁ _ hpA))
        have hMul := atLeast_multiply hpA hAtW (atLeast_zero_of_integral hpA hDiffInt)
        have hMono := atLeast_mono
          (zle_congr (zt_eq_refl (ZT.ofNat one))
            (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_ofNat, Q.mk_zero, map_zero]; ring))
            (zle_refl (ZT.ofNat one)))
          hMul
        exact atLeast_of_rationalEq hpA hCellReq.wk hMono
      · let ΔB := le t₁ (var 0) :: Δ₁
        have heqt : ΔB ⊢[PRAAx] var 0 ≐ t₁ := le_antisymm hle_t.wk Prf.hyp0
        have haEq : ΔB ⊢[PRAAx] nthBadResidue p₁ U₁ m₁ N₁ (var 0) ≐ nthBadResidue p₁ U₁ m₁ N₁ t₁ :=
          nthBadResidue_congr (.eqRefl p₁) (.eqRefl U₁) (.eqRefl m₁) (.eqRefl N₁) heqt
        have hDiffZ : ΔB ⊢[PRAAx] subtract (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ (var 0)))
            (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ t₁)) ≐ scalarZero :=
          (subtract_congr (scalarOfNat_congr haEq) (.eqRefl _)).eqTrans (subtract_self _)
        have hProdZ : ΔB ⊢[PRAAx] rationalEq
            (multiply (cell w₁ zero (var 0))
              (subtract (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ (var 0)))
                (scalarOfNat (nthBadResidue p₁ U₁ m₁ N₁ t₁)))) scalarZero :=
          rationalEq_of_eq ((multiply_congr (.eqRefl _) hDiffZ).eqTrans (multiply_zero_right _))
        exact atLeast_of_rationalEq hp₁.wk (rationalEq_trans hCellReq.wk hProdZ)
          (atLeast_of_rationalEq_zero p₁ scalarZero (ZT.ofNat one) (rationalEq_refl scalarZero))
    simpa only [Δ₁, p₁, U₁, m₁, N₁, i₁, c₁, t₁, w'₁, w', Syn.shift, subst_atLeast, subst_cell,
      subst_filterRowPrefix, PTm.subst_succ, PTm.subst_zero, ZT.subst_ofNat, subst_one] using hOut
  have hDiag' : Γ ⊢[PRAAx] rationalEq (cell w' zero i) (multiply (cell c zero i) u') := by
    have hCellStep := filterRowStep_cell_eq p U m N w t i hi
    have eL := rationalEq_of_eq (cell_congr hw'Eq (.eqRefl zero) (.eqRefl i))
    have eMid := rationalEq_multiply_congr hDiag (rationalEq_refl (subtract (scalarOfNat a_i) (scalarOfNat a_t)))
    have eAssoc := rationalEq_of_eq
      ((multiply_associative (cell c zero i) u (subtract (scalarOfNat a_i) (scalarOfNat a_t))).eqTrans
        (multiply_congr (.eqRefl _) hu'Eq.eqSymm))
    exact rationalEq_trans eL (rationalEq_trans hCellStep (rationalEq_trans eMid eAssoc))
  have hUnit' : Γ ⊢[PRAAx] nonzero u' ⋏ ZT.eq (value p u') (ZT.ofNat zero) := by
    have ha_i_lt := lt_of_lt_of_le (nthBadResidue_spec p U m N i hi).andE₁ hNp
    have ha_t_lt := lt_of_lt_of_le (nthBadResidue_spec p U m N t ht).andE₁ hNp
    have ha_ne : Γ ⊢[PRAAx] neg (a_i ≐ a_t) := by
      refine .orE (lt_or_le t i) ?_ ?_
      · exact ipra_ne_of_gt (nthBadResidue_strict_mono p U m N t i Prf.hyp0 hi.wk)
      · refine .orE (lt_or_le i t) ?_ ?_
        · exact ipra_ne_of_lt (nthBadResidue_strict_mono p U m N i t Prf.hyp0 ht.wk.wk)
        · exact .botE _ (.impE hne.wk.wk (le_antisymm Prf.hyp0 Prf.hyp1))
    have hDiffUnit := scalarOfNat_sub_unit_ne p a_i a_t hp ha_i_lt ha_t_lt ha_ne
    have hvm := value_multiply p u (subtract (scalarOfNat a_i) (scalarOfNat a_t)) hp hUnit.andE₁ hDiffUnit.andE₁
    have hvc := congr_value p u' uStep hp hvm.andE₁ (rationalEq_of_eq hu'Eq)
    refine .andI hvc.andE₁ (ZT.derive ?_)
    have e1 := ZT.toZ_eq hvc.andE₂
    have e2 := ZT.toZ_eq hvm.andE₂
    have e3 := ZT.toZ_eq hUnit.andE₂
    have e4 := ZT.toZ_eq hDiffUnit.andE₂
    rw [ZT.toZ_add] at e2
    simp only [ZT.toZ_ofNat, Q.mk_zero, map_zero] at e3 e4 ⊢
    linear_combination e1 + e2 + e3 + e4
  exact .andI hw'Int (.andI hw'VDiv (.andI hPrev' (.andI hDiag' hUnit')))

private def filterZeroOthersB {m : ℕ} (p w i b : PTm m) : BFm m :=
  .all b (.imp (.not (.eq (var 0) (Syn.shift i)))
    (atLeastB (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift w) zero (var 0))))

private def filterZeroOthersFm (p w i b : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift b) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
    atLeast (Syn.shift p) (ZT.ofNat one) (cell (Syn.shift w) zero (var 0)))

@[simp] private theorem subst_filterZeroOthersFm {l : ℕ} (σ : Fin n → PTm l)
    (p w i b : PTm n) :
    (filterZeroOthersFm p w i b).subst σ =
      filterZeroOthersFm (Syn.subst σ p) (Syn.subst σ w) (Syn.subst σ i) (Syn.subst σ b) := by
  simp only [filterZeroOthersFm, Fm.subst_all, Fm.subst_imp, subst_lt, subst_neg, Fm.subst_eq,
    subst_atLeast, subst_cell, ZT.subst_ofNat, subst_one, PTm.subst_zero, Syn.subst_var,
    Syn.up_zero, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

private theorem formula_filterZeroOthersB {m : ℕ} (p w i b : PTm m) :
    formula (filterZeroOthersB p w i b) = filterZeroOthersFm p w i b := rfl

private theorem filterZeroOthers_at {p w i b j : PTm n}
    (h : Γ ⊢[PRAAx] filterZeroOthersFm p w i b)
    (hj : Γ ⊢[PRAAx] lt j b) (hne : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell w zero j) := by
  have hallE := h.allE j
  simp only [filterZeroOthersFm, Fm.subst_imp, subst_lt, subst_neg, Fm.subst_eq, subst_atLeast,
    subst_cell, ZT.subst_ofNat, subst_one, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hallE
  exact (hallE.impE hj).impE hne

private def filterStepInvCoreB {m : ℕ} (p U M N c i t : PTm m) : BFm m :=
  let k := badResidueCount p U M N
  let V := eigenMatrix p U M N
  let w := filterRowPrefix p U M N i c t
  let u := filterUnitPrefix p U M N i t
  .and (integralRectB p w one k)
    (.and (peDivRectB p one (matMul w V one k M) one M)
      (.and (filterZeroOthersB p w i t)
        (.and (rationalEqB (cell w zero i) (multiply (cell c zero i) u))
          (.and (nonzeroB u) (ztEqB (value p u) (ZT.ofNat zero))))))

private def filterStepInvCoreFm (p U M N c i t : PTm n) : Fm PTm n :=
  let k := badResidueCount p U M N
  let V := eigenMatrix p U M N
  let w := filterRowPrefix p U M N i c t
  let u := filterUnitPrefix p U M N i t
  integralRect p w one k ⋏
    peDivRect p one (matMul w V one k M) one M ⋏
    filterZeroOthersFm p w i t ⋏
    rationalEq (cell w zero i) (multiply (cell c zero i) u) ⋏
    (nonzero u ⋏ ZT.eq (value p u) (ZT.ofNat zero))

private def filterStepInvB {m : ℕ} (p U M N c i t : PTm m) : BFm m :=
  .imp (BFm.le t (badResidueCount p U M N)) (filterStepInvCoreB p U M N c i t)

private def filterStepInvFm (p U M N c i t : PTm n) : Fm PTm n :=
  le t (badResidueCount p U M N) ⟶ filterStepInvCoreFm p U M N c i t

@[simp] private theorem subst_filterStepInvCoreFm {l : ℕ} (σ : Fin n → PTm l)
    (p U M N c i t : PTm n) :
    (filterStepInvCoreFm p U M N c i t).subst σ =
      filterStepInvCoreFm (Syn.subst σ p) (Syn.subst σ U) (Syn.subst σ M) (Syn.subst σ N)
        (Syn.subst σ c) (Syn.subst σ i) (Syn.subst σ t) := by
  simp only [filterStepInvCoreFm, Fm.subst_and, subst_integralRect, subst_peDivRect, subst_matMul,
    subst_eigenMatrix, subst_badResidueCount, subst_filterRowPrefix, subst_filterUnitPrefix,
    subst_filterZeroOthersFm, subst_rationalEq, subst_cell, subst_multiply, subst_nonzero,
    ZT.subst_eq, subst_value, ZT.subst_ofNat, subst_one, PTm.subst_zero]

@[simp] private theorem subst_filterStepInvFm {l : ℕ} (σ : Fin n → PTm l)
    (p U M N c i t : PTm n) :
    (filterStepInvFm p U M N c i t).subst σ =
      filterStepInvFm (Syn.subst σ p) (Syn.subst σ U) (Syn.subst σ M) (Syn.subst σ N)
        (Syn.subst σ c) (Syn.subst σ i) (Syn.subst σ t) := by
  simp only [filterStepInvFm, Fm.subst_imp, subst_le, subst_badResidueCount,
    subst_filterStepInvCoreFm]

private theorem formula_filterStepInvB {m : ℕ} (p U M N c i t : PTm m) :
    formula (filterStepInvB p U M N c i t) = filterStepInvFm p U M N c i t := rfl

private theorem filterRow_ind_inv (p U m N c i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hU : Γ ⊢[PRAAx] integralRect p U m m)
    (hm : Γ ⊢[PRAAx] lt zero m) (hNp : Γ ⊢[PRAAx] le N p)
    (hi : Γ ⊢[PRAAx] lt i (badResidueCount p U m N))
    (hcInt : Γ ⊢[PRAAx] integralRect p c one (badResidueCount p U m N))
    (hcvDiv : Γ ⊢[PRAAx] peDivRect p one
      (matMul c (eigenMatrix p U m N) one (badResidueCount p U m N) m) one m) :
    Γ ⊢[PRAAx] filterStepInvCoreFm p U m N c i (badResidueCount p U m N) := by
  let k := badResidueCount p U m N
  let V := eigenMatrix p U m N
  let p₁ := Syn.shift p; let U₁ := Syn.shift U; let m₁ := Syn.shift m
  let N₁ := Syn.shift N; let c₁ := Syn.shift c; let i₁ := Syn.shift i
  let B := filterStepInvB p₁ U₁ m₁ N₁ c₁ i₁ (var 0)
  have hall : Γ ⊢[PRAAx] .all (formula B) := by
    refine induction_of_formula B (formula_filterStepInvB p₁ U₁ m₁ N₁ c₁ i₁ (var 0)) ?_ ?_
    · simp only [p₁, U₁, m₁, N₁, c₁, i₁, subst_filterStepInvFm, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      refine .impI ?_
      let Δ0 := le zero k :: Γ
      have hw0 : Δ0 ⊢[PRAAx] filterRowPrefix p U m N i c zero ≐ c := filterRowPrefix_zero p U m N i c
      have hu0 : Δ0 ⊢[PRAAx] filterUnitPrefix p U m N i zero ≐ scalarOne :=
        filterUnitPrefix_zero p U m N i
      have h1 : Δ0 ⊢[PRAAx] integralRect p (filterRowPrefix p U m N i c zero) one k :=
        integralRect_congr (.eqRefl p) hw0.eqSymm (.eqRefl one) (.eqRefl k) hcInt.wk
      have h2 : Δ0 ⊢[PRAAx] peDivRect p one
          (matMul (filterRowPrefix p U m N i c zero) V one k m) one m :=
        peDivRect_congr_matEq hp.wk (matMul_congr_left V one k m (matEq_of_eq hw0)) hcvDiv.wk
      have h3 : Δ0 ⊢[PRAAx] filterZeroOthersFm p (filterRowPrefix p U m N i c zero) i zero := by
        refine .allI (.impI (.impI ?_))
        have hlt : (neg (var 0 ≐ Syn.shift i) :: lt (var 0) (Syn.shift zero) :: Δ0.map Fm.shift) ⊢[PRAAx]
            lt (var 0) zero := by
          simpa only [Syn.shift, PTm.subst_zero] using Prf.hyp1
        exact .botE _ (lt_irrefl zero Fm.bot (lt_of_le_of_lt (zero_le (var 0)) hlt))
      have h4 : Δ0 ⊢[PRAAx] rationalEq (cell (filterRowPrefix p U m N i c zero) zero i)
          (multiply (cell c zero i) (filterUnitPrefix p U m N i zero)) :=
        rationalEq_trans (rationalEq_of_eq (cell_congr hw0 (.eqRefl zero) (.eqRefl i)))
          (rationalEq_trans
            (rationalEq_symm (rationalEq_trans
              (rationalEq_of_eq (multiply_one_right (cell c zero i)))
              (rationalEq_recode (cell c zero i))))
            (rationalEq_of_eq (multiply_congr (.eqRefl _) hu0.eqSymm)))
      have h5 : Δ0 ⊢[PRAAx] nonzero (filterUnitPrefix p U m N i zero) ⋏
          ZT.eq (value p (filterUnitPrefix p U m N i zero)) (ZT.ofNat zero) := by
        have hv1 := value_one p hp.wk (Γ := Δ0)
        have hvc := congr_value p (filterUnitPrefix p U m N i zero) scalarOne hp.wk hv1.andE₁
          (rationalEq_of_eq hu0)
        exact .andI hvc.andE₁ (zt_eq_trans hvc.andE₂ hv1.andE₂)
      exact .andI h1 (.andI h2 (.andI h3 (.andI h4 h5)))
    · have hrepl : ∀ t : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) = Syn.shift t := by
        intro t
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift t) =
              Syn.subst (fun j => Syn.repl (succ (var 0)) j.succ) t := Syn.subst_shift _ t
          _ = Syn.shift t := by simp [Syn.repl, Syn.shift]
      have hstep : (filterStepInvFm p₁ U₁ m₁ N₁ c₁ i₁ (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
          filterStepInvFm p₁ U₁ m₁ N₁ c₁ i₁ (succ (var 0)) := by
        refine .impI ?_
        let k₁ := badResidueCount p₁ U₁ m₁ N₁
        let V₁ := eigenMatrix p₁ U₁ m₁ N₁
        let w₁ := filterRowPrefix p₁ U₁ m₁ N₁ i₁ c₁ (var 0)
        let u₁ := filterUnitPrefix p₁ U₁ m₁ N₁ i₁ (var 0)
        let Δ := le (succ (var 0)) k₁ :: filterStepInvFm p₁ U₁ m₁ N₁ c₁ i₁ (var 0) :: Γ.map Fm.shift
        have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
          simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk.wk
        have hU₁ : Δ ⊢[PRAAx] integralRect p₁ U₁ m₁ m₁ := by
          simpa only [Δ, p₁, U₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hU.shift.wk.wk
        have hm₁ : Δ ⊢[PRAAx] lt zero m₁ := by
          simpa only [Δ, m₁, Fm.shift, subst_lt, PTm.subst_zero, Syn.shift] using hm.shift.wk.wk
        have hNp₁ : Δ ⊢[PRAAx] le N₁ p₁ := by
          simpa only [Δ, N₁, p₁, Fm.shift, subst_le, Syn.shift] using hNp.shift.wk.wk
        have hi₁ : Δ ⊢[PRAAx] lt i₁ k₁ := by
          simpa only [Δ, i₁, k₁, p₁, U₁, m₁, N₁, Fm.shift, subst_lt, subst_badResidueCount,
            Syn.shift] using hi.shift.wk.wk
        have ht₁ : Δ ⊢[PRAAx] lt (var 0) k₁ := Prf.hyp0
        have ih : Δ ⊢[PRAAx] filterStepInvCoreFm p₁ U₁ m₁ N₁ c₁ i₁ (var 0) :=
          Prf.hyp1.impE (le_of_lt ht₁)
        refine .orE (eq_or_ne (var 0) i₁) ?_ ?_
        · let ΔE := (var 0 ≐ i₁) :: Δ
          have hwEq : ΔE ⊢[PRAAx] filterRowPrefix p₁ U₁ m₁ N₁ i₁ c₁ (succ (var 0)) ≐ w₁ :=
            (filterRowPrefix_succ p₁ U₁ m₁ N₁ i₁ c₁ (var 0)).eqTrans (condVal_one (isEq_of_eq Prf.hyp0))
          have huEq : ΔE ⊢[PRAAx] filterUnitPrefix p₁ U₁ m₁ N₁ i₁ (succ (var 0)) ≐ u₁ :=
            (filterUnitPrefix_succ p₁ U₁ m₁ N₁ i₁ (var 0)).eqTrans (condVal_one (isEq_of_eq Prf.hyp0))
          have h1 := integralRect_congr (.eqRefl p₁) hwEq.eqSymm (.eqRefl one) (.eqRefl k₁) ih.andE₁.wk
          have h2 := peDivRect_congr_matEq hp₁.wk (matMul_congr_left V₁ one k₁ m₁ (matEq_of_eq hwEq))
            ih.andE₂.andE₁.wk
          have h3 : ΔE ⊢[PRAAx] filterZeroOthersFm p₁
              (filterRowPrefix p₁ U₁ m₁ N₁ i₁ c₁ (succ (var 0))) i₁ (succ (var 0)) := by
            refine .allI (.impI (.impI ?_))
            let Δ3 := neg (var 0 ≐ Syn.shift i₁) ::
              lt (var 0) (Syn.shift (succ (var 0))) :: ΔE.map Fm.shift
            have hwEq3 : Δ3 ⊢[PRAAx] Syn.shift (filterRowPrefix p₁ U₁ m₁ N₁ i₁ c₁ (succ (var 0))) ≐
                Syn.shift w₁ := by
              simpa only [Δ3, Fm.shift, Fm.subst_eq, Syn.shift] using hwEq.shift.wk.wk
            have hle3 : Δ3 ⊢[PRAAx] le (var 0) (Syn.shift (var 0)) := by
              have hlt : Δ3 ⊢[PRAAx] lt (var 0) (succ (Syn.shift (var 0))) := by
                simpa only [Δ3, Syn.shift, PTm.subst_succ] using (Prf.hyp1 : Δ3 ⊢[PRAAx] _)
              exact Common.le_of_lt_succ hlt
            refine .orE (lt_or_le (var 0) (Syn.shift (var 0))) ?_ ?_
            · let ΔA := lt (var 0) (Syn.shift (var 0)) :: Δ3
              have hPrev3 : ΔA ⊢[PRAAx] filterZeroOthersFm (Syn.shift p₁) (Syn.shift w₁)
                  (Syn.shift i₁) (Syn.shift (var 0)) := by
                simpa only [ΔA, Δ3, ΔE, Fm.shift, subst_filterZeroOthersFm, Syn.shift] using
                  ih.andE₂.andE₂.andE₁.wk.shift.wk.wk.wk
              have hAt := filterZeroOthers_at hPrev3 Prf.hyp0 Prf.hyp1
              have hp3 : ΔA ⊢[PRAAx] prime (Syn.shift p₁) := by
                simpa only [ΔA, Δ3, ΔE, Fm.shift, subst_prime, Syn.shift] using
                  hp₁.wk.shift.wk.wk.wk
              exact atLeast_of_rationalEq hp3
                (rationalEq_of_eq (cell_congr hwEq3.wk (.eqRefl zero) (.eqRefl (var 0)))) hAt
            · let ΔB := le (Syn.shift (var 0)) (var 0) :: Δ3
              have heq0 : ΔB ⊢[PRAAx] var 0 ≐ Syn.shift (var 0) := le_antisymm hle3.wk Prf.hyp0
              have heq1 : ΔB ⊢[PRAAx] Syn.shift (var 0) ≐ Syn.shift i₁ := by
                simpa only [ΔB, Δ3, ΔE, Fm.shift, Fm.subst_eq, Syn.shift] using
                  (Prf.hyp0 : ΔE ⊢[PRAAx] _).shift.wk.wk.wk
              exact .botE _ (.impE Prf.hyp1 (heq0.eqTrans heq1))
          have h4 := rationalEq_trans (rationalEq_of_eq (cell_congr hwEq (.eqRefl zero) (.eqRefl i₁)))
            (rationalEq_trans ih.andE₂.andE₂.andE₂.andE₁.wk
              (rationalEq_of_eq (multiply_congr (.eqRefl _) huEq.eqSymm)))
          have hu_unit : ΔE ⊢[PRAAx] _ := ih.andE₂.andE₂.andE₂.andE₂.wk
          have hvc := congr_value p₁ _ u₁ hp₁.wk hu_unit.andE₁ (rationalEq_of_eq huEq)
          have h5 : ΔE ⊢[PRAAx] nonzero (filterUnitPrefix p₁ U₁ m₁ N₁ i₁ (succ (var 0))) ⋏
              ZT.eq (value p₁ (filterUnitPrefix p₁ U₁ m₁ N₁ i₁ (succ (var 0)))) (ZT.ofNat zero) :=
            Prf.andI hvc.andE₁ (zt_eq_trans hvc.andE₂ hu_unit.andE₂)
          exact .andI h1 (.andI h2 (.andI h3 (.andI h4 h5)))
        · exact filterRow_step_props p₁ U₁ m₁ N₁ c₁ i₁ (var 0) hp₁.wk hU₁.wk hm₁.wk hNp₁.wk hi₁.wk
            ht₁.wk Prf.hyp0 ih.andE₁.wk ih.andE₂.andE₁.wk ih.andE₂.andE₂.andE₁.wk
            ih.andE₂.andE₂.andE₂.andE₁.wk ih.andE₂.andE₂.andE₂.andE₂.wk
      simpa only [p₁, U₁, m₁, N₁, c₁, i₁, subst_filterStepInvFm, hrepl p, hrepl U, hrepl m,
        hrepl N, hrepl c, hrepl i, Syn.subst_var, Syn.repl, Fin.cases_zero] using hstep
  have hit := hall.allE k
  have hit' : Γ ⊢[PRAAx] filterStepInvFm p U m N c i k := by
    rw [formula_filterStepInvB] at hit
    simpa only [p₁, U₁, m₁, N₁, c₁, i₁, subst_filterStepInvFm, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using hit
  exact Prf.impE hit' (le_refl k)

private theorem eigenMatrix_indep_mod_p_at (p U m N c i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hU : Γ ⊢[PRAAx] integralRect p U m m)
    (hm : Γ ⊢[PRAAx] lt zero m) (hNp : Γ ⊢[PRAAx] le N p)
    (hi : Γ ⊢[PRAAx] lt i (badResidueCount p U m N))
    (hcInt : Γ ⊢[PRAAx] integralRect p c one (badResidueCount p U m N))
    (hcvDiv : Γ ⊢[PRAAx] peDivRect p one
      (matMul c (eigenMatrix p U m N) one (badResidueCount p U m N) m) one m) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell c zero i) := by
  let k := badResidueCount p U m N
  let V := eigenMatrix p U m N
  let w := filterRowPrefix p U m N i c k
  let u := filterUnitPrefix p U m N i k
  have hFin := filterRow_ind_inv p U m N c i hp hU hm hNp hi hcInt hcvDiv
  have hwvDiv := hFin.andE₂.andE₁
  have hwZeroOthers := hFin.andE₂.andE₂.andE₁
  have hwDiag := hFin.andE₂.andE₂.andE₂.andE₁
  have huUnit := hFin.andE₂.andE₂.andE₂.andE₂
  let a_i := nthBadResidue p U m N i
  let v_i := eigenRow p a_i U m
  let d_i := eigenDualCol p a_i U m
  let q := matMul V d_i k m one
  let w_i := scaleMat (cell w zero i) (subMat (identityMat k) i zero one k) one k
  have hVInt := integralRect_eigenMatrix p U m N hp hU hm
  have heig_i := bad_residue_left_eigenvector p a_i U m hp hU hm
    (badResidueBit_one_imp p U m a_i hp hU (nthBadResidue_spec p U m N i hi).andE₂.andE₂)
  have hqInt : Γ ⊢[PRAAx] integralRect p q k one :=
    integralRect_matMul p V d_i k m one hp hVInt heig_i.andE₂.andE₁
  have hDiffDiv : Γ ⊢[PRAAx] peDivRect p one (matSub w w_i one k) one k := by
    refine peDivRect_intro_atLeast p one (matSub w w_i one k) one k hp ?_
    let p₂ := Syn.shift (Syn.shift p); let U₂ := Syn.shift (Syn.shift U)
    let m₂ := Syn.shift (Syn.shift m); let N₂ := Syn.shift (Syn.shift N)
    let c₂ := Syn.shift (Syn.shift c); let i₂ := Syn.shift (Syn.shift i)
    let k₂ := badResidueCount p₂ U₂ m₂ N₂
    let w₂ := filterRowPrefix p₂ U₂ m₂ N₂ i₂ c₂ k₂
    let w_i₂ := scaleMat (cell w₂ zero i₂) (subMat (identityMat k₂) i₂ zero one k₂) one k₂
    let Δ := lt (var 0) k₂ :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
      simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
        hp.shift.shift.wk.wk
    have hi₂ : Δ ⊢[PRAAx] lt i₂ k₂ := by
      simpa only [Δ, i₂, k₂, p₂, U₂, m₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt,
        subst_badResidueCount, Syn.shift] using hi.shift.shift.wk.wk
    have hj : Δ ⊢[PRAAx] lt (var 0) k₂ := Prf.hyp0
    have hr0 : Δ ⊢[PRAAx] var 1 ≐ zero := eq_zero_of_lt_one Prf.hyp1
    have hz1 : Δ ⊢[PRAAx] lt zero one := zero_lt_succ zero
    have hDiffCell : Δ ⊢[PRAAx] cell (matSub w₂ w_i₂ one k₂) (var 1) (var 0) ≐
        subtract (cell w₂ zero (var 0)) (cell w_i₂ zero (var 0)) :=
      (matSub_at w₂ w_i₂ one k₂ (var 1) (var 0) Prf.hyp1 hj).eqTrans
        (subtract_congr (cell_congr (.eqRefl _) hr0 (.eqRefl _))
          (cell_congr (.eqRefl _) hr0 (.eqRefl _)))
    have hWiCell : Δ ⊢[PRAAx] cell w_i₂ zero (var 0) ≐
        multiply (cell w₂ zero i₂) (cell (identityMat k₂) i₂ (var 0)) :=
      (scaleMat_at (cell w₂ zero i₂) (subMat (identityMat k₂) i₂ zero one k₂) one k₂ zero (var 0) hz1 hj).eqTrans
        (multiply_congr (.eqRefl _)
          ((subMat_at (identityMat k₂) i₂ zero one k₂ zero (var 0) hz1 hj).eqTrans
            (cell_congr (.eqRefl _) (add_zero i₂) (zero_add (var 0)))))
    have hOut : Δ ⊢[PRAAx] atLeast p₂ (ZT.ofNat one) (cell (matSub w₂ w_i₂ one k₂) (var 1) (var 0)) := by
      refine .orE (eq_or_ne (var 0) i₂) ?_ ?_
      · have hId : ((var 0 ≐ i₂) :: Δ) ⊢[PRAAx] cell (identityMat k₂) i₂ (var 0) ≐ scalarOne :=
          identityMat_diag k₂ i₂ (var 0) hi₂.wk hj.wk Prf.hyp0.eqSymm
        have hWiEq : ((var 0 ≐ i₂) :: Δ) ⊢[PRAAx] rationalEq (cell w_i₂ zero (var 0)) (cell w₂ zero (var 0)) :=
          rationalEq_trans
            (rationalEq_of_eq ((hWiCell.wk.eqTrans (multiply_congr (.eqRefl _) hId)).eqTrans
              (multiply_one_right (cell w₂ zero i₂))))
            (rationalEq_trans (rationalEq_recode (cell w₂ zero i₂))
              (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl zero) Prf.hyp0.eqSymm)))
        have hZero := rationalEq_trans (rationalEq_of_eq hDiffCell.wk)
          (rationalEq_trans (rationalEq_subtract_congr (rationalEq_refl _) hWiEq)
            (rationalEq_of_eq (subtract_self (cell w₂ zero (var 0)))))
        exact atLeast_of_rationalEq hp₂.wk hZero
          (atLeast_of_rationalEq_zero p₂ scalarZero (ZT.ofNat one) (rationalEq_refl scalarZero))
      · have hne' : (neg (var 0 ≐ i₂) :: Δ) ⊢[PRAAx] neg (i₂ ≐ var 0) :=
          .impI (.impE (Prf.hyp0 : (neg (var 0 ≐ i₂) :: Δ) ⊢[PRAAx] _).wk Prf.hyp0.eqSymm)
        have hId : (neg (var 0 ≐ i₂) :: Δ) ⊢[PRAAx] cell (identityMat k₂) i₂ (var 0) ≐ scalarZero :=
          identityMat_off k₂ i₂ (var 0) hi₂.wk hj.wk hne'
        have hWiZ : (neg (var 0 ≐ i₂) :: Δ) ⊢[PRAAx] cell w_i₂ zero (var 0) ≐ scalarZero :=
          (hWiCell.wk.eqTrans (multiply_congr (.eqRefl _) hId)).eqTrans (multiply_zero_right _)
        have hDiffRec := rationalEq_trans (rationalEq_of_eq ((hDiffCell.wk).eqTrans (subtract_congr (.eqRefl _) hWiZ)))
          (rationalEq_trans (rationalEq_of_eq (subtract_zero_right (cell w₂ zero (var 0))))
            (rationalEq_recode (cell w₂ zero (var 0))))
        have hwZero2 : (neg (var 0 ≐ i₂) :: Δ) ⊢[PRAAx] filterZeroOthersFm p₂ w₂ i₂ k₂ := by
          simpa only [Δ, p₂, U₂, m₂, N₂, c₂, i₂, k₂, w₂, w, k, Fm.shift, List.map_map,
            Function.comp_apply, subst_filterZeroOthersFm, subst_badResidueCount,
            subst_filterRowPrefix, Syn.shift] using hwZeroOthers.shift.shift.wk.wk.wk
        have hAtW := filterZeroOthers_at hwZero2 hj.wk Prf.hyp0
        exact atLeast_of_rationalEq hp₂.wk hDiffRec hAtW
    simpa only [Δ, p₂, U₂, m₂, N₂, c₂, i₂, k₂, w₂, w_i₂, w, w_i, k, Syn.shift, subst_atLeast, subst_cell,
      subst_matSub, subst_scaleMat, subst_subMat, subst_identityMat, subst_filterRowPrefix,
      subst_badResidueCount, ZT.subst_ofNat, subst_one, PTm.subst_zero] using hOut
  have hwqDiv : Γ ⊢[PRAAx] peDivRect p one (matMul w q one k one) one one :=
    peDivRect_congr_matEq hp (matEq_symm (matMul_assoc w V d_i one k m one))
      (peDivRect_matMul_right hp hwvDiv heig_i.andE₂.andE₁)
  have hDiffqDiv : Γ ⊢[PRAAx] peDivRect p one (matSub (matMul w q one k one) (matMul w_i q one k one) one one) one one :=
    peDivRect_congr_matEq hp (matEq_symm (matMul_sub_left w w_i q one k one))
      (peDivRect_matMul_right hp hDiffDiv hqInt)
  have hwiqDiv : Γ ⊢[PRAAx] peDivRect p one (matMul w_i q one k one) one one :=
    peDivRect_congr_matEq hp (matSub_recover (matMul w q one k one) (matMul w_i q one k one) one one)
      (peDivRect_matSub hp hwqDiv hDiffqDiv)
  have hCellReq : Γ ⊢[PRAAx] rationalEq (cell (matMul w_i q one k one) zero zero) (cell w zero i) := by
    have hi1 : Γ ⊢[PRAAx] le (i + one) k := le_congr (ipra_add_one i).eqSymm (.eqRefl k) hi
    have h01 : Γ ⊢[PRAAx] le (zero + one) one := le_of_eq_ipra (zero_add one)
    have eWi_1 : Γ ⊢[PRAAx] matEq (matMul w_i q one k one)
        (scaleMat (cell w zero i) (matMul (subMat (identityMat k) i zero one k) q one k one) one one) one one :=
      scaleMat_mul_right (cell w zero i) (subMat (identityMat k) i zero one k) q one k one
    have eWi_2 : Γ ⊢[PRAAx] matEq (matMul (subMat (identityMat k) i zero one k) q one k one)
        (subMat q i zero one one) one one :=
      matEq_trans (matMul_subMat_rows (identityMat k) q i one k k one hi1)
        (matEq_subMat hi1 h01 (matMul_id_left q k one))
    have eWi_cell : Γ ⊢[PRAAx] rationalEq (cell (matMul w_i q one k one) zero zero)
        (multiply (cell w zero i) (cell q i zero)) := by
      have hz1 : Γ ⊢[PRAAx] lt zero one := zero_lt_succ zero
      have eA := matEq_at (matEq_trans eWi_1 (scaleMat_congr_matEq (rationalEq_refl _) eWi_2)) hz1 hz1
      have eB := scaleMat_at (cell w zero i) (subMat q i zero one one) one one zero zero hz1 hz1
      have eC := (subMat_at q i zero one one zero zero hz1 hz1).eqTrans
        (cell_congr (.eqRefl q) (add_zero i) (zero_add zero))
      exact rationalEq_trans eA (rationalEq_of_eq (eB.eqTrans (multiply_congr (.eqRefl _) eC)))
    have eq_cell : Γ ⊢[PRAAx] rationalEq (cell q i zero) scalarOne := by
      have hSubQ := matEq_trans
        (matEq_symm (matMul_subMat_rows V d_i i one k m one hi1))
        (matEq_trans (matMul_congr_left d_i one m one (eigenMatrix_row_eq p U m N i hi))
          heig_i.andE₂.andE₂.andE₂)
      have hz1 : Γ ⊢[PRAAx] lt zero one := zero_lt_succ zero
      have eSub := (subMat_at q i zero one one zero zero hz1 hz1).eqTrans
        (cell_congr (.eqRefl q) (add_zero i) (zero_add zero))
      exact rationalEq_trans (rationalEq_symm (rationalEq_of_eq eSub))
        (rationalEq_trans (matEq_at hSubQ hz1 hz1)
          (rationalEq_of_eq (identityMat_diag one zero zero hz1 hz1 (.eqRefl zero))))
    exact rationalEq_trans eWi_cell
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) eq_cell)
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right (cell w zero i)))
          (rationalEq_recode (cell w zero i))))
  have hAtW : Γ ⊢[PRAAx] atLeast p (ZT.ofNat one) (cell w zero i) :=
    peDivRect_one_matMul_atLeast hp hwiqDiv hCellReq
  exact atLeast_of_mul_unit hp huUnit
    (atLeast_of_rationalEq hp (rationalEq_symm hwDiag) hAtW)

/-- Any `1 × k` integral relation killing `eigenMatrix p U m N` mod `p` has all entries
divisible by `p` (mod-`p` linear independence of extracted eigenvectors). -/
theorem eigenMatrix_indep_mod_p (p U m N c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) (hm : Γ ⊢[PRAAx] lt zero m) (hNp : Γ ⊢[PRAAx] le N p)
    (hcInt : Γ ⊢[PRAAx] integralRect p c one (badResidueCount p U m N))
    (hcvDiv : Γ ⊢[PRAAx] peDivRect p one
      (matMul c (eigenMatrix p U m N) one (badResidueCount p U m N) m) one m) :
    Γ ⊢[PRAAx] peDivRect p one c one (badResidueCount p U m N) := by
  refine peDivRect_intro_atLeast p one c one (badResidueCount p U m N) hp ?_
  let p₂ := Syn.shift (Syn.shift p); let U₂ := Syn.shift (Syn.shift U)
  let m₂ := Syn.shift (Syn.shift m); let N₂ := Syn.shift (Syn.shift N)
  let c₂ := Syn.shift (Syn.shift c)
  let k₂ := badResidueCount p₂ U₂ m₂ N₂
  let Δ := lt (var 0) k₂ :: lt (var 1) one :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
      hp.shift.shift.wk.wk
  have hU₂ : Δ ⊢[PRAAx] integralRect p₂ U₂ m₂ m₂ := by
    simpa only [Δ, p₂, U₂, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect,
      Syn.shift] using hU.shift.shift.wk.wk
  have hm₂ : Δ ⊢[PRAAx] lt zero m₂ := by
    simpa only [Δ, m₂, Fm.shift, List.map_map, Function.comp_apply, subst_lt, PTm.subst_zero,
      Syn.shift] using hm.shift.shift.wk.wk
  have hNp₂ : Δ ⊢[PRAAx] le N₂ p₂ := by
    simpa only [Δ, N₂, p₂, Fm.shift, List.map_map, Function.comp_apply, subst_le, Syn.shift] using
      hNp.shift.shift.wk.wk
  have hcInt₂ : Δ ⊢[PRAAx] integralRect p₂ c₂ one k₂ := by
    simpa only [Δ, p₂, c₂, k₂, U₂, m₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, subst_badResidueCount, subst_one, Syn.shift] using hcInt.shift.shift.wk.wk
  have hcvDiv₂ : Δ ⊢[PRAAx] peDivRect p₂ one (matMul c₂ (eigenMatrix p₂ U₂ m₂ N₂) one k₂ m₂) one m₂ := by
    simpa only [Δ, p₂, c₂, k₂, U₂, m₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_peDivRect, subst_matMul, subst_eigenMatrix, subst_badResidueCount, subst_one,
      Syn.shift] using hcvDiv.shift.shift.wk.wk
  have hAt := eigenMatrix_indep_mod_p_at p₂ U₂ m₂ N₂ c₂ (var 0) hp₂ hU₂ hm₂ hNp₂ Prf.hyp0 hcInt₂ hcvDiv₂
  have hCell : Δ ⊢[PRAAx] cell c₂ (var 1) (var 0) ≐ cell c₂ zero (var 0) :=
    cell_congr (.eqRefl c₂) (eq_zero_of_lt_one Prf.hyp1) (.eqRefl (var 0))
  have hRes := atLeast_of_rationalEq hp₂ (rationalEq_of_eq hCell) hAt
  simpa only [Δ, p₂, c₂, k₂, U₂, m₂, N₂, Syn.shift, subst_atLeast, subst_cell, subst_badResidueCount,
    ZT.subst_ofNat, subst_one] using hRes

/-- **Main Eigenvalue Count Bound**: for an `m × m` `p`-integral matrix `U` and `N ≤ p`,
at most `m` residues `a < N` satisfy `determinant (a I_m - U) m ≡ 0 (mod p)`. -/
theorem badResidueCount_le_dim (p U m N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) (hNp : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] le (badResidueCount p U m N) m := by
  let k := badResidueCount p U m N
  refine .orE (lt_or_le zero m) ?_ ?_
  · refine .orE (lt_or_le m k) ?_ Prf.hyp0
    let Δ := lt m k :: lt zero m :: Γ
    have hp' : Δ ⊢[PRAAx] prime p := hp.wk.wk
    have hU' : Δ ⊢[PRAAx] integralRect p U m m := hU.wk.wk
    have hm' : Δ ⊢[PRAAx] lt zero m := Prf.hyp1
    have hNp' : Δ ⊢[PRAAx] le N p := hNp.wk.wk
    have hmk : Δ ⊢[PRAAx] lt m k := Prf.hyp0
    let V := eigenMatrix p U m N
    have hVInt : Δ ⊢[PRAAx] integralRect p V k m := integralRect_eigenMatrix p U m N hp' hU' hm'
    let S := smithS p V k m
    let L := smithL p V k m
    let Linv := smithLinv p V k m
    let R := smithR p V k m
    let Rinv := smithRinv p V k m
    let c := subMat L m zero one k
    have hL_uni := local_smith_unimodular_left p V k m hp' hVInt
    have hR_uni := local_smith_unimodular_right p V k m hp' hVInt
    have hFact := local_smith_factorization p V k m hp' hVInt
    have hm1 : Δ ⊢[PRAAx] le (m + one) k := le_congr (ipra_add_one m).eqSymm (.eqRefl k) hmk
    have hk0 : Δ ⊢[PRAAx] le (zero + k) k := le_of_eq_ipra (zero_add k)
    have hS0 : Δ ⊢[PRAAx] matEq (subMat S m zero one m) (zeroMat one m) one m := by
      refine matEq_intro (subMat S m zero one m) (zeroMat one m) one m ?_
      let Δ2 := lt (var 0) (Syn.shift (Syn.shift m)) :: lt (var 1) one :: Δ.map (Fm.shift ∘ Fm.shift)
      have hp2 : Δ2 ⊢[PRAAx] prime (Syn.shift (Syn.shift p)) := by
        simpa only [Δ2, Fm.shift, List.map_map, Function.comp_apply, subst_prime, Syn.shift] using
          hp'.shift.shift.wk.wk
      have hV2 : Δ2 ⊢[PRAAx] integralRect (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift V))
          (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift m)) := by
        simpa only [Δ2, Fm.shift, List.map_map, Function.comp_apply, subst_integralRect, Syn.shift] using
          hVInt.shift.shift.wk.wk
      have hmk2 : Δ2 ⊢[PRAAx] lt (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift k)) := by
        simpa only [Δ2, Fm.shift, List.map_map, Function.comp_apply, subst_lt, Syn.shift] using
          hmk.shift.shift.wk.wk
      have hj2 : Δ2 ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift m)) := Prf.hyp0
      have hOff := local_smith_off_diag_zero (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift V))
        (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m)) (var 0)
        hp2 hV2 hmk2 hj2 (ipra_ne_of_gt hj2)
      have hL2 : Δ2 ⊢[PRAAx] cell (subMat (smithS (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift V))
          (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift m))) (Syn.shift (Syn.shift m)) zero one
          (Syn.shift (Syn.shift m))) (var 1) (var 0) ≐
          cell (smithS (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift V))
            (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift m))) (Syn.shift (Syn.shift m)) (var 0) :=
        (subMat_at _ _ _ _ _ (var 1) (var 0) Prf.hyp1 hj2).eqTrans
          (cell_congr (.eqRefl _) ((congrAdd (.eqRefl _) (eq_zero_of_lt_one Prf.hyp1)).eqTrans
            (add_zero _)) (zero_add (var 0)))
      have hR2 : Δ2 ⊢[PRAAx] cell (zeroMat one (Syn.shift (Syn.shift m))) (var 1) (var 0) ≐ scalarZero :=
        zeroMat_at one (Syn.shift (Syn.shift m)) (var 1) (var 0) Prf.hyp1 hj2
      have hEq := rationalEq_trans (rationalEq_of_eq hL2) (rationalEq_trans hOff (rationalEq_symm (rationalEq_of_eq hR2)))
      simpa only [Δ2, S, Syn.shift, subst_subMat, subst_smithS, subst_zeroMat, subst_one,
        PTm.subst_zero] using hEq
    have hLV_eq : Δ ⊢[PRAAx] matEq (matMul L V k k m) (matMul S Rinv k m m) k m := by
      have p1 : Δ ⊢[PRAAx] matEq (matMul S Rinv k m m)
          (matMul (matMul (matMul L V k k m) R k m m) Rinv k m m) k m :=
        matMul_congr_left Rinv k m m hFact
      have p2 : Δ ⊢[PRAAx] matEq (matMul (matMul (matMul L V k k m) R k m m) Rinv k m m)
          (matMul (matMul L V k k m) (matMul R Rinv m m m) k m m) k m :=
        matMul_assoc (matMul L V k k m) R Rinv k m m m
      have p3 : Δ ⊢[PRAAx] matEq (matMul (matMul L V k k m) (matMul R Rinv m m m) k m m)
          (matMul (matMul L V k k m) (identityMat m) k m m) k m :=
        matMul_congr_right (matMul L V k k m) k m m hR_uni.andE₂.andE₂.andE₁
      exact matEq_symm (matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matMul_id_right _ k m))))
    have hcV_eq : Δ ⊢[PRAAx] matEq (matMul c V one k m) (zeroMat one m) one m := by
      have e1 := matMul_subMat_rows L V m one k k m hm1
      have e2 := matEq_subMat hm1 (le_of_eq_ipra (zero_add m)) hLV_eq
      have e3 := matEq_symm (matMul_subMat_rows S Rinv m one k m m hm1)
      have e4 := matMul_congr_left Rinv one m m hS0
      have e5 : Δ ⊢[PRAAx] _ := matMul_zero_left one m m Rinv
      exact matEq_trans e1 (matEq_trans e2 (matEq_trans e3 (matEq_trans e4 e5)))
    have hcInt : Δ ⊢[PRAAx] integralRect p c one k :=
      integralRect_subMat p L m zero one k k k hm1 hk0 hL_uni.andE₁
    have hcDiv : Δ ⊢[PRAAx] peDivRect p one c one k :=
      eigenMatrix_indep_mod_p p U m N c hp' hU' hm' hNp' hcInt
        (peDivRect_congr_matEq hp' hcV_eq (peDivRect_zeroMat p one one m hp'))
    exact .botE _ (.impE (unimodular_row_not_peDiv p L Linv k m hp' hL_uni hmk) hcDiv)
  · have hm0 : (le m zero :: Γ) ⊢[PRAAx] m ≐ zero := le_antisymm Prf.hyp0 (zero_le m)
    have hk0 : (le m zero :: Γ) ⊢[PRAAx] k ≐ zero := by
      have hcon : (le m zero :: Γ) ⊢[PRAAx] badResidueCount p U m N ≐ badResidueCount p U zero N := by
        ipra_congr (badResidueCount (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl p, .eqRefl U, hm0, .eqRefl N] using [subst_badResidueCount]
      exact hcon.eqTrans (badResidueCount_dim_zero p U N hp.wk)
    exact le_congr hk0.eqSymm hm0.eqSymm (le_refl zero)

/-! ## Section 4: Explicit Bounded Good-Unit Finders -/

/-- First unit residue `1 ≤ u < p` with `charMat u U m` unimodular at `p`. -/
def goodUnitSingle (p U m : PTm n) : PTm n :=
  firstGoodUnit badResidueBody (badResidueParam p U m) p

ipra_subst goodUnitSingle [subst_firstGoodUnit, subst_badResidueParam]

/-- When `m + 1 < p` and `U` is `m × m` `p`-integral, `u := goodUnitSingle p U m` satisfies
`1 ≤ u < p`, `scalarOfNat u` is a `p`-unit, and `charMat u U m` is `p`-unimodular. -/
theorem exists_good_unit_single (p U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU : Γ ⊢[PRAAx] integralRect p U m m) (hm : Γ ⊢[PRAAx] lt (m + one) p) :
    let u := goodUnitSingle p U m
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      unimodular p (charMat u U m) (localSmithInv p (charMat u U m) m) m := by
  intro u
  have hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift p) ⟶
      (inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐ zero) ⋎
      (inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐ one)) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let U₁ := Syn.shift U; let m₁ := Syn.shift m
    have hAt : (lt (var 0) p₁ :: Γ.map Fm.shift) ⊢[PRAAx]
        inst2 badResidueBody (var 0) (Syn.shift (badResidueParam p U m)) ≐
          badResidueBit p₁ U₁ m₁ (var 0) := by
      simpa only [p₁, U₁, m₁, subst_badResidueParam, Syn.shift] using
        (badResidueBody_at (Γ := lt (var 0) p₁ :: Γ.map Fm.shift) p₁ U₁ m₁ (var 0))
    refine .orE (badResidueBit_zero_or_one p₁ U₁ m₁ (var 0))
      (.orI₁ (hAt.wk.eqTrans Prf.hyp0)) (.orI₂ (hAt.wk.eqTrans Prf.hyp0))
  have hroom : Γ ⊢[PRAAx] lt (badResidueCount p U m p + one) p :=
    lt_of_le_of_lt (add_le_add_right one (badResidueCount_le_dim p U m p hp hU (le_refl p))) hm
  have hfg := firstGoodUnit_spec badResidueBody (badResidueParam p U m) p hbits hroom
  have hgood : Γ ⊢[PRAAx] badResidueBit p U m u ≐ zero :=
    (badResidueBody_at p U m u).eqSymm.eqTrans hfg.andE₂.andE₂
  have hunit := scalarOfNat_unit p u hp hfg.andE₁ hfg.andE₂.andE₁
  have huni := charMat_unimodular_of_good p u U m hp hU hgood
  exact .andI hfg.andE₁ (.andI hfg.andE₂.andE₁ (.andI hunit.andE₁ (.andI hunit.andE₂ huni)))

/-- Joint bad-residue bit `max(badResidueBit p U₁ m a, badResidueBit p U₂ m a)` (`0` or `1`). -/
def pairBadBit (p U₁ U₂ m a : PTm n) : PTm n :=
  condVal (isEq (badResidueBit p U₁ m a) one) one (badResidueBit p U₂ m a)

ipra_subst pairBadBit [subst_condVal, subst_isEq, subst_badResidueBit, subst_one]

theorem pairBadBit_congr {p p' U₁ U₁' U₂ U₂' m m' a a' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hU₁ : Γ ⊢[PRAAx] U₁ ≐ U₁')
    (hU₂ : Γ ⊢[PRAAx] U₂ ≐ U₂') (hm : Γ ⊢[PRAAx] m ≐ m') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] pairBadBit p U₁ U₂ m a ≐ pairBadBit p' U₁' U₂' m' a' := by
  ipra_congr (pairBadBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, hU₁, hU₂, hm, ha] using [subst_pairBadBit]

theorem pairBadBit_zero_or_one (p U₁ U₂ m a : PTm n) :
    Γ ⊢[PRAAx] (pairBadBit p U₁ U₂ m a ≐ zero) ⋎ (pairBadBit p U₁ U₂ m a ≐ one) := by
  refine .orE (badResidueBit_zero_or_one p U₁ m a) ?_ ?_
  · let Δ0 := (badResidueBit p U₁ m a ≐ zero) :: Γ
    have hne1 : Δ0 ⊢[PRAAx] neg (badResidueBit p U₁ m a ≐ one) :=
      .impI (lt_irrefl one Fm.bot
        (lt_congr (Prf.hyp1.eqSymm.eqTrans Prf.hyp0) (.eqRefl one) (zero_lt_succ zero)))
    have hcond : Δ0 ⊢[PRAAx] pairBadBit p U₁ U₂ m a ≐ badResidueBit p U₂ m a :=
      condVal_zero (isEq_of_ne hne1)
    refine .orE (badResidueBit_zero_or_one p U₂ m a)
      (.orI₁ (hcond.wk.eqTrans Prf.hyp0)) (.orI₂ (hcond.wk.eqTrans Prf.hyp0))
  · exact .orI₂ (condVal_one (isEq_of_eq Prf.hyp0))

theorem pairBadBit_le_add (p U₁ U₂ m a : PTm n) :
    Γ ⊢[PRAAx] le (pairBadBit p U₁ U₂ m a) (badResidueBit p U₁ m a + badResidueBit p U₂ m a) := by
  refine .orE (badResidueBit_zero_or_one p U₁ m a) ?_ ?_
  · let Δ0 := (badResidueBit p U₁ m a ≐ zero) :: Γ
    have hne1 : Δ0 ⊢[PRAAx] neg (badResidueBit p U₁ m a ≐ one) :=
      .impI (lt_irrefl one Fm.bot
        (lt_congr (Prf.hyp1.eqSymm.eqTrans Prf.hyp0) (.eqRefl one) (zero_lt_succ zero)))
    have hcond : Δ0 ⊢[PRAAx] pairBadBit p U₁ U₂ m a ≐ badResidueBit p U₂ m a :=
      condVal_zero (isEq_of_ne hne1)
    have hsum : Δ0 ⊢[PRAAx] badResidueBit p U₁ m a + badResidueBit p U₂ m a ≐ badResidueBit p U₂ m a :=
      (congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)
    exact le_congr hcond.eqSymm hsum.eqSymm (le_refl _)
  · let Δ1 := (badResidueBit p U₁ m a ≐ one) :: Γ
    have hcond : Δ1 ⊢[PRAAx] pairBadBit p U₁ U₂ m a ≐ one := condVal_one (isEq_of_eq Prf.hyp0)
    have hsum : Δ1 ⊢[PRAAx] badResidueBit p U₁ m a + badResidueBit p U₂ m a ≐
        one + badResidueBit p U₂ m a :=
      congrAdd Prf.hyp0 (.eqRefl _)
    exact le_congr hcond.eqSymm hsum.eqSymm (le_add_right one _)

theorem pairBadBit_zero_imp (p U₁ U₂ m a : PTm n)
    (h : Γ ⊢[PRAAx] pairBadBit p U₁ U₂ m a ≐ zero) :
    Γ ⊢[PRAAx] badResidueBit p U₁ m a ≐ zero ⋏ badResidueBit p U₂ m a ≐ zero := by
  refine .orE (badResidueBit_zero_or_one p U₁ m a) ?_ ?_
  · let Δ0 := (badResidueBit p U₁ m a ≐ zero) :: Γ
    have hne1 : Δ0 ⊢[PRAAx] neg (badResidueBit p U₁ m a ≐ one) :=
      .impI (lt_irrefl one Fm.bot
        (lt_congr (Prf.hyp1.eqSymm.eqTrans Prf.hyp0) (.eqRefl one) (zero_lt_succ zero)))
    have hcond : Δ0 ⊢[PRAAx] pairBadBit p U₁ U₂ m a ≐ badResidueBit p U₂ m a :=
      condVal_zero (isEq_of_ne hne1)
    exact .andI Prf.hyp0 (hcond.eqSymm.eqTrans h.wk)
  · have h10 : ((badResidueBit p U₁ m a ≐ one) :: Γ) ⊢[PRAAx] one ≐ zero :=
      (condVal_one (isEq_of_eq Prf.hyp0)).eqSymm.eqTrans h.wk
    exact .botE _ (lt_irrefl one Fm.bot (lt_congr h10.eqSymm (.eqRefl one) (zero_lt_succ zero)))

def pairBadParam (p U₁ U₂ m : PTm n) : PTm n := pairT (pairT p U₁) (pairT U₂ m)

ipra_subst pairBadParam [subst_pairT]

private theorem pairBadParam_unpack (p U₁ U₂ m : PTm n) :
    let param := pairBadParam p U₁ U₂ m
    Γ ⊢[PRAAx] fstT (fstT param) ≐ p ⋏ sndT (fstT param) ≐ U₁ ⋏
      fstT (sndT param) ≐ U₂ ⋏ sndT (sndT param) ≐ m := by
  intro param
  have hL : Γ ⊢[PRAAx] fstT param ≐ pairT p U₁ := fst_pair _ _
  have hR : Γ ⊢[PRAAx] sndT param ≐ pairT U₂ m := snd_pair _ _
  exact .andI ((congrFst hL).eqTrans (fst_pair p U₁))
    (.andI ((congrSnd hL).eqTrans (snd_pair p U₁))
      (.andI ((congrFst hR).eqTrans (fst_pair U₂ m)) ((congrSnd hR).eqTrans (snd_pair U₂ m))))

private def pairBadBody : PTm 2 :=
  let a := var 0; let param := var 1
  pairBadBit (fstT (fstT param)) (sndT (fstT param)) (fstT (sndT param)) (sndT (sndT param)) a

theorem pairBadBody_at (p U₁ U₂ m a : PTm n) :
    Γ ⊢[PRAAx] inst2 pairBadBody a (pairBadParam p U₁ U₂ m) ≐ pairBadBit p U₁ U₂ m a := by
  have un := pairBadParam_unpack (Γ := Γ) p U₁ U₂ m
  simp only [pairBadBody, inst2, subst_pairBadBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact pairBadBit_congr un.andE₁ un.andE₂.andE₁ un.andE₂.andE₂.andE₁ un.andE₂.andE₂.andE₂
    (.eqRefl a)

private def pairSumLeB {k : ℕ} (p U₁ U₂ m t : PTm k) : BFm k :=
  BFm.le (bitSum pairBadBody (pairBadParam p U₁ U₂ m) t)
    (badResidueCount p U₁ m t + badResidueCount p U₂ m t)

private def pairSumLeFm (p U₁ U₂ m t : PTm n) : Fm PTm n :=
  le (bitSum pairBadBody (pairBadParam p U₁ U₂ m) t)
    (badResidueCount p U₁ m t + badResidueCount p U₂ m t)

@[simp] private theorem subst_pairSumLeFm {l : ℕ} (σ : Fin n → PTm l)
    (p U₁ U₂ m t : PTm n) :
    (pairSumLeFm p U₁ U₂ m t).subst σ =
      pairSumLeFm (Syn.subst σ p) (Syn.subst σ U₁) (Syn.subst σ U₂) (Syn.subst σ m)
        (Syn.subst σ t) := by
  simp only [pairSumLeFm, subst_le, subst_bitSum, subst_pairBadParam, PTm.subst_add,
    subst_badResidueCount]

private theorem formula_pairSumLeB {k : ℕ} (p U₁ U₂ m t : PTm k) :
    formula (pairSumLeB p U₁ U₂ m t) = pairSumLeFm p U₁ U₂ m t := rfl

theorem bitSum_pairBadBody_le (p U₁ U₂ m t : PTm n) :
    Γ ⊢[PRAAx] le (bitSum pairBadBody (pairBadParam p U₁ U₂ m) t)
      (badResidueCount p U₁ m t + badResidueCount p U₂ m t) := by
  let p₁ := Syn.shift p; let U₁' := Syn.shift U₁; let U₂' := Syn.shift U₂; let m₁ := Syn.shift m
  let B := pairSumLeB p₁ U₁' U₂' m₁ (var 0)
  have hall : Γ ⊢[PRAAx] .all (formula B) := by
    refine induction_of_formula B (formula_pairSumLeB p₁ U₁' U₂' m₁ (var 0)) ?_ ?_
    · simp only [p₁, U₁', U₂', m₁, subst_pairSumLeFm, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      have hL : Γ ⊢[PRAAx] bitSum pairBadBody (pairBadParam p U₁ U₂ m) zero ≐ zero :=
        bitSum_zero pairBadBody _
      have hR : Γ ⊢[PRAAx] badResidueCount p U₁ m zero + badResidueCount p U₂ m zero ≐ zero :=
        (congrAdd (badResidueCount_zero p U₁ m) (badResidueCount_zero p U₂ m)).eqTrans (add_zero zero)
      exact le_congr hL.eqSymm hR.eqSymm (le_refl zero)
    · have hrepl : ∀ x : PTm n, Syn.subst (Syn.repl (succ (var 0))) (Syn.shift x) = Syn.shift x := by
        intro x
        calc
          Syn.subst (Syn.repl (succ (var 0))) (Syn.shift x) =
              Syn.subst (fun j => Syn.repl (succ (var 0)) j.succ) x := Syn.subst_shift _ x
          _ = Syn.shift x := by simp [Syn.repl, Syn.shift]
      have hstep : (pairSumLeFm p₁ U₁' U₂' m₁ (var 0) :: Γ.map Fm.shift) ⊢[PRAAx]
          pairSumLeFm p₁ U₁' U₂' m₁ (succ (var 0)) := by
        let Δ := pairSumLeFm p₁ U₁' U₂' m₁ (var 0) :: Γ.map Fm.shift
        have hih : Δ ⊢[PRAAx] le (bitSum pairBadBody (pairBadParam p₁ U₁' U₂' m₁) (var 0))
            (badResidueCount p₁ U₁' m₁ (var 0) + badResidueCount p₁ U₂' m₁ (var 0)) := Prf.hyp0
        have hbit : Δ ⊢[PRAAx] le (pairBadBit p₁ U₁' U₂' m₁ (var 0))
            (badResidueBit p₁ U₁' m₁ (var 0) + badResidueBit p₁ U₂' m₁ (var 0)) :=
          pairBadBit_le_add p₁ U₁' U₂' m₁ (var 0)
        have hsum : Δ ⊢[PRAAx] le
            (bitSum pairBadBody (pairBadParam p₁ U₁' U₂' m₁) (var 0) +
              pairBadBit p₁ U₁' U₂' m₁ (var 0))
            ((badResidueCount p₁ U₁' m₁ (var 0) + badResidueCount p₁ U₂' m₁ (var 0)) +
              (badResidueBit p₁ U₁' m₁ (var 0) + badResidueBit p₁ U₂' m₁ (var 0))) :=
          Common.add_le_add hih hbit
        have eL : Δ ⊢[PRAAx] bitSum pairBadBody (pairBadParam p₁ U₁' U₂' m₁) (succ (var 0)) ≐
            bitSum pairBadBody (pairBadParam p₁ U₁' U₂' m₁) (var 0) +
              pairBadBit p₁ U₁' U₂' m₁ (var 0) :=
          (bitSum_succ pairBadBody _ (var 0)).eqTrans
            (congrAdd (.eqRefl _) (pairBadBody_at p₁ U₁' U₂' m₁ (var 0)))
        let s1 := badResidueCount p₁ U₁' m₁ (var 0)
        let s2 := badResidueCount p₁ U₂' m₁ (var 0)
        let b1 := badResidueBit p₁ U₁' m₁ (var 0)
        let b2 := badResidueBit p₁ U₂' m₁ (var 0)
        have eRearr : Δ ⊢[PRAAx] (s1 + s2) + (b1 + b2) ≐ (s1 + b1) + (s2 + b2) :=
          (add_assoc s1 s2 (b1 + b2)).eqTrans
            ((congrAdd (.eqRefl s1)
              ((add_assoc s2 b1 b2).eqSymm.eqTrans
                ((congrAdd (add_comm s2 b1) (.eqRefl b2)).eqTrans (add_assoc b1 s2 b2)))).eqTrans
              (add_assoc s1 b1 (s2 + b2)).eqSymm)
        have eR : Δ ⊢[PRAAx] badResidueCount p₁ U₁' m₁ (succ (var 0)) +
            badResidueCount p₁ U₂' m₁ (succ (var 0)) ≐ (s1 + s2) + (b1 + b2) :=
          (congrAdd (badResidueCount_succ p₁ U₁' m₁ (var 0))
            (badResidueCount_succ p₁ U₂' m₁ (var 0))).eqTrans eRearr.eqSymm
        exact le_congr eL.eqSymm eR.eqSymm hsum
      simpa only [p₁, U₁', U₂', m₁, subst_pairSumLeFm, hrepl p, hrepl U₁, hrepl U₂, hrepl m,
        Syn.subst_var, Syn.repl, Fin.cases_zero] using hstep
  have hit := hall.allE t
  rw [formula_pairSumLeB] at hit
  exact (by simpa only [p₁, U₁', U₂', m₁, subst_pairSumLeFm, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using hit : Γ ⊢[PRAAx] pairSumLeFm p U₁ U₂ m t)

/-- First unit residue `1 ≤ u < p` making both `charMat u U₁ m` and `charMat u U₂ m` unimodular at `p`. -/
def goodUnitPair (p U₁ U₂ m : PTm n) : PTm n :=
  firstGoodUnit pairBadBody (pairBadParam p U₁ U₂ m) p

ipra_subst goodUnitPair [subst_firstGoodUnit, subst_pairBadParam]

/-- When `2 m + 1 < p` and `U₁, U₂` are `m × m` `p`-integral matrices, `u := goodUnitPair p U₁ U₂ m`
satisfies `1 ≤ u < p`, `scalarOfNat u` is a `p`-unit, and both `charMat u U₁ m` and `charMat u U₂ m`
are `p`-unimodular. -/
theorem exists_good_unit_pair (p U₁ U₂ m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hU₁ : Γ ⊢[PRAAx] integralRect p U₁ m m) (hU₂ : Γ ⊢[PRAAx] integralRect p U₂ m m)
    (hm : Γ ⊢[PRAAx] lt (two * m + one) p) :
    let u := goodUnitPair p U₁ U₂ m
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      unimodular p (charMat u U₁ m) (localSmithInv p (charMat u U₁ m) m) m ⋏
      unimodular p (charMat u U₂ m) (localSmithInv p (charMat u U₂ m) m) m := by
  intro u
  have hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift p) ⟶
      (inst2 pairBadBody (var 0) (Syn.shift (pairBadParam p U₁ U₂ m)) ≐ zero) ⋎
      (inst2 pairBadBody (var 0) (Syn.shift (pairBadParam p U₁ U₂ m)) ≐ one)) := by
    refine .allI (.impI ?_)
    let p₁ := Syn.shift p; let U₁' := Syn.shift U₁; let U₂' := Syn.shift U₂; let m₁ := Syn.shift m
    have hAt : (lt (var 0) p₁ :: Γ.map Fm.shift) ⊢[PRAAx]
        inst2 pairBadBody (var 0) (Syn.shift (pairBadParam p U₁ U₂ m)) ≐
          pairBadBit p₁ U₁' U₂' m₁ (var 0) := by
      simpa only [p₁, U₁', U₂', m₁, subst_pairBadParam, Syn.shift] using
        (pairBadBody_at (Γ := lt (var 0) p₁ :: Γ.map Fm.shift) p₁ U₁' U₂' m₁ (var 0))
    refine .orE (pairBadBit_zero_or_one p₁ U₁' U₂' m₁ (var 0))
      (.orI₁ (hAt.wk.eqTrans Prf.hyp0)) (.orI₂ (hAt.wk.eqTrans Prf.hyp0))
  have hle1 := badResidueCount_le_dim p U₁ m p hp hU₁ (le_refl p)
  have hle2 := badResidueCount_le_dim p U₂ m p hp hU₂ (le_refl p)
  have hsum : Γ ⊢[PRAAx] le (bitSum pairBadBody (pairBadParam p U₁ U₂ m) p) (two * m) :=
    le_congr (.eqRefl _) (two_mul_eq m).eqSymm
      (le_trans (bitSum_pairBadBody_le p U₁ U₂ m p) (Common.add_le_add hle1 hle2))
  have hroom : Γ ⊢[PRAAx] lt (bitSum pairBadBody (pairBadParam p U₁ U₂ m) p + one) p :=
    lt_of_le_of_lt (add_le_add_right one hsum) hm
  have hfg := firstGoodUnit_spec pairBadBody (pairBadParam p U₁ U₂ m) p hbits hroom
  have hzero : Γ ⊢[PRAAx] pairBadBit p U₁ U₂ m u ≐ zero :=
    (pairBadBody_at p U₁ U₂ m u).eqSymm.eqTrans hfg.andE₂.andE₂
  have hboth := pairBadBit_zero_imp p U₁ U₂ m u hzero
  have hunit := scalarOfNat_unit p u hp hfg.andE₁ hfg.andE₂.andE₁
  have huni₁ := charMat_unimodular_of_good p u U₁ m hp hU₁ hboth.andE₁
  have huni₂ := charMat_unimodular_of_good p u U₂ m hp hU₂ hboth.andE₂
  exact .andI hfg.andE₁ (.andI hfg.andE₂.andE₁
    (.andI hunit.andE₁ (.andI hunit.andE₂ (.andI huni₁ huni₂))))

/-! ## Section 5: Axiom Audit -/

#print axioms scalarOfNat_sub_unit_ne
#print axioms bad_residue_left_eigenvector
#print axioms eigenMatrix_indep_mod_p
#print axioms badResidueCount_le_dim
#print axioms exists_good_unit_single
#print axioms exists_good_unit_pair

end LeanProofs.IPRA.Analysis.RationalLocalEigenvalueCount





