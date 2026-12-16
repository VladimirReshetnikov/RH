import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalEigenvalueCount
import IPRADerivations.Core.SumOrder

/-!
# Constructive `p`-Local Tilting Descent and Profile-Rank Calculus

General `p`-local linear algebra module (outside `GRH/`) formalizing the module-lattice tilting
lemma `New.Selmer.tilting` and two-precision profile-rank descent (`firstFullCut`, `profileRank`,
from `grh/.../Selmer/Descent.lean`) purely constructively inside iPRA:

- **Section 0**: Matrix subtraction/scaling helpers, `peDivRect` right-inverse multiplication,
  tilted maps `tiltMap a Eγ Eφ r m := scalarOfNat a · Eγ - Eφ`, strict `subModLattice` / `modLen`
  characterization (`subModLattice_rev_of_modLen_eq`, `modLen_lt_of_proper_subModLattice`), and
  strict length drop for `tiltingTargetLattice` when `Eφ` fails to map into `imLattice`.
- **Section 1**: Constructive tilting sum lattice `tiltingSumLattice` over `a < p`, closure under
  `Eφ` into `imLattice` (`tiltingSumLattice_maps_into_own_im`, `tiltingSumLattice_maps_into_base_im`),
  and the induced endomorphism matrix `tiltingMatrix` on `imLattice`.
- **Section 2**: Tilting length inequalities under unimodular or good characteristic matrix
  (`tilting_modLen_le_of_unimodular`, `tilting_modLen_le_of_good`), explicit good-unit tilting
  witnesses `tiltingGoodUnitSingle` (`m + 1 < p`) and `tiltingGoodUnitPair` (`2 m + 1 < p`), and
  strict single/pair cut length drops.
- **Section 3**: Constructive two-precision profile-rank descent calculus (`firstFullCut`,
  `profileRank`, `profileRank_lt_of_top_lt`, `profileRank_lt_of_cut`, `profileRank_le_of_le`,
  `sum_lt_params`, `tilting_profileRank_drop_pair`, `tilting_profileRank_drop_single`).
- **Section 4**: `#print axioms` verification.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLocalTiltingDescent

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2 congrInst2 sumF sum_zero sum_succ sum_succ'
  rec2_zero rec2_succ add_le_add₂)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalAlgebra (add_congr multiply_congr multiply_associative multiply_commutative
  multiply_add)
open RationalArithmetic (add multiply negative recode subst_add subst_multiply subst_negative)
open RationalDivision (divide subtract subtract_congr reciprocal multiply_one_right
  rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode
  rationalEq_multiply_congr)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero
  determinant_integral subst_integral)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq value_one value_reciprocal zle_refl
  zle_congr zle_antisymm zle_add le_of_add_le_add_left)
open RationalMatrixAlgebra (subst_up_shift subst_succ_eq_shift
  isEq subst_isEq isEq_congr isEq_of_eq isEq_of_ne
  isLt subst_isLt isLt_congr isLt_of_lt isLt_of_le
  condVal subst_condVal condVal_congr condVal_one condVal_zero
  identityMat subst_identityMat wellFormedRect_identityMat determinant_identityMat
  determinant_congr_matEq determinant_matMul
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_of_eq subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul
  wellFormedRect wellFormedRect_matMul
  integralRect integralRect_intro integralRect_at integralRect_congr integralRect_congr_matEq
  integral_congr integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect
  subst_integralRect unimodular subst_unimodular unimodular_det_unit)
open RationalBlockTriangular (zeroMat subst_zeroMat matNeg subst_matNeg integralRect_matNeg
  matAdd subst_matAdd integralRect_matAdd matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matAdd_neg_cancel matAdd_comm matAdd_assoc)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at matSub_congr_matEq
  matAdd_sub_cancel matSub_self matMul_sub_left matMul_sub_right)
open RationalLocalInversion (scaleMat subst_scaleMat wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left scaleMat_mul_right scaleMat_one
  scaleMat_scaleMat integralRect_scaleMat localSmithInv subst_localSmithInv
  localSmithInv_mul_right localSmithInv_mul_left unimodular_of_det_val_zero)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (natVal subst_natVal matMul_add_left scaleMat_add scaleMat_neg)
open RationalLocalModuleLength (pPow subst_pPow pInvPow subst_pInvPow pPow_props
  scaleMat_pInvPow_pPow scaleMat_pPow_pInvPow natVal_eq_value
  peDivRect subst_peDivRect peDivRect_congr_matEq peDivRect_matMul_left
  isModLattice subst_isModLattice modLen subst_modLen toZ_modLen
  subModLattice subst_subModLattice subModLattice_factor subModLattice_refl
  subModLattice_trans subModLattice_congr_matEq modLen_le_of_subModLattice
  sumModLatticeSeq subst_sumModLatticeSeq
  isModLattice_sumModLatticeSeq subModLattice_sumModLatticeSeq_at
  sumModLatticeSeq_universal sumModLatticeSeq_map_closed
  imLattice subst_imLattice imLiftCoord subst_imLiftCoord isModLattice_imLattice
  imLattice_contains_image imLattice_lift_coord imLattice_mono_domain
  kerLattice subst_kerLattice kerLattice_integral subModLattice_kerLattice
  kerLattice_annihilates kerLattice_universal isModLattice_kerLattice kerLattice_mono
  modLen_ker_add_im preimageMap subst_preimageMap integralRect_preimageMap peDivRect_preimageMap_of_in_lattice
  tiltingTargetLattice subst_tiltingTargetLattice isModLattice_tiltingTargetLattice
  subModLattice_ker_tiltingTarget modLen_le_tiltingTarget)
open RationalLocalEigenvalueCount (scalarOfNat subst_scalarOfNat scalarOfNat_congr
  integral_scalarOfNat charMat subst_charMat integralRect_charMat matMul_charMat_right
  badResidueBit badResidueBit_zero_of_unit charMat_unimodular_of_good
  goodUnitSingle subst_goodUnitSingle exists_good_unit_single
  goodUnitPair subst_goodUnitPair exists_good_unit_pair)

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

private theorem ipra_le_of_add_le_add_right {a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (a + c) (b + c)) : Γ ⊢[PRAAx] le a b :=
  le_of_add_le_add_left (le_congr (add_comm a c) (add_comm b c) h)

private theorem ipra_add_one (a : PTm n) : Γ ⊢[PRAAx] a + one ≐ succ a :=
  (add_succ a zero).eqTrans (congrSucc (add_zero a))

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

/-! ## Section 0: Matrix Helpers, `tiltMap`, and Strict Module-Length Characterization -/

theorem integralRect_matSub {p A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matSub A B M N) M N :=
  integralRect_matAdd p A (matNeg B M N) M N hp hA (integralRect_matNeg p B M N hp hB)

theorem peDivRect_scale_integral {p e s A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] integral p s) (hA : Γ ⊢[PRAAx] peDivRect p e A M N) :
    Γ ⊢[PRAAx] peDivRect p e (scaleMat s A M N) M N := by
  have heq : Γ ⊢[PRAAx] matEq (scaleMat s A M N)
      (matMul (scaleMat s (identityMat M) M M) A M M N) M N :=
    matEq_symm (matEq_trans (scaleMat_mul_right s (identityMat M) A M M N)
      (scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_left A M N)))
  have hS : Γ ⊢[PRAAx] integralRect p (scaleMat s (identityMat M) M M) M M :=
    integralRect_scaleMat p s (identityMat M) M M hp hs (integralRect_identityMat p M hp)
  exact peDivRect_congr_matEq hp heq (peDivRect_matMul_left hp hS hA)

theorem scaleMat_sub (s A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (matSub A B M N) M N)
      (matSub (scaleMat s A M N) (scaleMat s B M N) M N) M N :=
  matEq_trans (scaleMat_add s A (matNeg B M N) M N)
    (matAdd_congr_matEq (matEq_refl (scaleMat s A M N) M N) (scaleMat_neg s B M N))

theorem matSub_sub_cancel (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (matSub A B M N) M N) B M N := by
  have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_comm (matSub A B M N) B M N)
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans p1 (matAdd_sub_cancel A B M N)
  have p3 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_symm p2) (matEq_refl (matNeg (matSub A B M N) M N) M N)
  have p4 : Γ ⊢[PRAAx] _ := matAdd_assoc B (matSub A B M N) (matNeg (matSub A B M N) M N) M N
  have p5 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl B M N) (matAdd_neg_cancel (matSub A B M N) M N)
  exact matEq_trans p3 (matEq_trans p4 (matEq_trans p5 (matAdd_zero_right B M N)))

theorem matSub_common_right (A B C M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matSub A C M N) (matSub B C M N) M N) (matSub A B M N) M N := by
  have h1 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matSub A C M N) M N)
    (matEq_symm (matSub_anti B C M N))
  have h2 : Γ ⊢[PRAAx] _ := matAdd_assoc A (matNeg C M N) (matSub C B M N) M N
  have h3 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_assoc (matNeg C M N) C (matNeg B M N) M N)
  have h4 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq
    (matEq_trans (matAdd_comm (matNeg C M N) C M N) (matAdd_neg_cancel C M N))
    (matEq_refl (matNeg B M N) M N)
  have h5 : Γ ⊢[PRAAx] _ := matAdd_zero_left (matNeg B M N) M N
  have hMid : Γ ⊢[PRAAx] _ := matEq_trans h3 (matEq_trans h4 h5)
  exact matEq_trans h1 (matEq_trans h2 (matAdd_congr_matEq (matEq_refl A M N) hMid))

theorem peDivRect_mul_modLattice_inv {p L D k m e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hL : Γ ⊢[PRAAx] isModLattice p L m e) (hD : Γ ⊢[PRAAx] peDivRect p e D k m) :
    Γ ⊢[PRAAx] integralRect p (matMul D (localSmithInv p L m) k m m) k m := by
  let Linv := localSmithInv p L m
  have q1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (pPow p e) (scaleMat (pInvPow p e) D k m) Linv k m m
  have q2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (pPow p e))
    (scaleMat_mul_right (pInvPow p e) D Linv k m m)
  have q3 : Γ ⊢[PRAAx] _ := scaleMat_pPow_pInvPow p e (matMul D Linv k m m) k m hp
  have heq : Γ ⊢[PRAAx] matEq (matMul D Linv k m m)
      (matMul (scaleMat (pInvPow p e) D k m) (scaleMat (pPow p e) Linv m m) k m m) k m :=
    matEq_symm (matEq_trans q1 (matEq_trans q2 q3))
  exact integralRect_congr_matEq p _ _ k m hp (wellFormedRect_matMul _ _ k m m) heq
    (integralRect_matMul p _ _ k m m hp hD hL.andE₂.andE₂)

/-- Tilted linear map `scalarOfNat a · Eγ - Eφ` (`r × m`). -/
def tiltMap (a Eγ Eφ r m : PTm n) : PTm n :=
  matSub (scaleMat (scalarOfNat a) Eγ r m) Eφ r m

ipra_subst tiltMap [subst_matSub, subst_scaleMat, subst_scalarOfNat]

theorem tiltMap_congr {a a' Eγ Eγ' Eφ Eφ' r r' m m' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hEγ : Γ ⊢[PRAAx] Eγ ≐ Eγ') (hEφ : Γ ⊢[PRAAx] Eφ ≐ Eφ')
    (hr : Γ ⊢[PRAAx] r ≐ r') (hm : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] tiltMap a Eγ Eφ r m ≐ tiltMap a' Eγ' Eφ' r' m' := by
  ipra_congr (tiltMap (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [ha, hEγ, hEφ, hr, hm] using [subst_tiltMap]

theorem integralRect_tiltMap {p a Eγ Eφ r m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] integralRect p (tiltMap a Eγ Eφ r m) r m :=
  integralRect_matSub hp
    (integralRect_scaleMat p (scalarOfNat a) Eγ r m hp (integral_scalarOfNat p a hp) hEγ) hEφ

theorem matMul_tiltMap_right (C a Eγ Eφ k r m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul C (tiltMap a Eγ Eφ r m) k r m)
      (matSub (scaleMat (scalarOfNat a) (matMul C Eγ k r m) k m) (matMul C Eφ k r m) k m) k m :=
  matEq_trans (matMul_sub_right C (scaleMat (scalarOfNat a) Eγ r m) Eφ k r m)
    (matSub_congr_matEq (scaleMat_mul_left (scalarOfNat a) C Eγ k r m)
      (matEq_refl (matMul C Eφ k r m) k m))

theorem matMul_charMat_left (a U L m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (charMat a U m) L m m m)
      (matSub (scaleMat (scalarOfNat a) L m m) (matMul U L m m m) m m) m m := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_sub_left (scaleMat (scalarOfNat a) (identityMat m) m m) U L m m m
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right (scalarOfNat a) (identityMat m) L m m m)
    (scaleMat_congr_matEq (rationalEq_refl (scalarOfNat a)) (matMul_id_left L m m))
  exact matEq_trans p1 (matSub_congr_matEq p2 (matEq_refl (matMul U L m m m) m m))

/-- Reverse inclusion from equal finite module lengths: if `A ⊆ C` as module lattices of finite
length and `modLen A = modLen C`, then `C ⊆ A`. -/
theorem subModLattice_rev_of_modLen_eq {p A C r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hC : Γ ⊢[PRAAx] isModLattice p C r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p A C r) (heq : Γ ⊢[PRAAx] modLen p A r e ≐ modLen p C r e) :
    Γ ⊢[PRAAx] subModLattice p C A r := by
  let Cinv := localSmithInv p C r
  let Qmat := matMul A Cinv r r r
  have hCR := localSmithInv_mul_right p C r hp hC.andE₁ hC.andE₂.andE₁
  have hIdDet := unimodular_det_unit p (identityMat r) (identityMat r) r hp
    (RationalMatrixAlgebra.unimodular_identity p r hp)
  have hSplitC := det_val_split_mul hp (matEq_symm hCR) hIdDet.andE₁
  have hDetQ := det_val_mul_right hp hA.andE₂.andE₁ hSplitC.andE₂.andE₁
  have hValQ0 : Γ ⊢[PRAAx] ZT.eq (value p (determinant Qmat r)) (ZT.ofNat zero) := by
    refine ZT.derive ?_
    have eQ := ZT.toZ_eq hDetQ.andE₂
    have eSplit := ZT.toZ_eq hSplitC.andE₂.andE₂
    have eId := ZT.toZ_eq hIdDet.andE₂
    have eLA := ZT.toZ_eq (toZ_modLen p A r e hp hA)
    have eLC := ZT.toZ_eq (toZ_modLen p C r e hp hC)
    have eMod := natEq heq
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat] at eQ eSplit eId eLA eLC ⊢
    simp only [Q.mk_zero, map_zero] at eId ⊢
    linear_combination eQ - eSplit + eId + eLA - eLC - eMod
  have hUniQ := unimodular_of_det_val_zero p Qmat r hp hsub hDetQ.andE₁ hValQ0
  let Qinv := localSmithInv p Qmat r
  have hC_eq_QinvA : Γ ⊢[PRAAx] matEq C (matMul Qinv A r r r) r r := by
    have p1 : Γ ⊢[PRAAx] _ := subModLattice_factor (B₁ := A) hp hC.andE₁ hC.andE₂.andE₁
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right Qinv r r r p1
    have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Qinv Qmat C r r r r)
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_left C r r r hUniQ.andE₂.andE₂.andE₂
    have p5 : Γ ⊢[PRAAx] _ := matMul_id_left C r r
    exact matEq_symm (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))
  have hCA_eq_Qinv : Γ ⊢[PRAAx] matEq (matMul C (localSmithInv p A r) r r r) Qinv r r := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (localSmithInv p A r) r r r hC_eq_QinvA
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc Qinv A (localSmithInv p A r) r r r r
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right Qinv r r r
      (localSmithInv_mul_right p A r hp hA.andE₁ hA.andE₂.andE₁)
    have p4 : Γ ⊢[PRAAx] _ := matMul_id_right Qinv r r
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  exact integralRect_congr_matEq p _ Qinv r r hp (wellFormedRect_matMul _ _ r r r) hCA_eq_Qinv
    hUniQ.andE₂.andE₁

/-- Proper containment `A ⊂ C` strictly decreases finite module length: `modLen A < modLen C`. -/
theorem modLen_lt_of_proper_subModLattice {p A C r e : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] isModLattice p A r e) (hC : Γ ⊢[PRAAx] isModLattice p C r e)
    (hsub : Γ ⊢[PRAAx] subModLattice p A C r) (hne : Γ ⊢[PRAAx] neg (subModLattice p C A r)) :
    Γ ⊢[PRAAx] lt (modLen p A r e) (modLen p C r e) :=
  .orE (lt_or_eq_of_le (modLen_le_of_subModLattice p A C r e hp hA hC hsub))
    Prf.hyp0
    (.botE _ (.impE hne.wk (subModLattice_rev_of_modLen_eq hp.wk hA.wk hC.wk hsub.wk Prf.hyp0)))

theorem tiltingTargetLattice_sub_ker (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] subModLattice p (tiltingTargetLattice p B Eγ Eφ r m e)
      (kerLattice p B Eγ r m e) r := by
  have hK := isModLattice_kerLattice p B Eγ r m e hp hB hEγ
  have hL := isModLattice_imLattice p B Eγ r m e hp hB.andE₁ hEγ
  exact subModLattice_kerLattice p (kerLattice p B Eγ r m e)
    (preimageMap p Eφ (imLattice p B Eγ r m e) r m e) r m e hp
    hK.andE₁ hK.andE₂.andE₁ (integralRect_preimageMap p Eφ _ r m e hp hL hEφ)

theorem tiltingTargetLattice_maps_into_im {p B C r m e : PTm n} (Eγ Eφ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (_hC : Γ ⊢[PRAAx] isModLattice p C r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hsub : Γ ⊢[PRAAx] subModLattice p C (tiltingTargetLattice p B Eγ Eφ r m e) r) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (matMul C Eφ r r m) (localSmithInv p (imLattice p B Eγ r m e) m) r m m) r m := by
  let K := kerLattice p B Eγ r m e
  let L_γ := imLattice p B Eγ r m e
  let P_map := preimageMap p Eφ L_γ r m e
  let T := tiltingTargetLattice p B Eγ Eφ r m e
  have hK := isModLattice_kerLattice p B Eγ r m e hp hB hEγ
  have hL_γ := isModLattice_imLattice p B Eγ r m e hp hB.andE₁ hEγ
  have hP := integralRect_preimageMap p Eφ L_γ r m e hp hL_γ hEφ
  have hT := isModLattice_tiltingTargetLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hAnnT : Γ ⊢[PRAAx] peDivRect p e (matMul T P_map r r m) r m :=
    kerLattice_annihilates p K P_map r m e hp hK.andE₁ hP
  let X := matMul C (localSmithInv p T r) r r r
  have hfac : Γ ⊢[PRAAx] matEq C (matMul X T r r r) r r :=
    subModLattice_factor (B₁ := C) hp hT.andE₁ hT.andE₂.andE₁
  have hAnnC : Γ ⊢[PRAAx] peDivRect p e (matMul C P_map r r m) r m := by
    have heq : Γ ⊢[PRAAx] matEq (matMul C P_map r r m) (matMul X (matMul T P_map r r m) r r m) r m :=
      matEq_trans (matMul_congr_left P_map r r m hfac) (matMul_assoc X T P_map r r r m)
    exact peDivRect_congr_matEq hp heq (peDivRect_matMul_left hp hsub hAnnT)
  have hP_eq : Γ ⊢[PRAAx] matEq (scaleMat (pInvPow p e) P_map r m)
      (matMul Eφ (localSmithInv p L_γ m) r m m) r m := by
    have a1 : Γ ⊢[PRAAx] _ := matEq_symm
      (scaleMat_mul_left (pInvPow p e) Eφ (scaleMat (pPow p e) (localSmithInv p L_γ m) m m) r m m)
    have a2 : Γ ⊢[PRAAx] _ := matMul_congr_right Eφ r m m
      (scaleMat_pInvPow_pPow p e (localSmithInv p L_γ m) m m hp)
    exact matEq_trans a1 a2
  have heq : Γ ⊢[PRAAx] matEq
      (matMul (matMul C Eφ r r m) (localSmithInv p L_γ m) r m m)
      (scaleMat (pInvPow p e) (matMul C P_map r r m) r m) r m := by
    have q1 : Γ ⊢[PRAAx] _ := matEq_symm (scaleMat_mul_left (pInvPow p e) C P_map r r m)
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_right C r r m hP_eq
    have q3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc C Eφ (localSmithInv p L_γ m) r r m m)
    exact matEq_symm (matEq_trans q1 (matEq_trans q2 q3))
  exact integralRect_congr_matEq p _ _ r m hp (wellFormedRect_matMul _ _ r m m) heq hAnnC

/-- Strict module-length drop when an old sublattice `B_old` containing `ker(B, Eγ)` fails to
map via `Eφ` into `im(B, Eγ)`. -/
theorem modLen_tiltingTarget_lt_of_not_mapped {p B B_old Eγ Eφ r m e : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hBold : Γ ⊢[PRAAx] isModLattice p B_old r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hKsub : Γ ⊢[PRAAx] subModLattice p (kerLattice p B Eγ r m e) B_old r)
    (hFail : Γ ⊢[PRAAx] neg (integralRect p
      (matMul (matMul B_old Eφ r r m) (localSmithInv p (imLattice p B Eγ r m e) m) r m m) r m)) :
    Γ ⊢[PRAAx] lt (modLen p (tiltingTargetLattice p B Eγ Eφ r m e) r e) (modLen p B_old r e) := by
  have hK := isModLattice_kerLattice p B Eγ r m e hp hB hEγ
  have hT := isModLattice_tiltingTargetLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hTsubK := tiltingTargetLattice_sub_ker p B Eγ Eφ r m e hp hB hEγ hEφ
  have hTsubBold := subModLattice_trans hp hK.andE₁ hK.andE₂.andE₁ hTsubK hKsub
  have hNeRev : Γ ⊢[PRAAx] neg (subModLattice p B_old (tiltingTargetLattice p B Eγ Eφ r m e) r) :=
    .impI (.impE hFail.wk (tiltingTargetLattice_maps_into_im Eγ Eφ hp.wk hB.wk hBold.wk
      hEγ.wk hEφ.wk Prf.hyp0))
  exact modLen_lt_of_proper_subModLattice hp hT hBold hTsubBold hNeRev

/-! ## Section 1: Tilting Submodule `tiltingSumLattice` and Endomorphism `tiltingMatrix` -/

/-- Packed parameter tuple `(p, B, Eγ, Eφ, r, m, e)` for `tiltingSumLattice`. -/
def tiltSumParam (p B Eγ Eφ r m e : PTm n) : PTm n :=
  pairT (pairT (pairT p B) (pairT Eγ Eφ)) (pairT (pairT r m) e)

ipra_subst tiltSumParam [subst_pairT]

private theorem tiltSumParam_unpack (p B Eγ Eφ r m e : PTm n) :
    let q := tiltSumParam p B Eγ Eφ r m e
    Γ ⊢[PRAAx] fstT (fstT (fstT q)) ≐ p ⋏ sndT (fstT (fstT q)) ≐ B ⋏
      fstT (sndT (fstT q)) ≐ Eγ ⋏ sndT (sndT (fstT q)) ≐ Eφ ⋏
      fstT (fstT (sndT q)) ≐ r ⋏ sndT (fstT (sndT q)) ≐ m ⋏ sndT (sndT q) ≐ e := by
  intro q
  have hL : Γ ⊢[PRAAx] fstT q ≐ pairT (pairT p B) (pairT Eγ Eφ) := fst_pair _ _
  have hR : Γ ⊢[PRAAx] sndT q ≐ pairT (pairT r m) e := snd_pair _ _
  have hLL : Γ ⊢[PRAAx] fstT (fstT q) ≐ pairT p B := (congrFst hL).eqTrans (fst_pair _ _)
  have hLR : Γ ⊢[PRAAx] sndT (fstT q) ≐ pairT Eγ Eφ := (congrSnd hL).eqTrans (snd_pair _ _)
  have hRL : Γ ⊢[PRAAx] fstT (sndT q) ≐ pairT r m := (congrFst hR).eqTrans (fst_pair _ _)
  have hp_ : Γ ⊢[PRAAx] fstT (fstT (fstT q)) ≐ p := (congrFst hLL).eqTrans (fst_pair p B)
  have hB_ : Γ ⊢[PRAAx] sndT (fstT (fstT q)) ≐ B := (congrSnd hLL).eqTrans (snd_pair p B)
  have hEγ_ : Γ ⊢[PRAAx] fstT (sndT (fstT q)) ≐ Eγ := (congrFst hLR).eqTrans (fst_pair Eγ Eφ)
  have hEφ_ : Γ ⊢[PRAAx] sndT (sndT (fstT q)) ≐ Eφ := (congrSnd hLR).eqTrans (snd_pair Eγ Eφ)
  have hr_ : Γ ⊢[PRAAx] fstT (fstT (sndT q)) ≐ r := (congrFst hRL).eqTrans (fst_pair r m)
  have hm_ : Γ ⊢[PRAAx] sndT (fstT (sndT q)) ≐ m := (congrSnd hRL).eqTrans (snd_pair r m)
  have he_ : Γ ⊢[PRAAx] sndT (sndT q) ≐ e := (congrSnd hR).eqTrans (snd_pair _ e)
  exact .andI hp_ (.andI hB_ (.andI hEγ_ (.andI hEφ_ (.andI hr_ (.andI hm_ he_)))))

private def tiltKerBody : PTm 2 :=
  let a := var 0
  let q := var 1
  kerLattice (fstT (fstT (fstT q))) (sndT (fstT (fstT q)))
    (tiltMap a (fstT (sndT (fstT q))) (sndT (sndT (fstT q))) (fstT (fstT (sndT q)))
      (sndT (fstT (sndT q))))
    (fstT (fstT (sndT q))) (sndT (fstT (sndT q))) (sndT (sndT q))

theorem tiltKerBody_at (p B Eγ Eφ r m e a : PTm n) :
    Γ ⊢[PRAAx] inst2 tiltKerBody a (tiltSumParam p B Eγ Eφ r m e) ≐
      kerLattice p B (tiltMap a Eγ Eφ r m) r m e := by
  have u := tiltSumParam_unpack (Γ := Γ) p B Eγ Eφ r m e
  have htm : Γ ⊢[PRAAx]
      tiltMap a (fstT (sndT (fstT (tiltSumParam p B Eγ Eφ r m e))))
        (sndT (sndT (fstT (tiltSumParam p B Eγ Eφ r m e))))
        (fstT (fstT (sndT (tiltSumParam p B Eγ Eφ r m e))))
        (sndT (fstT (sndT (tiltSumParam p B Eγ Eφ r m e)))) ≐
      tiltMap a Eγ Eφ r m :=
    tiltMap_congr (.eqRefl a) u.andE₂.andE₂.andE₁ u.andE₂.andE₂.andE₂.andE₁
      u.andE₂.andE₂.andE₂.andE₂.andE₁ u.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  simp only [tiltKerBody, inst2, subst_kerLattice, subst_tiltMap, subst_scalarOfNat,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (kerLattice (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [u.andE₁, u.andE₂.andE₁, htm, u.andE₂.andE₂.andE₂.andE₂.andE₁,
      u.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁, u.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂]
    using [subst_kerLattice]

/-- Tilting sum lattice `∑_{a < p} ker(B, a I_r · Eγ - Eφ)` stabilized inside `ℤ_(p)^r`. -/
def tiltingSumLattice (p B Eγ Eφ r m e : PTm n) : PTm n :=
  sumModLatticeSeq tiltKerBody p r e p (tiltSumParam p B Eγ Eφ r m e)

ipra_subst tiltingSumLattice [subst_sumModLatticeSeq, subst_tiltSumParam]

theorem isModLattice_tiltingSumLattice (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] isModLattice p (tiltingSumLattice p B Eγ Eφ r m e) r e := by
  refine isModLattice_sumModLatticeSeq tiltKerBody p r e p (tiltSumParam p B Eγ Eφ r m e) hp
    (.allI (.impI ?_))
  let p₁ := Syn.shift p; let B₁ := Syn.shift B
  let Eγ₁ := Syn.shift Eγ; let Eφ₁ := Syn.shift Eφ
  let r₁ := Syn.shift r; let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let Δ := lt (var 0) p₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hB₁ : Δ ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
    simpa only [Δ, p₁, B₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hB.shift.wk
  have hEγ₁ : Δ ⊢[PRAAx] integralRect p₁ Eγ₁ r₁ m₁ := by
    simpa only [Δ, p₁, Eγ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEγ.shift.wk
  have hEφ₁ : Δ ⊢[PRAAx] integralRect p₁ Eφ₁ r₁ m₁ := by
    simpa only [Δ, p₁, Eφ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEφ.shift.wk
  have hKInt := kerLattice_integral p₁ B₁ (tiltMap (var 0) Eγ₁ Eφ₁ r₁ m₁) r₁ m₁ e₁ hp₁
    hB₁.andE₁ (integralRect_tiltMap hp₁ hEγ₁ hEφ₁)
  have hkEq := (tiltKerBody_at (Γ := Δ) p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁ (var 0)).eqSymm
  simpa only [Δ, p₁, B₁, Eγ₁, Eφ₁, r₁, m₁, e₁, Syn.shift, subst_tiltSumParam] using
    (integralRect_congr (.eqRefl p₁) hkEq (.eqRefl r₁) (.eqRefl r₁) hKInt)

theorem subModLattice_tiltingSumLattice (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] subModLattice p (tiltingSumLattice p B Eγ Eφ r m e) B r := by
  refine sumModLatticeSeq_universal tiltKerBody p B r e p (tiltSumParam p B Eγ Eφ r m e) hp hB
    (.allI (.impI ?_))
  let p₁ := Syn.shift p; let B₁ := Syn.shift B
  let Eγ₁ := Syn.shift Eγ; let Eφ₁ := Syn.shift Eφ
  let r₁ := Syn.shift r; let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let Δ := lt (var 0) p₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hB₁ : Δ ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
    simpa only [Δ, p₁, B₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hB.shift.wk
  have hEγ₁ : Δ ⊢[PRAAx] integralRect p₁ Eγ₁ r₁ m₁ := by
    simpa only [Δ, p₁, Eγ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEγ.shift.wk
  have hEφ₁ : Δ ⊢[PRAAx] integralRect p₁ Eφ₁ r₁ m₁ := by
    simpa only [Δ, p₁, Eφ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEφ.shift.wk
  have hKsub := subModLattice_kerLattice p₁ B₁ (tiltMap (var 0) Eγ₁ Eφ₁ r₁ m₁) r₁ m₁ e₁ hp₁
    hB₁.andE₁ hB₁.andE₂.andE₁ (integralRect_tiltMap hp₁ hEγ₁ hEφ₁)
  have hkEq := (tiltKerBody_at (Γ := Δ) p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁ (var 0)).eqSymm
  simpa only [Δ, p₁, B₁, Eγ₁, Eφ₁, r₁, m₁, e₁, Syn.shift, subst_tiltSumParam] using
    (by
      ipra_eqSubsts (subModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
        with [.eqRefl p₁, hkEq, .eqRefl B₁, .eqRefl r₁] from hKsub
        using [subst_subModLattice] :
      Δ ⊢[PRAAx] subModLattice p₁ (inst2 tiltKerBody (var 0) (tiltSumParam p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁))
        B₁ r₁)

theorem subModLattice_ker_tiltMap_tiltingSumLattice (p B Eγ Eφ r m e a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] subModLattice p (kerLattice p B (tiltMap a Eγ Eφ r m) r m e)
      (tiltingSumLattice p B Eγ Eφ r m e) r := by
  have hall := subModLattice_sumModLatticeSeq_at tiltKerBody p r e p (tiltSumParam p B Eγ Eφ r m e)
    hp (.allI (.impI (by
      let p₁ := Syn.shift p; let B₁ := Syn.shift B
      let Eγ₁ := Syn.shift Eγ; let Eφ₁ := Syn.shift Eφ
      let r₁ := Syn.shift r; let m₁ := Syn.shift m; let e₁ := Syn.shift e
      let Δ := lt (var 0) p₁ :: Γ.map Fm.shift
      have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
        simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
      have hB₁ : Δ ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
        simpa only [Δ, p₁, B₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hB.shift.wk
      have hEγ₁ : Δ ⊢[PRAAx] integralRect p₁ Eγ₁ r₁ m₁ := by
        simpa only [Δ, p₁, Eγ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEγ.shift.wk
      have hEφ₁ : Δ ⊢[PRAAx] integralRect p₁ Eφ₁ r₁ m₁ := by
        simpa only [Δ, p₁, Eφ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEφ.shift.wk
      have hKInt := kerLattice_integral p₁ B₁ (tiltMap (var 0) Eγ₁ Eφ₁ r₁ m₁) r₁ m₁ e₁ hp₁
        hB₁.andE₁ (integralRect_tiltMap hp₁ hEγ₁ hEφ₁)
      have hkEq := (tiltKerBody_at (Γ := Δ) p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁ (var 0)).eqSymm
      simpa only [Δ, p₁, B₁, Eγ₁, Eφ₁, r₁, m₁, e₁, Syn.shift, subst_tiltSumParam] using
        (integralRect_congr (.eqRefl p₁) hkEq (.eqRefl r₁) (.eqRefl r₁) hKInt))))
  have hAt : Γ ⊢[PRAAx] lt a p ⟶
      subModLattice p (inst2 tiltKerBody a (tiltSumParam p B Eγ Eφ r m e))
        (tiltingSumLattice p B Eγ Eφ r m e) r := by
    simpa only [tiltingSumLattice, Fm.subst_imp, subst_lt, subst_subModLattice, subst_inst2,
      subst_sumModLatticeSeq, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE a
  have hSub := Prf.impE hAt ha
  have hkEq := tiltKerBody_at (Γ := Γ) p B Eγ Eφ r m e a
  ipra_eqSubsts (subModLattice (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
    with [.eqRefl p, hkEq, .eqRefl (tiltingSumLattice p B Eγ Eφ r m e), .eqRefl r] from hSub
    using [subst_subModLattice]

theorem subModLattice_ker_tiltMap_of_tiltingSumLattice (p B Eγ Eφ r m e a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] subModLattice p (kerLattice p B (tiltMap a Eγ Eφ r m) r m e)
      (kerLattice p (tiltingSumLattice p B Eγ Eφ r m e) (tiltMap a Eγ Eφ r m) r m e) r := by
  let Φ_a := tiltMap a Eγ Eφ r m
  let T_a := kerLattice p B Φ_a r m e
  let B' := tiltingSumLattice p B Eγ Eφ r m e
  have hΦ_a := integralRect_tiltMap (a := a) hp hEγ hEφ
  have hTa := isModLattice_kerLattice p B Φ_a r m e hp hB hΦ_a
  have hB' := isModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hSub := subModLattice_ker_tiltMap_tiltingSumLattice p B Eγ Eφ r m e a hp hB hEγ hEφ ha
  have hAnn := kerLattice_annihilates p B Φ_a r m e hp hB.andE₁ hΦ_a
  exact kerLattice_universal p B' Φ_a T_a r r m e hp hB' hΦ_a hTa.andE₁ hSub hAnn

/-- The tilting sum lattice `B'` maps under `Eφ` into `imLattice p B' Eγ r m e`. -/
theorem tiltingSumLattice_maps_into_own_im (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    let B' := tiltingSumLattice p B Eγ Eφ r m e
    let L' := imLattice p B' Eγ r m e
    Γ ⊢[PRAAx] integralRect p (matMul (matMul B' Eφ r r m) (localSmithInv p L' m) r m m) r m := by
  intro B' L'
  have hB' := isModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hL' := isModLattice_imLattice p B' Eγ r m e hp hB'.andE₁ hEγ
  refine sumModLatticeSeq_map_closed tiltKerBody p Eφ L' r m e p (tiltSumParam p B Eγ Eφ r m e)
    hp hL' hEφ (.allI (.impI ?_))
  let p₁ := Syn.shift p; let B₁ := Syn.shift B
  let Eγ₁ := Syn.shift Eγ; let Eφ₁ := Syn.shift Eφ
  let r₁ := Syn.shift r; let m₁ := Syn.shift m; let e₁ := Syn.shift e
  let B'₁ := tiltingSumLattice p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁
  let L'₁ := imLattice p₁ B'₁ Eγ₁ r₁ m₁ e₁
  let Δ := lt (var 0) p₁ :: Γ.map Fm.shift
  have hp₁ : Δ ⊢[PRAAx] prime p₁ := by
    simpa only [Δ, p₁, Fm.shift, subst_prime, Syn.shift] using hp.shift.wk
  have hB₁ : Δ ⊢[PRAAx] isModLattice p₁ B₁ r₁ e₁ := by
    simpa only [Δ, p₁, B₁, r₁, e₁, Fm.shift, subst_isModLattice, Syn.shift] using hB.shift.wk
  have hEγ₁ : Δ ⊢[PRAAx] integralRect p₁ Eγ₁ r₁ m₁ := by
    simpa only [Δ, p₁, Eγ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEγ.shift.wk
  have hEφ₁ : Δ ⊢[PRAAx] integralRect p₁ Eφ₁ r₁ m₁ := by
    simpa only [Δ, p₁, Eφ₁, r₁, m₁, Fm.shift, subst_integralRect, Syn.shift] using hEφ.shift.wk
  have hB'₁ : Δ ⊢[PRAAx] isModLattice p₁ B'₁ r₁ e₁ :=
    isModLattice_tiltingSumLattice p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁ hp₁ hB₁ hEγ₁ hEφ₁
  have hL'₁ : Δ ⊢[PRAAx] isModLattice p₁ L'₁ m₁ e₁ :=
    isModLattice_imLattice p₁ B'₁ Eγ₁ r₁ m₁ e₁ hp₁ hB'₁.andE₁ hEγ₁
  let Φ := tiltMap (var 0) Eγ₁ Eφ₁ r₁ m₁
  let T_a := kerLattice p₁ B₁ Φ r₁ m₁ e₁
  let L'inv := localSmithInv p₁ L'₁ m₁
  have hΦInt : Δ ⊢[PRAAx] integralRect p₁ Φ r₁ m₁ := integralRect_tiltMap hp₁ hEγ₁ hEφ₁
  have hSubB' : Δ ⊢[PRAAx] subModLattice p₁ T_a B'₁ r₁ :=
    subModLattice_ker_tiltMap_tiltingSumLattice p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁ (var 0)
      hp₁ hB₁ hEγ₁ hEφ₁ Prf.hyp0
  have hAnn : Δ ⊢[PRAAx] peDivRect p₁ e₁ (matMul T_a Φ r₁ r₁ m₁) r₁ m₁ :=
    kerLattice_annihilates p₁ B₁ Φ r₁ m₁ e₁ hp₁ hB₁.andE₁ hΦInt
  have hImB' : Δ ⊢[PRAAx] integralRect p₁ (matMul (matMul B'₁ Eγ₁ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁ :=
    imLattice_contains_image p₁ B'₁ Eγ₁ r₁ m₁ e₁ hp₁ hB'₁.andE₁ hEγ₁
  have hγIm : Δ ⊢[PRAAx] integralRect p₁ (matMul (matMul T_a Eγ₁ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁ := by
    let X := matMul T_a (localSmithInv p₁ B'₁ r₁) r₁ r₁ r₁
    have hfac := subModLattice_factor (B₁ := T_a) hp₁ hB'₁.andE₁ hB'₁.andE₂.andE₁
    have q1 := matMul_congr_left L'inv r₁ m₁ m₁ (matMul_congr_left Eγ₁ r₁ r₁ m₁ hfac)
    have q2 : Δ ⊢[PRAAx] _ := matMul_congr_left L'inv r₁ m₁ m₁ (matMul_assoc X B'₁ Eγ₁ r₁ r₁ r₁ m₁)
    have q3 : Δ ⊢[PRAAx] _ := matMul_assoc X (matMul B'₁ Eγ₁ r₁ r₁ m₁) L'inv r₁ r₁ m₁ m₁
    exact integralRect_congr_matEq p₁ _ (matMul X _ r₁ r₁ m₁) r₁ m₁ hp₁
      (wellFormedRect_matMul _ _ r₁ m₁ m₁) (matEq_trans q1 (matEq_trans q2 q3))
      (integralRect_matMul p₁ X _ r₁ r₁ m₁ hp₁ hSubB' hImB')
  have hDIm : Δ ⊢[PRAAx] integralRect p₁ (matMul (matMul T_a Φ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁ :=
    peDivRect_mul_modLattice_inv hp₁ hL'₁ hAnn
  let s := scalarOfNat (var 0 : PTm (n + 1))
  have hEφ_sub : Δ ⊢[PRAAx] matEq (matMul T_a Eφ₁ r₁ r₁ m₁)
      (matSub (scaleMat s (matMul T_a Eγ₁ r₁ r₁ m₁) r₁ m₁) (matMul T_a Φ r₁ r₁ m₁) r₁ m₁) r₁ m₁ :=
    matEq_symm (matEq_trans
      (matSub_congr_matEq (matEq_refl _ r₁ m₁) (matMul_tiltMap_right T_a (var 0) Eγ₁ Eφ₁ r₁ r₁ m₁))
      (matSub_sub_cancel (scaleMat s (matMul T_a Eγ₁ r₁ r₁ m₁) r₁ m₁) (matMul T_a Eφ₁ r₁ r₁ m₁) r₁ m₁))
  have hMainEq : Δ ⊢[PRAAx] matEq (matMul (matMul T_a Eφ₁ r₁ r₁ m₁) L'inv r₁ m₁ m₁)
      (matSub (scaleMat s (matMul (matMul T_a Eγ₁ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁)
        (matMul (matMul T_a Φ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁) r₁ m₁ := by
    have p1 : Δ ⊢[PRAAx] _ := matMul_congr_left L'inv r₁ m₁ m₁ hEφ_sub
    have p2 : Δ ⊢[PRAAx] _ := matMul_sub_left (scaleMat s (matMul T_a Eγ₁ r₁ r₁ m₁) r₁ m₁)
      (matMul T_a Φ r₁ r₁ m₁) L'inv r₁ m₁ m₁
    have p3 : Δ ⊢[PRAAx] _ := matSub_congr_matEq
      (scaleMat_mul_right s (matMul T_a Eγ₁ r₁ r₁ m₁) L'inv r₁ m₁ m₁)
      (matEq_refl (matMul (matMul T_a Φ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁)
    exact matEq_trans p1 (matEq_trans p2 p3)
  have hTa : Δ ⊢[PRAAx] integralRect p₁ (matMul (matMul T_a Eφ₁ r₁ r₁ m₁) L'inv r₁ m₁ m₁) r₁ m₁ :=
    integralRect_congr_matEq p₁ _ _ r₁ m₁ hp₁ (wellFormedRect_matMul _ _ r₁ m₁ m₁) hMainEq
      (integralRect_matSub hp₁
        (integralRect_scaleMat p₁ s _ r₁ m₁ hp₁ (integral_scalarOfNat p₁ (var 0) hp₁) hγIm) hDIm)
  have hkEq := (tiltKerBody_at (Γ := Δ) p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁ (var 0)).eqSymm
  simpa only [Δ, L'₁, L', B'₁, B', p₁, B₁, Eγ₁, Eφ₁, r₁, m₁, e₁, Syn.shift, subst_imLattice,
    subst_tiltingSumLattice, subst_tiltSumParam] using
    (by
      ipra_eqSubsts (integralRect (var 0)
          (matMul (matMul (var 1) (var 2) (var 3) (var 3) (var 4))
            (localSmithInv (var 0) (var 5) (var 4)) (var 3) (var 4) (var 4)) (var 3) (var 4) : Fm PTm 6)
        with [.eqRefl p₁, hkEq, .eqRefl Eφ₁, .eqRefl r₁, .eqRefl m₁, .eqRefl L'₁] from hTa
        using [subst_integralRect, subst_matMul, subst_localSmithInv] :
      Δ ⊢[PRAAx] integralRect p₁
        (matMul (matMul (inst2 tiltKerBody (var 0) (tiltSumParam p₁ B₁ Eγ₁ Eφ₁ r₁ m₁ e₁))
          Eφ₁ r₁ r₁ m₁) (localSmithInv p₁ L'₁ m₁) r₁ m₁ m₁) r₁ m₁)

/-- The tilting sum lattice `B'` maps under `Eφ` into the base image lattice `imLattice p B Eγ r m e`. -/
theorem tiltingSumLattice_maps_into_base_im (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    let B' := tiltingSumLattice p B Eγ Eφ r m e
    let L := imLattice p B Eγ r m e
    Γ ⊢[PRAAx] integralRect p (matMul (matMul B' Eφ r r m) (localSmithInv p L m) r m m) r m := by
  intro B' L
  let L' := imLattice p B' Eγ r m e
  have hB' := isModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hB'subB := subModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hL' := isModLattice_imLattice p B' Eγ r m e hp hB'.andE₁ hEγ
  have hL'subL := imLattice_mono_domain p B' B Eγ r m e hp hB' hB hB'subB hEγ
  have hOwn := tiltingSumLattice_maps_into_own_im p B Eγ Eφ r m e hp hB hEγ hEφ
  let Y := matMul L' (localSmithInv p L m) m m m
  have heq : Γ ⊢[PRAAx] matEq (matMul (matMul B' Eφ r r m) (localSmithInv p L m) r m m)
      (matMul (matMul (matMul B' Eφ r r m) (localSmithInv p L' m) r m m) Y r m m) r m := by
    have a1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_id_right (matMul B' Eφ r r m) r m)
    have a2 := matMul_congr_right (matMul B' Eφ r r m) r m m
      (matEq_symm (localSmithInv_mul_left p L' m hp hL'.andE₁ hL'.andE₂.andE₁))
    have a3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul B' Eφ r r m) (localSmithInv p L' m) L' r m m m)
    have aL : Γ ⊢[PRAAx] _ := matEq_trans a1 (matEq_trans a2 a3)
    have a4 := matMul_congr_left (localSmithInv p L m) r m m aL
    have a5 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul (matMul B' Eφ r r m) (localSmithInv p L' m) r m m)
      L' (localSmithInv p L m) r m m m
    exact matEq_trans a4 a5
  exact integralRect_congr_matEq p _ _ r m hp (wellFormedRect_matMul _ _ r m m) heq
    (integralRect_matMul p _ Y r m m hp hOwn hL'subL)

/-- Induced `m × m` endomorphism `U` on `imLattice p B' Eγ r m e`:
given lifting coordinates `X := imLiftCoord p B' Eγ r m e`, `U := X · ((B' · Eφ) · L'⁻¹)`. -/
def tiltingMatrix (p B Eγ Eφ r m e : PTm n) : PTm n :=
  let B' := tiltingSumLattice p B Eγ Eφ r m e
  let X := imLiftCoord p B' Eγ r m e
  let L' := imLattice p B' Eγ r m e
  matMul X (matMul (matMul B' Eφ r r m) (localSmithInv p L' m) r m m) m r m

ipra_subst tiltingMatrix [subst_matMul, subst_imLiftCoord, subst_tiltingSumLattice,
  subst_localSmithInv, subst_imLattice]

theorem integralRect_tiltingMatrix (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    Γ ⊢[PRAAx] integralRect p (tiltingMatrix p B Eγ Eφ r m e) m m :=
  integralRect_matMul p _ _ m r m hp
    (imLattice_lift_coord p (tiltingSumLattice p B Eγ Eφ r m e) Eγ r m e hp).andE₁
    (tiltingSumLattice_maps_into_own_im p B Eγ Eφ r m e hp hB hEγ hEφ)

theorem tiltingMatrix_mul_imLattice (p B Eγ Eφ r m e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m) :
    let B' := tiltingSumLattice p B Eγ Eφ r m e
    let X := imLiftCoord p B' Eγ r m e
    let L' := imLattice p B' Eγ r m e
    Γ ⊢[PRAAx] matEq (matMul (tiltingMatrix p B Eγ Eφ r m e) L' m m m)
      (matMul (matMul X B' m r r) Eφ m r m) m m := by
  intro B' X L'
  have hB' := isModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hL' := isModLattice_imLattice p B' Eγ r m e hp hB'.andE₁ hEγ
  have p1 : Γ ⊢[PRAAx] _ := matMul_assoc X (matMul (matMul B' Eφ r r m) (localSmithInv p L' m) r m m)
    L' m r m m
  have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul B' Eφ r r m) (localSmithInv p L' m) L' r m m m
  have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul B' Eφ r r m) r m m
    (localSmithInv_mul_left p L' m hp hL'.andE₁ hL'.andE₂.andE₁)
  have p4 : Γ ⊢[PRAAx] _ := matMul_id_right (matMul B' Eφ r r m) r m
  have pMid := matEq_trans p2 (matEq_trans p3 p4)
  exact matEq_trans p1 (matEq_trans (matMul_congr_right X m r m pMid)
    (matEq_symm (matMul_assoc X B' Eφ m r r m)))

/-! ## Section 2: Constructive Tilting Length Bounds (`Single` and `Pair`) -/

/-- Core tilting module-length bound: if `charMat a (tiltingMatrix p B Eγ Eφ r m e) m` has a
`p`-unimodular inverse `W`, then `modLen(ker(B, a Eγ - Eφ)) ≤ modLen(B ∩ ker Eγ ∩ Eφ⁻¹(im(B Eγ)))`. -/
theorem tilting_modLen_le_of_unimodular (p B Eγ Eφ r m e a W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (ha : Γ ⊢[PRAAx] lt a p)
    (hUni : Γ ⊢[PRAAx] unimodular p (charMat a (tiltingMatrix p B Eγ Eφ r m e) m) W m) :
    Γ ⊢[PRAAx] le (modLen p (kerLattice p B (tiltMap a Eγ Eφ r m) r m e) r e)
      (modLen p (tiltingTargetLattice p B Eγ Eφ r m e) r e) := by
  let B' := tiltingSumLattice p B Eγ Eφ r m e
  let X := imLiftCoord p B' Eγ r m e
  let L' := imLattice p B' Eγ r m e
  let U := tiltingMatrix p B Eγ Eφ r m e
  let Φ_a := tiltMap a Eγ Eφ r m
  let M_a := imLattice p B' Φ_a r m e
  have hB' := isModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have hL' := isModLattice_imLattice p B' Eγ r m e hp hB'.andE₁ hEγ
  have hΦ_a := integralRect_tiltMap (a := a) hp hEγ hEφ
  have hMa := isModLattice_imLattice p B' Φ_a r m e hp hB'.andE₁ hΦ_a
  have hLift := imLattice_lift_coord p B' Eγ r m e hp
  let s := scalarOfNat a
  have hUL := tiltingMatrix_mul_imLattice p B Eγ Eφ r m e hp hB hEγ hEφ
  have eChar : Γ ⊢[PRAAx] matEq (matMul (charMat a U m) L' m m m)
      (matSub (scaleMat s L' m m) (matMul (matMul X B' m r r) Eφ m r m) m m) m m :=
    matEq_trans (matMul_charMat_left a U L' m)
      (matSub_congr_matEq (matEq_refl (scaleMat s L' m m) m m) hUL)
  have ePhi : Γ ⊢[PRAAx] matEq (matMul (matMul X B' m r r) Φ_a m r m)
      (matSub (scaleMat s (matMul (matMul X B' m r r) Eγ m r m) m m)
        (matMul (matMul X B' m r r) Eφ m r m) m m) m m :=
    matMul_tiltMap_right (matMul X B' m r r) a Eγ Eφ m r m
  have eDiff : Γ ⊢[PRAAx] matEq
      (matSub (matMul (charMat a U m) L' m m m) (matMul (matMul X B' m r r) Φ_a m r m) m m)
      (scaleMat s (matSub L' (matMul (matMul X B' m r r) Eγ m r m) m m) m m) m m :=
    matEq_trans (matSub_congr_matEq eChar ePhi)
      (matEq_trans (matSub_common_right (scaleMat s L' m m)
          (scaleMat s (matMul (matMul X B' m r r) Eγ m r m) m m)
          (matMul (matMul X B' m r r) Eφ m r m) m m)
        (matEq_symm (scaleMat_sub s L' (matMul (matMul X B' m r r) Eγ m r m) m m)))
  have hDiv1 := peDivRect_congr_matEq hp eDiff
    (peDivRect_scale_integral hp (integral_scalarOfNat p a hp) hLift.andE₂)
  have hWInt := hUni.andE₂.andE₁
  have hWchar := hUni.andE₂.andE₂.andE₂
  have hDiv2 := peDivRect_matMul_left hp hWInt hDiv1
  let Z := matMul W X m m r
  let D2 := matSub L' (matMul Z (matMul B' Φ_a r r m) m r m) m m
  have hD2_eq : Γ ⊢[PRAAx] matEq D2
      (matMul W (matSub (matMul (charMat a U m) L' m m m)
        (matMul (matMul X B' m r r) Φ_a m r m) m m) m m m) m m := by
    have w1 : Γ ⊢[PRAAx] _ := matMul_sub_right W (matMul (charMat a U m) L' m m m)
      (matMul (matMul X B' m r r) Φ_a m r m) m m m
    have wL : Γ ⊢[PRAAx] matEq (matMul W (matMul (charMat a U m) L' m m m) m m m) L' m m := by
      have l1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc W (charMat a U m) L' m m m m)
      have l2 : Γ ⊢[PRAAx] _ := matMul_congr_left L' m m m hWchar
      have l3 : Γ ⊢[PRAAx] _ := matMul_id_left L' m m
      exact matEq_trans l1 (matEq_trans l2 l3)
    have wR : Γ ⊢[PRAAx] matEq (matMul W (matMul (matMul X B' m r r) Φ_a m r m) m m m)
        (matMul Z (matMul B' Φ_a r r m) m r m) m m := by
      have r1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc W (matMul X B' m r r) Φ_a m m r m)
      have r2 : Γ ⊢[PRAAx] _ := matMul_congr_left Φ_a m r m
        (matEq_symm (matMul_assoc W X B' m m r r))
      have r3 : Γ ⊢[PRAAx] _ := matMul_assoc Z B' Φ_a m r r m
      exact matEq_trans r1 (matEq_trans r2 r3)
    exact matEq_symm (matEq_trans w1 (matSub_congr_matEq wL wR))
  have hD2 : Γ ⊢[PRAAx] peDivRect p e D2 m m := peDivRect_congr_matEq hp hD2_eq hDiv2
  have hLsplit : Γ ⊢[PRAAx] matEq L' (matAdd (matMul Z (matMul B' Φ_a r r m) m r m) D2 m m) m m := by
    have s1 : Γ ⊢[PRAAx] _ := matAdd_comm (matMul Z (matMul B' Φ_a r r m) m r m) D2 m m
    have s2 : Γ ⊢[PRAAx] _ := matAdd_sub_cancel L' (matMul Z (matMul B' Φ_a r r m) m r m) m m
    exact matEq_symm (matEq_trans s1 s2)
  let M_ainv := localSmithInv p M_a m
  have hL_Ma_eq : Γ ⊢[PRAAx] matEq (matMul L' M_ainv m m m)
      (matAdd (matMul Z (matMul (matMul B' Φ_a r r m) M_ainv r m m) m r m)
        (matMul D2 M_ainv m m m) m m) m m := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left M_ainv m m m hLsplit
    have q2 : Γ ⊢[PRAAx] _ := matMul_add_left (matMul Z (matMul B' Φ_a r r m) m r m) D2 M_ainv m m m
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc Z (matMul B' Φ_a r r m) M_ainv m r m m
    have qAdd : Γ ⊢[PRAAx] _ := matAdd_congr_matEq q3 (matEq_refl (matMul D2 M_ainv m m m) m m)
    exact matEq_trans q1 (matEq_trans q2 qAdd)
  have hZInt : Γ ⊢[PRAAx] integralRect p Z m r :=
    integralRect_matMul p W X m m r hp hWInt hLift.andE₁
  have hB'Phi_Ma := imLattice_contains_image p B' Φ_a r m e hp hB'.andE₁ hΦ_a
  have hPart1 := integralRect_matMul p Z _ m r m hp hZInt hB'Phi_Ma
  have hPart2 := peDivRect_mul_modLattice_inv hp hMa hD2
  have hSubLMa : Γ ⊢[PRAAx] subModLattice p L' M_a m :=
    integralRect_congr_matEq p _ _ m m hp (wellFormedRect_matMul _ _ m m m) hL_Ma_eq
      (integralRect_matAdd p _ _ m m hp hPart1 hPart2)
  have hLenLMa := modLen_le_of_subModLattice p L' M_a m e hp hL' hMa hSubLMa
  have hSubKer := subModLattice_ker_tiltMap_of_tiltingSumLattice p B Eγ Eφ r m e a hp hB hEγ hEφ ha
  have hLenKer1 := modLen_le_of_subModLattice p (kerLattice p B Φ_a r m e)
    (kerLattice p B' Φ_a r m e) r e hp
    (isModLattice_kerLattice p B Φ_a r m e hp hB hΦ_a)
    (isModLattice_kerLattice p B' Φ_a r m e hp hB' hΦ_a) hSubKer
  have hAddPhi := modLen_ker_add_im p B' Φ_a r m e hp hB' hΦ_a
  have hAddGam := modLen_ker_add_im p B' Eγ r m e hp hB' hEγ
  have hLeSum := le_congr (.eqRefl _) (hAddPhi.eqTrans hAddGam.eqSymm)
    (add_le_add_left (modLen p (kerLattice p B' Φ_a r m e) r e) hLenLMa)
  have hLenKer2 := ipra_le_of_add_le_add_right hLeSum
  have hLenTgt := modLen_le_tiltingTarget p B B' Eγ Eφ r m e hp hB hB'
    (subModLattice_tiltingSumLattice p B Eγ Eφ r m e hp hB hEγ hEφ) hEγ hEφ
    (tiltingSumLattice_maps_into_base_im p B Eγ Eφ r m e hp hB hEγ hEφ)
  exact le_trans hLenKer1 (le_trans hLenKer2 hLenTgt)

theorem tilting_modLen_le_of_good (p B Eγ Eφ r m e a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (ha : Γ ⊢[PRAAx] lt a p)
    (hgood : Γ ⊢[PRAAx] badResidueBit p (tiltingMatrix p B Eγ Eφ r m e) m a ≐ zero) :
    Γ ⊢[PRAAx] le (modLen p (kerLattice p B (tiltMap a Eγ Eφ r m) r m e) r e)
      (modLen p (tiltingTargetLattice p B Eγ Eφ r m e) r e) :=
  tilting_modLen_le_of_unimodular p B Eγ Eφ r m e a
    (localSmithInv p (charMat a (tiltingMatrix p B Eγ Eφ r m e) m) m)
    hp hB hEγ hEφ ha
    (charMat_unimodular_of_good p a (tiltingMatrix p B Eγ Eφ r m e) m hp
      (integralRect_tiltingMatrix p B Eγ Eφ r m e hp hB hEγ hEφ) hgood)

/-- Explicit good unit `1 ≤ u < p` witnessing a tilting bound for one precision level. -/
def tiltingGoodUnitSingle (p B Eγ Eφ r m e : PTm n) : PTm n :=
  goodUnitSingle p (tiltingMatrix p B Eγ Eφ r m e) m

ipra_subst tiltingGoodUnitSingle [subst_goodUnitSingle, subst_tiltingMatrix]

theorem tilting_good_unit_single (p B Eγ Eφ r m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hm : Γ ⊢[PRAAx] lt (m + one) p) :
    let u := tiltingGoodUnitSingle p B Eγ Eφ r m e
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      le (modLen p (kerLattice p B (tiltMap u Eγ Eφ r m) r m e) r e)
        (modLen p (tiltingTargetLattice p B Eγ Eφ r m e) r e) := by
  intro u
  have hs := exists_good_unit_single p (tiltingMatrix p B Eγ Eφ r m e) m hp
    (integralRect_tiltingMatrix p B Eγ Eφ r m e hp hB hEγ hEφ) hm
  have hle := tilting_modLen_le_of_unimodular p B Eγ Eφ r m e u _ hp hB hEγ hEφ
    hs.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₂
  exact .andI hs.andE₁ (.andI hs.andE₂.andE₁
    (.andI hs.andE₂.andE₂.andE₁ (.andI hs.andE₂.andE₂.andE₂.andE₁ hle)))

/-- Strict single-level tilting drop when `B_old` contains `ker(B, Eγ)` but fails to map
via `Eφ` into `im(B, Eγ)`. -/
theorem tilting_single_strict (p B B_old Eγ Eφ r m e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r e)
    (hBold : Γ ⊢[PRAAx] isModLattice p B_old r e)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hm : Γ ⊢[PRAAx] lt (m + one) p)
    (hKsub : Γ ⊢[PRAAx] subModLattice p (kerLattice p B Eγ r m e) B_old r)
    (hFail : Γ ⊢[PRAAx] neg (integralRect p
      (matMul (matMul B_old Eφ r r m) (localSmithInv p (imLattice p B Eγ r m e) m) r m m) r m)) :
    let u := tiltingGoodUnitSingle p B Eγ Eφ r m e
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      lt (modLen p (kerLattice p B (tiltMap u Eγ Eφ r m) r m e) r e) (modLen p B_old r e) := by
  intro u
  have hg := tilting_good_unit_single p B Eγ Eφ r m e hp hB hEγ hEφ hm
  have hDrop := modLen_tiltingTarget_lt_of_not_mapped hp hB hBold hEγ hEφ hKsub hFail
  have hLt := lt_of_le_of_lt hg.andE₂.andE₂.andE₂.andE₂ hDrop
  exact .andI hg.andE₁ (.andI hg.andE₂.andE₁
    (.andI hg.andE₂.andE₂.andE₁ (.andI hg.andE₂.andE₂.andE₂.andE₁ hLt)))

/-- Explicit good unit `1 ≤ u < p` witnessing simultaneous tilting bounds at two cuts `(k, e)`. -/
def tiltingGoodUnitPair (p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m : PTm n) : PTm n :=
  goodUnitPair p (tiltingMatrix p B₁ Eγ₁ Eφ₁ r₁ m e₁) (tiltingMatrix p B₂ Eγ₂ Eφ₂ r₂ m e₂) m

ipra_subst tiltingGoodUnitPair [subst_goodUnitPair, subst_tiltingMatrix]

theorem tilting_good_unit_pair (p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r₁ e₁)
    (hEγ₁ : Γ ⊢[PRAAx] integralRect p Eγ₁ r₁ m) (hEφ₁ : Γ ⊢[PRAAx] integralRect p Eφ₁ r₁ m)
    (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r₂ e₂)
    (hEγ₂ : Γ ⊢[PRAAx] integralRect p Eγ₂ r₂ m) (hEφ₂ : Γ ⊢[PRAAx] integralRect p Eφ₂ r₂ m)
    (hm : Γ ⊢[PRAAx] lt (two * m + one) p) :
    let u := tiltingGoodUnitPair p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      le (modLen p (kerLattice p B₁ (tiltMap u Eγ₁ Eφ₁ r₁ m) r₁ m e₁) r₁ e₁)
        (modLen p (tiltingTargetLattice p B₁ Eγ₁ Eφ₁ r₁ m e₁) r₁ e₁) ⋏
      le (modLen p (kerLattice p B₂ (tiltMap u Eγ₂ Eφ₂ r₂ m) r₂ m e₂) r₂ e₂)
        (modLen p (tiltingTargetLattice p B₂ Eγ₂ Eφ₂ r₂ m e₂) r₂ e₂) := by
  intro u
  have hpU := exists_good_unit_pair p
    (tiltingMatrix p B₁ Eγ₁ Eφ₁ r₁ m e₁) (tiltingMatrix p B₂ Eγ₂ Eφ₂ r₂ m e₂) m hp
    (integralRect_tiltingMatrix p B₁ Eγ₁ Eφ₁ r₁ m e₁ hp hB₁ hEγ₁ hEφ₁)
    (integralRect_tiltingMatrix p B₂ Eγ₂ Eφ₂ r₂ m e₂ hp hB₂ hEγ₂ hEφ₂) hm
  have hle1 := tilting_modLen_le_of_unimodular p B₁ Eγ₁ Eφ₁ r₁ m e₁ u _
    hp hB₁ hEγ₁ hEφ₁ hpU.andE₂.andE₁ hpU.andE₂.andE₂.andE₂.andE₂.andE₁
  have hle2 := tilting_modLen_le_of_unimodular p B₂ Eγ₂ Eφ₂ r₂ m e₂ u _
    hp hB₂ hEγ₂ hEφ₂ hpU.andE₂.andE₁ hpU.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI hpU.andE₁ (.andI hpU.andE₂.andE₁
    (.andI hpU.andE₂.andE₂.andE₁ (.andI hpU.andE₂.andE₂.andE₂.andE₁ (.andI hle1 hle2))))

/-- Pair-cut tilting drop: at a single unit `u := tiltingGoodUnitPair ...`, cut 1 strictly drops
below `B_old₁` when `B_old₁ · Eφ₁` fails to map into `im(B₁, Eγ₁)`, while cut 2 stays `≤ B_old₂`. -/
theorem tilting_pair_strict_and_le (p B₁ B_old₁ Eγ₁ Eφ₁ r₁ e₁ B₂ B_old₂ Eγ₂ Eφ₂ r₂ e₂ m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r₁ e₁) (hBold₁ : Γ ⊢[PRAAx] isModLattice p B_old₁ r₁ e₁)
    (hEγ₁ : Γ ⊢[PRAAx] integralRect p Eγ₁ r₁ m) (hEφ₁ : Γ ⊢[PRAAx] integralRect p Eφ₁ r₁ m)
    (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r₂ e₂) (hBold₂ : Γ ⊢[PRAAx] isModLattice p B_old₂ r₂ e₂)
    (hEγ₂ : Γ ⊢[PRAAx] integralRect p Eγ₂ r₂ m) (hEφ₂ : Γ ⊢[PRAAx] integralRect p Eφ₂ r₂ m)
    (hm : Γ ⊢[PRAAx] lt (two * m + one) p)
    (hKsub₁ : Γ ⊢[PRAAx] subModLattice p (kerLattice p B₁ Eγ₁ r₁ m e₁) B_old₁ r₁)
    (hFail₁ : Γ ⊢[PRAAx] neg (integralRect p
      (matMul (matMul B_old₁ Eφ₁ r₁ r₁ m) (localSmithInv p (imLattice p B₁ Eγ₁ r₁ m e₁) m) r₁ m m) r₁ m))
    (hKsub₂ : Γ ⊢[PRAAx] subModLattice p (kerLattice p B₂ Eγ₂ r₂ m e₂) B_old₂ r₂) :
    let u := tiltingGoodUnitPair p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      lt (modLen p (kerLattice p B₁ (tiltMap u Eγ₁ Eφ₁ r₁ m) r₁ m e₁) r₁ e₁)
        (modLen p B_old₁ r₁ e₁) ⋏
      le (modLen p (kerLattice p B₂ (tiltMap u Eγ₂ Eφ₂ r₂ m) r₂ m e₂) r₂ e₂)
        (modLen p B_old₂ r₂ e₂) := by
  intro u
  have hg := tilting_good_unit_pair p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m
    hp hB₁ hEγ₁ hEφ₁ hB₂ hEγ₂ hEφ₂ hm
  have hDrop1 := modLen_tiltingTarget_lt_of_not_mapped hp hB₁ hBold₁ hEγ₁ hEφ₁ hKsub₁ hFail₁
  have hLt1 := lt_of_le_of_lt hg.andE₂.andE₂.andE₂.andE₂.andE₁ hDrop1
  have hK2 := isModLattice_kerLattice p B₂ Eγ₂ r₂ m e₂ hp hB₂ hEγ₂
  have hTgt2 := isModLattice_tiltingTargetLattice p B₂ Eγ₂ Eφ₂ r₂ m e₂ hp hB₂ hEγ₂ hEφ₂
  have hTgtSubK2 := tiltingTargetLattice_sub_ker p B₂ Eγ₂ Eφ₂ r₂ m e₂ hp hB₂ hEγ₂ hEφ₂
  have hTgtSubBold2 := subModLattice_trans hp hK2.andE₁ hK2.andE₂.andE₁ hTgtSubK2 hKsub₂
  have hLeTgt2 := modLen_le_of_subModLattice p
    (tiltingTargetLattice p B₂ Eγ₂ Eφ₂ r₂ m e₂) B_old₂ r₂ e₂ hp hTgt2 hBold₂ hTgtSubBold2
  have hLe2 := le_trans hg.andE₂.andE₂.andE₂.andE₂.andE₂ hLeTgt2
  exact .andI hg.andE₁ (.andI hg.andE₂.andE₁
    (.andI hg.andE₂.andE₂.andE₁ (.andI hg.andE₂.andE₂.andE₂.andE₁ (.andI hLt1 hLe2))))

/-! ## Section 3: Constructive Profile-Rank Descent Calculus -/

private def firstFullCutBase : PTm 1 := zero

private def firstFullCutStep (F : PTm 2) : PTm 3 :=
  let t := var 0
  let acc := var 1
  let q := var 2
  condVal (isLt acc t) acc
    (condVal (isEq (inst2 F t (fstT q)) (inst2 F (sndT q) (fstT q))) t (succ t))

/-- Primitive-recursive prefix finder for the first index `k < t` matching `F(k, param) = F(e, param)`. -/
def firstFullCutRec (F : PTm 2) (param e t : PTm n) : PTm n :=
  ap2 (rec2 firstFullCutBase (firstFullCutStep F)) t (pairT param e)

/-- Earliest cut `k ≤ e` with `inst2 F k param ≐ inst2 F e param`. -/
def firstFullCut (F : PTm 2) (param e : PTm n) : PTm n :=
  firstFullCutRec F param e (succ e)

@[simp] theorem subst_firstFullCutRec {l : ℕ} (σ : Fin n → PTm l) (F : PTm 2)
    (param e t : PTm n) :
    Syn.subst σ (firstFullCutRec F param e t) =
      firstFullCutRec F (Syn.subst σ param) (Syn.subst σ e) (Syn.subst σ t) := by
  simp only [firstFullCutRec, subst_ap2, subst_pairT]

@[simp] theorem subst_firstFullCut {l : ℕ} (σ : Fin n → PTm l) (F : PTm 2)
    (param e : PTm n) :
    Syn.subst σ (firstFullCut F param e) =
      firstFullCut F (Syn.subst σ param) (Syn.subst σ e) := by
  simp only [firstFullCut, subst_firstFullCutRec, PTm.subst_succ]

theorem firstFullCutRec_zero (F : PTm 2) (param e : PTm n) :
    Γ ⊢[PRAAx] firstFullCutRec F param e zero ≐ zero := by
  simpa only [firstFullCutRec, firstFullCutBase, PTm.subst_zero] using
    rec2_zero (Γ := Γ) firstFullCutBase (firstFullCutStep F) (pairT param e)

theorem firstFullCutRec_succ (F : PTm 2) (param e t : PTm n) :
    Γ ⊢[PRAAx] firstFullCutRec F param e (succ t) ≐
      condVal (isLt (firstFullCutRec F param e t) t) (firstFullCutRec F param e t)
        (condVal (isEq (inst2 F t param) (inst2 F e param)) t (succ t)) := by
  have hr : Γ ⊢[PRAAx] firstFullCutRec F param e (succ t) ≐
      condVal (isLt (firstFullCutRec F param e t) t) (firstFullCutRec F param e t)
        (condVal (isEq (inst2 F t (fstT (pairT param e)))
          (inst2 F (sndT (pairT param e)) (fstT (pairT param e)))) t (succ t)) := by
    simpa only [firstFullCutRec, firstFullCutStep, subst_condVal, subst_isLt, subst_isEq,
      subst_inst2, subst_fstT, subst_sndT, PTm.subst_succ, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using
      rec2_succ (Γ := Γ) firstFullCutBase (firstFullCutStep F) t (pairT param e)
  have hf : Γ ⊢[PRAAx] fstT (pairT param e) ≐ param := fst_pair param e
  have hs : Γ ⊢[PRAAx] sndT (pairT param e) ≐ e := snd_pair param e
  have hL : Γ ⊢[PRAAx] inst2 F t (fstT (pairT param e)) ≐ inst2 F t param :=
    congrInst2 F (.eqRefl t) hf
  have hR : Γ ⊢[PRAAx] inst2 F (sndT (pairT param e)) (fstT (pairT param e)) ≐ inst2 F e param :=
    congrInst2 F hs hf
  exact hr.eqTrans (condVal_congr (.eqRefl _) (.eqRefl _)
    (condVal_congr (isEq_congr hL hR) (.eqRefl t) (.eqRefl (succ t))))

private theorem firstFullCutRec_dichotomy (F : PTm 2) (param e t : PTm n) :
    Γ ⊢[PRAAx] (firstFullCutRec F param e t ≐ t) ⋎
      (lt (firstFullCutRec F param e t) t ⋏
        inst2 F (firstFullCutRec F param e t) param ≐ inst2 F e param) := by
  let p₁ := Syn.shift param; let e₁ := Syn.shift e
  let inv : Fm PTm (n + 1) :=
    (firstFullCutRec F p₁ e₁ (var 0) ≐ var 0) ⋎
      (lt (firstFullCutRec F p₁ e₁ (var 0)) (var 0) ⋏
        inst2 F (firstFullCutRec F p₁ e₁ (var 0)) p₁ ≐ inst2 F e₁ p₁)
  have hall : Γ ⊢[PRAAx] .all inv := by
    refine PRA.qfInd inv ⟨trivial, lt_QF _ _, trivial⟩ ?_ ?_
    · simp only [inv, p₁, e₁, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt,
        subst_firstFullCutRec, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift, PTm.subst_zero]
      exact .orI₁ (firstFullCutRec_zero F param e)
    · simp only [inv, p₁, e₁, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt,
        subst_firstFullCutRec, subst_inst2, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, PTm.subst_succ]
      let Δ := inv :: Γ.map Fm.shift
      let prev := firstFullCutRec F p₁ e₁ (var 0)
      have hs := firstFullCutRec_succ (Γ := Δ) F p₁ e₁ (var 0)
      refine .orE (Prf.hyp0 : Δ ⊢[PRAAx] (prev ≐ var 0) ⋎
        (lt prev (var 0) ⋏ inst2 F prev p₁ ≐ inst2 F e₁ p₁)) ?_ ?_
      · let Δ1 := (prev ≐ var 0) :: Δ
        have hlt0 : Δ1 ⊢[PRAAx] isLt prev (var 0) ≐ zero :=
          isLt_of_le (le_congr Prf.hyp0 (.eqRefl prev) (le_refl prev))
        have hCond : Δ1 ⊢[PRAAx] firstFullCutRec F p₁ e₁ (succ (var 0)) ≐
            condVal (isEq (inst2 F (var 0) p₁) (inst2 F e₁ p₁)) (var 0) (succ (var 0)) :=
          hs.wk.eqTrans (condVal_zero hlt0)
        refine .orE (eq_or_ne (inst2 F (var 0) p₁) (inst2 F e₁ p₁)) ?_ ?_
        · have hRec : ((inst2 F (var 0) p₁ ≐ inst2 F e₁ p₁) :: Δ1) ⊢[PRAAx]
              firstFullCutRec F p₁ e₁ (succ (var 0)) ≐ var 0 :=
            hCond.wk.eqTrans (condVal_one (isEq_of_eq Prf.hyp0))
          exact .orI₂ (.andI
            (le_congr (congrSucc hRec.eqSymm) (.eqRefl _) (le_refl (succ (var 0))))
            ((congrInst2 F hRec (.eqRefl p₁)).eqTrans Prf.hyp0))
        · exact .orI₁ (hCond.wk.eqTrans (condVal_zero (isEq_of_ne Prf.hyp0)))
      · let Δ2 := (lt prev (var 0) ⋏ inst2 F prev p₁ ≐ inst2 F e₁ p₁) :: Δ
        have hlt1 : Δ2 ⊢[PRAAx] isLt prev (var 0) ≐ one :=
          isLt_of_lt Prf.hyp0.andE₁
        have hRec : Δ2 ⊢[PRAAx] firstFullCutRec F p₁ e₁ (succ (var 0)) ≐ prev :=
          hs.wk.eqTrans (condVal_one hlt1)
        exact .orI₂ (.andI
          (lt_congr hRec.eqSymm (.eqRefl _) (lt_of_lt_of_le Prf.hyp0.andE₁ (le_succ_self (var 0))))
          ((congrInst2 F hRec (.eqRefl p₁)).eqTrans Prf.hyp0.andE₂))
  simpa only [inv, p₁, e₁, Fm.subst_or, Fm.subst_and, Fm.subst_eq, subst_lt,
    subst_firstFullCutRec, subst_inst2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using hall.allE t

private theorem firstFullCutRec_le_of_hit (F : PTm 2) (param e k t : PTm n)
    (hk : Γ ⊢[PRAAx] inst2 F k param ≐ inst2 F e param)
    (hkt : Γ ⊢[PRAAx] lt k t) :
    Γ ⊢[PRAAx] lt (firstFullCutRec F param e t) t ⋏ le (firstFullCutRec F param e t) k := by
  let p₁ := Syn.shift param; let e₁ := Syn.shift e; let k₁ := Syn.shift k
  let inv : Fm PTm (n + 1) :=
    lt k₁ (var 0) ⟶
      (lt (firstFullCutRec F p₁ e₁ (var 0)) (var 0) ⋏ le (firstFullCutRec F p₁ e₁ (var 0)) k₁)
  have hall : Γ ⊢[PRAAx] .all inv := by
    refine PRA.qfInd inv ⟨lt_QF _ _, lt_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [inv, p₁, e₁, k₁, Fm.subst_imp, Fm.subst_and, subst_lt, subst_le,
        subst_firstFullCutRec, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        PTm.subst_zero]
      exact .impI (lt_irrefl zero _ (lt_of_le_of_lt (zero_le k) Prf.hyp0))
    · simp only [inv, p₁, e₁, k₁, Fm.subst_imp, Fm.subst_and, subst_lt, subst_le,
        subst_firstFullCutRec, Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ]
      refine .impI ?_
      let Δ := lt k₁ (succ (var 0)) :: inv :: Γ.map Fm.shift
      let prev := firstFullCutRec F p₁ e₁ (var 0)
      have hs := firstFullCutRec_succ (Γ := Δ) F p₁ e₁ (var 0)
      refine .orE (Order.lt_succ_cases (Prf.hyp0 : Δ ⊢[PRAAx] lt k₁ (succ (var 0)))) ?_ ?_
      · let Δ1 := lt k₁ (var 0) :: Δ
        have hih := Prf.impE (Prf.hyp1.wk : Δ1 ⊢[PRAAx] inv) Prf.hyp0
        have hlt1 : Δ1 ⊢[PRAAx] isLt prev (var 0) ≐ one :=
          isLt_of_lt (lt_of_le_of_lt hih.andE₂ Prf.hyp0)
        have hRec : Δ1 ⊢[PRAAx] firstFullCutRec F p₁ e₁ (succ (var 0)) ≐ prev :=
          hs.wk.eqTrans (condVal_one hlt1)
        exact .andI
          (lt_congr hRec.eqSymm (.eqRefl _) (lt_of_lt_of_le hih.andE₁ (le_succ_self (var 0))))
          (le_congr hRec.eqSymm (.eqRefl _) hih.andE₂)
      · let Δ2 := (k₁ ≐ var 0) :: Δ
        have hkEq : Δ2 ⊢[PRAAx] inst2 F (var 0) p₁ ≐ inst2 F e₁ p₁ := by
          have hk₁ : Δ2 ⊢[PRAAx] inst2 F k₁ p₁ ≐ inst2 F e₁ p₁ := by
            simpa only [p₁, e₁, k₁, Fm.shift, subst_inst2, Fm.subst_eq, Syn.shift] using
              hk.shift.wk.wk.wk
          exact (congrInst2 F Prf.hyp0.eqSymm (.eqRefl p₁)).eqTrans hk₁
        refine .orE (firstFullCutRec_dichotomy F p₁ e₁ (var 0)) ?_ ?_
        · let Δ2a := (prev ≐ var 0) :: Δ2
          have hlt0 : Δ2a ⊢[PRAAx] isLt prev (var 0) ≐ zero :=
            isLt_of_le (le_congr Prf.hyp0 (.eqRefl prev) (le_refl prev))
          have hRec : Δ2a ⊢[PRAAx] firstFullCutRec F p₁ e₁ (succ (var 0)) ≐ var 0 :=
            (hs.wk.wk.eqTrans (condVal_zero hlt0)).eqTrans (condVal_one (isEq_of_eq hkEq.wk))
          exact .andI
            (lt_congr hRec.eqSymm (.eqRefl _) (le_refl (succ (var 0))))
            (le_congr hRec.eqSymm Prf.hyp1.eqSymm (le_refl (var 0)))
        · let Δ2b := (lt prev (var 0) ⋏ inst2 F prev p₁ ≐ inst2 F e₁ p₁) :: Δ2
          have hlt1 : Δ2b ⊢[PRAAx] isLt prev (var 0) ≐ one :=
            isLt_of_lt Prf.hyp0.andE₁
          have hRec : Δ2b ⊢[PRAAx] firstFullCutRec F p₁ e₁ (succ (var 0)) ≐ prev :=
            hs.wk.wk.eqTrans (condVal_one hlt1)
          exact .andI
            (lt_congr hRec.eqSymm (.eqRefl _) (lt_of_lt_of_le Prf.hyp0.andE₁ (le_succ_self (var 0))))
            (le_congr hRec.eqSymm Prf.hyp1.eqSymm (le_of_lt Prf.hyp0.andE₁))
  have hAt : Γ ⊢[PRAAx] lt k t ⟶
      (lt (firstFullCutRec F param e t) t ⋏ le (firstFullCutRec F param e t) k) := by
    simpa only [inv, p₁, e₁, k₁, Fm.subst_imp, Fm.subst_and, subst_lt, subst_le,
      subst_firstFullCutRec, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE t
  exact Prf.impE hAt hkt

theorem firstFullCut_le_top (F : PTm 2) (param e : PTm n) :
    Γ ⊢[PRAAx] le (firstFullCut F param e) e :=
  (firstFullCutRec_le_of_hit F param e e (succ e) (.eqRefl _) (le_refl (succ e))).andE₂

theorem firstFullCut_eq (F : PTm 2) (param e : PTm n) :
    Γ ⊢[PRAAx] inst2 F (firstFullCut F param e) param ≐ inst2 F e param := by
  refine .orE (firstFullCutRec_dichotomy F param e (succ e)) ?_ Prf.hyp0.andE₂
  exact le_lt_absurd _ (firstFullCut_le_top F param e).wk
    (lt_congr (.eqRefl e) Prf.hyp0.eqSymm (le_refl (succ e)))

theorem firstFullCut_minimal (F : PTm 2) (param e k : PTm n)
    (hk : Γ ⊢[PRAAx] inst2 F k param ≐ inst2 F e param) :
    Γ ⊢[PRAAx] le (firstFullCut F param e) k := by
  refine .orE (lt_or_le e k) ?_ ?_
  · exact le_trans (firstFullCut_le_top F param e).wk (le_of_lt Prf.hyp0)
  · exact (firstFullCutRec_le_of_hit F param e k (succ e) hk.wk (Order.lt_succ_of_le Prf.hyp0)).andE₂

/-- Object-language monotonicity predicate for `k ↦ inst2 F k param` on `[0, e]`. -/
def isMonotoneOn (F : PTm 2) (param e : PTm n) : Fm PTm n :=
  .all (.all (le (var 1) (var 0) ⟶ le (var 0) (Syn.shift (Syn.shift e)) ⟶
    le (inst2 F (var 1) (Syn.shift (Syn.shift param)))
      (inst2 F (var 0) (Syn.shift (Syn.shift param)))))

@[simp] theorem subst_isMonotoneOn {l : ℕ} (σ : Fin n → PTm l) (F : PTm 2)
    (param e : PTm n) :
    (isMonotoneOn F param e).subst σ =
      isMonotoneOn F (Syn.subst σ param) (Syn.subst σ e) := by
  simp only [isMonotoneOn, Fm.subst_all, Fm.subst_imp, subst_le, subst_inst2,
    Syn.subst_var, Syn.up_zero, Syn.up_one, Syn.shift_var, Fin.succ_zero_eq_one,
    subst_up_shift, subst_succ_eq_shift]

theorem isMonotoneOn_at {F : PTm 2} {param e a b : PTm n}
    (hmono : Γ ⊢[PRAAx] isMonotoneOn F param e)
    (hab : Γ ⊢[PRAAx] le a b) (hbe : Γ ⊢[PRAAx] le b e) :
    Γ ⊢[PRAAx] le (inst2 F a param) (inst2 F b param) := by
  have h1 := hmono.allE a
  have h2 : Γ ⊢[PRAAx] le a b ⟶ le b e ⟶ le (inst2 F a param) (inst2 F b param) := by
    simpa only [isMonotoneOn, Fm.subst_all, Fm.subst_imp, subst_le, subst_inst2,
      Syn.subst_var, Syn.up_zero, Syn.up_one, Syn.inst_zero, Syn.subst_inst_shift,
      subst_up_shift, subst_succ_eq_shift] using h1.allE b
  exact Prf.impE (Prf.impE h2 hab) hbe

/-- Two-precision profile rank `(e + 1) * F(e) + (e ∸ firstFullCut F param e)`. -/
def profileRank (F : PTm 2) (param e : PTm n) : PTm n :=
  succ e * inst2 F e param + PTm.monus e (firstFullCut F param e)

@[simp] theorem subst_profileRank {l : ℕ} (σ : Fin n → PTm l) (F : PTm 2)
    (param e : PTm n) :
    Syn.subst σ (profileRank F param e) =
      profileRank F (Syn.subst σ param) (Syn.subst σ e) := by
  simp only [profileRank, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_monus,
    subst_inst2, subst_firstFullCut]

theorem profileRank_le_top_bound (F : PTm 2) (param e : PTm n) :
    Γ ⊢[PRAAx] le (profileRank F param e) (succ e * inst2 F e param + e) :=
  add_le_add_left (succ e * inst2 F e param) (Common.monus_le_self e (firstFullCut F param e))

theorem profileRank_lt_of_top_lt (F G : PTm 2) (paramF paramG e : PTm n)
    (h : Γ ⊢[PRAAx] lt (inst2 G e paramG) (inst2 F e paramF)) :
    Γ ⊢[PRAAx] lt (profileRank G paramG e) (profileRank F paramF e) := by
  have hBnd : Γ ⊢[PRAAx] _ := Order.succ_le_succ (profileRank_le_top_bound G paramG e)
  have hRing : Γ ⊢[PRAAx] succ (succ e * inst2 G e paramG + e) ≐
      succ e * succ (inst2 G e paramG) := by ipra_ring
  have hMul := mul_le_mul_left (succ e) h
  have hUp : Γ ⊢[PRAAx] le (succ e * inst2 F e paramF) (profileRank F paramF e) :=
    le_add_right _ _
  exact le_trans (le_congr (.eqRefl _) hRing hBnd) (le_trans hMul hUp)

private theorem monus_lt_monus_of_lt {e x y : PTm n}
    (hxy : Γ ⊢[PRAAx] lt x y) (hye : Γ ⊢[PRAAx] le y e) :
    Γ ⊢[PRAAx] lt (PTm.monus e y) (PTm.monus e x) := by
  have ey : Γ ⊢[PRAAx] e ≐ y + PTm.monus e y := eq_add_of_le hye
  have yx : Γ ⊢[PRAAx] y ≐ succ x + PTm.monus y (succ x) := eq_add_of_le hxy
  have ex : Γ ⊢[PRAAx] e ≐ x + succ (PTm.monus y (succ x) + PTm.monus e y) :=
    ey.eqTrans ((congrAdd yx (.eqRefl _)).eqTrans (by ipra_ring))
  have hm := Common.monus_of_eq ex
  have hs : Γ ⊢[PRAAx] le (succ (PTm.monus e y))
      (succ (PTm.monus y (succ x) + PTm.monus e y)) :=
    Order.succ_le_succ (le_add_left (PTm.monus e y) (PTm.monus y (succ x)))
  exact le_congr (.eqRefl _) hm.eqSymm hs

private theorem monus_le_monus_of_le {e x y : PTm n}
    (hxy : Γ ⊢[PRAAx] le x y) (hye : Γ ⊢[PRAAx] le y e) :
    Γ ⊢[PRAAx] le (PTm.monus e y) (PTm.monus e x) := by
  have ey : Γ ⊢[PRAAx] e ≐ y + PTm.monus e y := eq_add_of_le hye
  have yx : Γ ⊢[PRAAx] y ≐ x + PTm.monus y x := eq_add_of_le hxy
  have ex : Γ ⊢[PRAAx] e ≐ x + (PTm.monus y x + PTm.monus e y) :=
    ey.eqTrans ((congrAdd yx (.eqRefl _)).eqTrans (add_assoc _ _ _))
  exact le_congr (.eqRefl _) (Common.monus_of_eq ex).eqSymm (le_add_left _ _)

theorem profileRank_lt_of_cut (F G : PTm 2) (paramF paramG e k : PTm n)
    (hGmono : Γ ⊢[PRAAx] isMonotoneOn G paramG e)
    (hke : Γ ⊢[PRAAx] le k e)
    (hfull : Γ ⊢[PRAAx] inst2 F k paramF ≐ inst2 F e paramF)
    (htop : Γ ⊢[PRAAx] le (inst2 G e paramG) (inst2 F e paramF))
    (hcut : Γ ⊢[PRAAx] lt (inst2 G k paramG) (inst2 F k paramF)) :
    Γ ⊢[PRAAx] lt (profileRank G paramG e) (profileRank F paramF e) := by
  refine .orE (lt_or_eq_of_le htop) ?_ ?_
  · exact profileRank_lt_of_top_lt F G paramF paramG e Prf.hyp0
  · let Δ := (inst2 G e paramG ≐ inst2 F e paramF) :: Γ
    have hkFirst : Δ ⊢[PRAAx] lt k (firstFullCut G paramG e) := by
      refine .orE (lt_or_le k (firstFullCut G paramG e)) Prf.hyp0 ?_
      have hGmonoCut := isMonotoneOn_at hGmono.wk.wk (Prf.hyp0 :
        (le (firstFullCut G paramG e) k :: Δ) ⊢[PRAAx] _) hke.wk.wk
      have hEq1 : (le (firstFullCut G paramG e) k :: Δ) ⊢[PRAAx]
          inst2 G (firstFullCut G paramG e) paramG ≐ inst2 F k paramF :=
        (firstFullCut_eq G paramG e).eqTrans (Prf.hyp1.eqTrans hfull.wk.wk.eqSymm)
      have hBad := le_congr hEq1 (.eqRefl _) hGmonoCut
      exact le_lt_absurd _ hBad hcut.wk.wk
    have hFirstLe : Δ ⊢[PRAAx] le (firstFullCut F paramF e) k :=
      firstFullCut_minimal F paramF e k hfull.wk
    have hFirstLt : Δ ⊢[PRAAx] lt (firstFullCut F paramF e) (firstFullCut G paramG e) :=
      lt_of_le_of_lt hFirstLe hkFirst
    have hMonLt := monus_lt_monus_of_lt hFirstLt (firstFullCut_le_top G paramG e)
    have hMulEq : Δ ⊢[PRAAx] succ e * inst2 G e paramG ≐ succ e * inst2 F e paramF :=
      congrMul (.eqRefl _) Prf.hyp0
    have hAdd1 : Δ ⊢[PRAAx]
        le (succ (succ e * inst2 G e paramG + PTm.monus e (firstFullCut G paramG e)))
          (succ e * inst2 G e paramG + PTm.monus e (firstFullCut F paramF e)) :=
      le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hMonLt)
    exact le_congr (.eqRefl _) (congrAdd hMulEq (.eqRefl _)) hAdd1

theorem profileRank_le_of_le (F G : PTm 2) (paramF paramG e : PTm n)
    (hFmono : Γ ⊢[PRAAx] isMonotoneOn F paramF e)
    (hle : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift e) ⟶
      le (inst2 G (var 0) (Syn.shift paramG)) (inst2 F (var 0) (Syn.shift paramF)))) :
    Γ ⊢[PRAAx] le (profileRank G paramG e) (profileRank F paramF e) := by
  have hAtE : Γ ⊢[PRAAx] le (inst2 G e paramG) (inst2 F e paramF) := by
    have ha : Γ ⊢[PRAAx] le e e ⟶ le (inst2 G e paramG) (inst2 F e paramF) := by
      simpa only [Fm.subst_imp, subst_le, subst_inst2, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using hle.allE e
    exact Prf.impE ha (le_refl e)
  refine .orE (lt_or_eq_of_le hAtE) ?_ ?_
  · exact le_of_lt (profileRank_lt_of_top_lt F G paramF paramG e Prf.hyp0)
  · let Δ := (inst2 G e paramG ≐ inst2 F e paramF) :: Γ
    let cG := firstFullCut G paramG e
    have hcG_le : Δ ⊢[PRAAx] le cG e := firstFullCut_le_top G paramG e
    have hLe1 : Δ ⊢[PRAAx] le (inst2 F cG paramF) (inst2 F e paramF) :=
      isMonotoneOn_at hFmono.wk hcG_le (le_refl e)
    have hAtCG : Δ ⊢[PRAAx] le (inst2 G cG paramG) (inst2 F cG paramF) := by
      have ha : Δ ⊢[PRAAx] le cG e ⟶ le (inst2 G cG paramG) (inst2 F cG paramF) := by
        simpa only [Fm.subst_imp, subst_le, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift] using hle.wk.allE cG
      exact Prf.impE ha hcG_le
    have hLe2 : Δ ⊢[PRAAx] le (inst2 F e paramF) (inst2 F cG paramF) :=
      le_congr ((firstFullCut_eq G paramG e).eqTrans Prf.hyp0) (.eqRefl _) hAtCG
    have hFeq : Δ ⊢[PRAAx] inst2 F cG paramF ≐ inst2 F e paramF := le_antisymm hLe1 hLe2
    have hCutLe : Δ ⊢[PRAAx] le (firstFullCut F paramF e) cG :=
      firstFullCut_minimal F paramF e cG hFeq
    have hMonLe := monus_le_monus_of_le hCutLe hcG_le
    have hMulEq : Δ ⊢[PRAAx] succ e * inst2 G e paramG ≐ succ e * inst2 F e paramF :=
      congrMul (.eqRefl _) Prf.hyp0
    exact le_congr (.eqRefl _) (congrAdd hMulEq (.eqRefl _)) (add_le_add_left _ hMonLe)

private theorem subst_inst_var0_up_shift (t : PTm n) :
    Syn.subst (Syn.inst (var 0))
        (Syn.subst (Syn.up (fun i : Fin n => var i.succ)) (Syn.shift t)) =
      Syn.shift t := by
  rw [subst_up_shift, Syn.subst_inst_shift]
  rfl

/-- Finite sum strict decrease: if `f(i, x) ≤ g(i, y)` for all `i < N` and `f(idx, x) < g(idx, y)`
at some `idx < N`, then `∑_{i<N} f(i, x) < ∑_{i<N} g(i, y)`. -/
theorem sum_lt_params (f g : PTm 2) (x y N idx : PTm n) (hidx : Γ ⊢[PRAAx] lt idx N)
    (hle : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))))
    (hlt : Γ ⊢[PRAAx] lt (inst2 f idx x) (inst2 g idx y)) :
    Γ ⊢[PRAAx] lt (ap2 (sumF f) N x) (ap2 (sumF g) N y) := by
  let x₁ := Syn.shift x; let y₁ := Syn.shift y
  let N₁ := Syn.shift N; let idx₁ := Syn.shift idx
  let P : Fm PTm (n + 1) :=
    (le (var 0) idx₁ ⋏ le (ap2 (sumF f) (var 0) x₁) (ap2 (sumF g) (var 0) y₁)) ⋎
    (lt idx₁ (var 0) ⋏ lt (ap2 (sumF f) (var 0) x₁) (ap2 (sumF g) (var 0) y₁))
  have hAtN : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine LeanProofs.IPRA.qfIndUpTo N ⟨⟨le_QF _ _, le_QF _ _⟩, ⟨lt_QF _ _, lt_QF _ _⟩⟩ ?_ ?_
    · simp only [P, x₁, y₁, idx₁, Fm.subst_or, Fm.subst_and, subst_le, subst_lt, subst_ap2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_zero]
      exact .orI₁ (.andI (zero_le idx)
        (le_congr (sum_zero f x).eqSymm (sum_zero g y).eqSymm (le_refl zero)))
    · simp only [P, x₁, y₁, idx₁, Fm.subst_or, Fm.subst_and, subst_le, subst_lt, subst_ap2,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift, PTm.subst_succ]
      refine .impI ?_
      let Δ := lt (var 0) N₁ :: P :: Γ.map Fm.shift
      have hleAt : Δ ⊢[PRAAx] le (inst2 f (var 0) x₁) (inst2 g (var 0) y₁) := by
        have ha : Δ ⊢[PRAAx] lt (var 0) N₁ ⟶ le (inst2 f (var 0) x₁) (inst2 g (var 0) y₁) := by
          simpa only [N₁, x₁, y₁, Fm.subst_imp, subst_lt, subst_le, subst_inst2,
            Syn.subst_var, Syn.up_zero, Syn.inst_zero, subst_inst_var0_up_shift] using
            hle.shift.wk.wk.allE (var 0)
        exact Prf.impE ha Prf.hyp0
      have eF := sum_succ' (Γ := Δ) f (var 0) x₁
      have eG := sum_succ' (Γ := Δ) g (var 0) y₁
      refine .orE (Prf.hyp1 : Δ ⊢[PRAAx] _) ?_ ?_
      · let Δ1 := (le (var 0) idx₁ ⋏ le (ap2 (sumF f) (var 0) x₁) (ap2 (sumF g) (var 0) y₁)) :: Δ
        refine .orE (lt_or_eq_of_le Prf.hyp0.andE₁) ?_ ?_
        · exact .orI₁ (.andI Prf.hyp0 (le_congr eF.wk.wk.eqSymm eG.wk.wk.eqSymm
            (add_le_add₂ Prf.hyp1.andE₂ hleAt.wk.wk)))
        · let Δ1b := (var 0 ≐ idx₁) :: Δ1
          have hltIdx : Δ1b ⊢[PRAAx] lt idx₁ (succ (var 0)) :=
            le_congr (congrSucc Prf.hyp0) (.eqRefl _) (le_refl (succ (var 0)))
          have hltTerm : Δ1b ⊢[PRAAx] lt (inst2 f (var 0) x₁) (inst2 g (var 0) y₁) := by
            have hs : Δ1b ⊢[PRAAx] lt (inst2 f idx₁ x₁) (inst2 g idx₁ y₁) := by
              simpa only [idx₁, x₁, y₁, Fm.shift, subst_lt, subst_inst2, Syn.shift] using
                hlt.shift.wk.wk.wk.wk
            exact lt_congr (congrInst2 f Prf.hyp0.eqSymm (.eqRefl _))
              (congrInst2 g Prf.hyp0.eqSymm (.eqRefl _)) hs
          have hSum := le_congr (add_succ _ _) (.eqRefl _)
            (add_le_add₂ Prf.hyp1.andE₂ hltTerm)
          exact .orI₂ (.andI hltIdx (le_congr (congrSucc eF.wk.wk.eqSymm) eG.wk.wk.eqSymm hSum))
      · let Δ2 := (lt idx₁ (var 0) ⋏ lt (ap2 (sumF f) (var 0) x₁) (ap2 (sumF g) (var 0) y₁)) :: Δ
        have hltIdx : Δ2 ⊢[PRAAx] lt idx₁ (succ (var 0)) :=
          lt_of_lt_of_le Prf.hyp0.andE₁ (le_succ_self (var 0))
        have hSum : Δ2 ⊢[PRAAx]
            le (succ (ap2 (sumF f) (var 0) x₁ + inst2 f (var 0) x₁))
              (ap2 (sumF g) (var 0) y₁ + inst2 g (var 0) y₁) :=
          le_congr (succ_add _ _) (.eqRefl _) (add_le_add₂ Prf.hyp0.andE₂ hleAt.wk)
        exact .orI₂ (.andI hltIdx (le_congr (congrSucc eF.wk.eqSymm) eG.wk.eqSymm hSum))
  have hRes : Γ ⊢[PRAAx]
      (le N idx ⋏ le (ap2 (sumF f) N x) (ap2 (sumF g) N y)) ⋎
      (lt idx N ⋏ lt (ap2 (sumF f) N x) (ap2 (sumF g) N y)) := by
    simpa only [P, x₁, y₁, idx₁, Fm.subst_or, Fm.subst_and, subst_le, subst_lt, subst_ap2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hAtN
  exact .orE hRes (le_lt_absurd _ Prf.hyp0.andE₁ hidx.wk) Prf.hyp0.andE₂

/-- Constructive pair-cut profile-rank descent theorem: when cut `k ≤ e` is a full-length cut for
`paramOld`, `B_old₁ · Eφ₁` fails to map into `im(B₁, Eγ₁)`, `B_old₂` contains `ker(B₂, Eγ₂)`,
and `F` reads the corresponding module lengths at `k` and `e`, `u := tiltingGoodUnitPair ...`
strictly decreases `profileRank F paramNew e < profileRank F paramOld e`. -/
theorem tilting_profileRank_drop_pair
    (F : PTm 2) (paramNew paramOld e k p : PTm n)
    (B₁ B_old₁ Eγ₁ Eφ₁ r₁ e₁ B₂ B_old₂ Eγ₂ Eφ₂ r₂ e₂ m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hB₁ : Γ ⊢[PRAAx] isModLattice p B₁ r₁ e₁) (hBold₁ : Γ ⊢[PRAAx] isModLattice p B_old₁ r₁ e₁)
    (hEγ₁ : Γ ⊢[PRAAx] integralRect p Eγ₁ r₁ m) (hEφ₁ : Γ ⊢[PRAAx] integralRect p Eφ₁ r₁ m)
    (hB₂ : Γ ⊢[PRAAx] isModLattice p B₂ r₂ e₂) (hBold₂ : Γ ⊢[PRAAx] isModLattice p B_old₂ r₂ e₂)
    (hEγ₂ : Γ ⊢[PRAAx] integralRect p Eγ₂ r₂ m) (hEφ₂ : Γ ⊢[PRAAx] integralRect p Eφ₂ r₂ m)
    (hm : Γ ⊢[PRAAx] lt (two * m + one) p)
    (hKsub₁ : Γ ⊢[PRAAx] subModLattice p (kerLattice p B₁ Eγ₁ r₁ m e₁) B_old₁ r₁)
    (hFail₁ : Γ ⊢[PRAAx] neg (integralRect p
      (matMul (matMul B_old₁ Eφ₁ r₁ r₁ m) (localSmithInv p (imLattice p B₁ Eγ₁ r₁ m e₁) m) r₁ m m) r₁ m))
    (hKsub₂ : Γ ⊢[PRAAx] subModLattice p (kerLattice p B₂ Eγ₂ r₂ m e₂) B_old₂ r₂)
    (hNewMono : Γ ⊢[PRAAx] isMonotoneOn F paramNew e)
    (hke : Γ ⊢[PRAAx] le k e)
    (hfull : Γ ⊢[PRAAx] inst2 F k paramOld ≐ inst2 F e paramOld)
    (hNewK : Γ ⊢[PRAAx] inst2 F k paramNew ≐
      modLen p (kerLattice p B₁ (tiltMap
        (tiltingGoodUnitPair p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m) Eγ₁ Eφ₁ r₁ m) r₁ m e₁) r₁ e₁)
    (hOldK : Γ ⊢[PRAAx] inst2 F k paramOld ≐ modLen p B_old₁ r₁ e₁)
    (hNewE : Γ ⊢[PRAAx] inst2 F e paramNew ≐
      modLen p (kerLattice p B₂ (tiltMap
        (tiltingGoodUnitPair p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m) Eγ₂ Eφ₂ r₂ m) r₂ m e₂) r₂ e₂)
    (hOldE : Γ ⊢[PRAAx] inst2 F e paramOld ≐ modLen p B_old₂ r₂ e₂) :
    let u := tiltingGoodUnitPair p B₁ Eγ₁ Eφ₁ r₁ e₁ B₂ Eγ₂ Eφ₂ r₂ e₂ m
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      lt (profileRank F paramNew e) (profileRank F paramOld e) := by
  intro u
  have ht := tilting_pair_strict_and_le p B₁ B_old₁ Eγ₁ Eφ₁ r₁ e₁ B₂ B_old₂ Eγ₂ Eφ₂ r₂ e₂ m
    hp hB₁ hBold₁ hEγ₁ hEφ₁ hB₂ hBold₂ hEγ₂ hEφ₂ hm hKsub₁ hFail₁ hKsub₂
  have hCut := lt_congr hNewK.eqSymm hOldK.eqSymm ht.andE₂.andE₂.andE₂.andE₂.andE₁
  have hTop := le_congr hNewE.eqSymm hOldE.eqSymm ht.andE₂.andE₂.andE₂.andE₂.andE₂
  have hDrop := profileRank_lt_of_cut F F paramOld paramNew e k hNewMono hke hfull hTop hCut
  exact .andI ht.andE₁ (.andI ht.andE₂.andE₁
    (.andI ht.andE₂.andE₂.andE₁ (.andI ht.andE₂.andE₂.andE₂.andE₁ hDrop)))

/-- Single-cut top-level profile-rank descent (`m + 1 < p`) when the top length strictly drops. -/
theorem tilting_profileRank_drop_single
    (F : PTm 2) (paramNew paramOld e p B B_old Eγ Eφ r m eL : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hB : Γ ⊢[PRAAx] isModLattice p B r eL)
    (hBold : Γ ⊢[PRAAx] isModLattice p B_old r eL)
    (hEγ : Γ ⊢[PRAAx] integralRect p Eγ r m) (hEφ : Γ ⊢[PRAAx] integralRect p Eφ r m)
    (hm : Γ ⊢[PRAAx] lt (m + one) p)
    (hKsub : Γ ⊢[PRAAx] subModLattice p (kerLattice p B Eγ r m eL) B_old r)
    (hFail : Γ ⊢[PRAAx] neg (integralRect p
      (matMul (matMul B_old Eφ r r m) (localSmithInv p (imLattice p B Eγ r m eL) m) r m m) r m))
    (hNewE : Γ ⊢[PRAAx] inst2 F e paramNew ≐
      modLen p (kerLattice p B (tiltMap (tiltingGoodUnitSingle p B Eγ Eφ r m eL) Eγ Eφ r m) r m eL) r eL)
    (hOldE : Γ ⊢[PRAAx] inst2 F e paramOld ≐ modLen p B_old r eL) :
    let u := tiltingGoodUnitSingle p B Eγ Eφ r m eL
    Γ ⊢[PRAAx] le one u ⋏ lt u p ⋏
      nonzero (scalarOfNat u) ⋏ ZT.eq (value p (scalarOfNat u)) (ZT.ofNat zero) ⋏
      lt (profileRank F paramNew e) (profileRank F paramOld e) := by
  intro u
  have ht := tilting_single_strict p B B_old Eγ Eφ r m eL hp hB hBold hEγ hEφ hm hKsub hFail
  have hTop := lt_congr hNewE.eqSymm hOldE.eqSymm ht.andE₂.andE₂.andE₂.andE₂
  have hDrop := profileRank_lt_of_top_lt F F paramOld paramNew e hTop
  exact .andI ht.andE₁ (.andI ht.andE₂.andE₁
    (.andI ht.andE₂.andE₂.andE₁ (.andI ht.andE₂.andE₂.andE₂.andE₁ hDrop)))

/-! ## Section 4: Axiom Audit -/

#print axioms subModLattice_rev_of_modLen_eq
#print axioms modLen_tiltingTarget_lt_of_not_mapped
#print axioms tiltingSumLattice_maps_into_own_im
#print axioms tilting_modLen_le_of_unimodular
#print axioms tilting_single_strict
#print axioms tilting_pair_strict_and_le
#print axioms firstFullCut_eq
#print axioms firstFullCut_minimal
#print axioms profileRank_lt_of_cut
#print axioms profileRank_le_of_le
#print axioms sum_lt_params
#print axioms tilting_profileRank_drop_pair
#print axioms tilting_profileRank_drop_single

end LeanProofs.IPRA.Analysis.RationalLocalTiltingDescent


