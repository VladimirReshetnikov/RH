import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderForm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvester
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-!
# Jacobi Complementary Minors, Primitive Saturation, and Orthogonal Unimodular Bases

General `p`-local linear algebra module (outside `GRH/`) formalizing the constructive iPRA
analogues of:
- `HermitianMatrices.jacobi_complementary_minor`: block complementary minor identities for
  two-sided inverses (`jacobi_complementary_minor_top`, `jacobi_complementary_minor_bot`);
- `LatticeCovolumes.det_swapped_hyperbolic_border` and `det_wide_gram_border`: hyperbolic
  stabilization of bordered Gram determinants;
- `HermiteForm` / `PartnerAlgebra`: constructive `p`-local primitive saturation (`colSatPrim`,
  `colSatLeftInv`, `colSatFactor`, `colSatInv`, `colSatVal`), universal preimage
  characterization (`colSat_preimage_iff`), unimodular extension of primitive columns
  (`colSat_unimodular_extend`), and orthogonal unimodular basis construction
  (`orthBasis_unimodular`, `exists_mulVec_eq_of_orthogonal`).

The complementary-lattice discriminant identity (`jacobi_perp_discriminant`) and isotropic
retraction stabilization (`jacobi_retracted`) live in the companion module
`RationalLocalJacobiRetraction`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalJacobi

open_ipra
open LeanProofs.IPRA (one two inst2 subst_inst2 congrInst2 add_zero zero_add add_comm
  add_assoc zero_le eq_add_of_le le_of_eq_add monus_zero add_monus add_monus'
  le_antisymm add_le_add_left add_le_add_right)
open LeanProofs.IPRA.Common (monus_of_eq)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalAlgebra (add_congr add_commutative multiply_congr multiply_commutative
  multiply_associative)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalDivision (divide subtract reciprocal reciprocal_guard multiply_one_right
  multiply_zero_right add_zero_right rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_trans rationalEq_recode rationalEq_add_congr rationalEq_multiply_congr)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value ratio subst_ratio
  congr_value value_multiply value_power)
open RationalPrimeValuationOrder (value_one value_reciprocal value_divide zle_refl zle_trans
  zle_congr zle_add zle_neg zle_antisymm nonzero_of_rationalEq not_nonzero_of_rationalEq_zero)
open RationalMatrixAlgebra (subst_up_shift subst_succ_eq_shift cell_congr
  identityMat subst_identityMat identityMat_at
  unimodular subst_unimodular unimodular_det_unit
  wellFormedRect_matMul wellFormedRect_identityMat
  integralRect integralRect_intro integralRect_at integralRect_congr_matEq integralRect_matMul
  integralRect_identityMat integralMatrix_of_integralRect subst_integralRect
  matEq matEq_intro matEq_at matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul
  determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalBlockMatrices (subMat subst_subMat subMat_at hcatMat subst_hcatMat
  hcatMat_left hcatMat_right integralRect_hcatMat vcatMat subst_vcatMat
  vcatMat_top vcatMat_bot integralRect_vcatMat blockDiagMat subst_blockDiagMat
  blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br integralRect_blockDiagMat
  blockDiagMat_mul determinant_blockDiag
  shiftPermMat subst_shiftPermMat shiftPermInvMat subst_shiftPermInvMat shiftPerm_inv)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at integralRect_zeroMat
  matNeg subst_matNeg matNeg_at integralRect_matNeg matNeg_congr_matEq
  matAdd subst_matAdd matAdd_at integralRect_matAdd matAdd_congr_matEq matAdd_comm
  matAdd_assoc matAdd_zero_left matAdd_zero_right matAdd_neg_cancel
  matEq_hcatMat matEq_vcatMat matEq_blockDiagMat matMul_zero_left matMul_zero_right
  matMul_vcat_left matMul_hcat_vcat matMul_blockDiag_vcat
  blockLowerTri subst_blockLowerTri blockUpperTri subst_blockUpperTri
  determinant_blockLowerTri determinant_blockUpperTri determinant_transpose
  transpose_zeroMat transpose_identityMat transpose_vcatMat transpose_hcatMat
  transpose_shiftPermMat shiftPerm_inv_left shiftPermMat_unimodular)
open RationalBlockPartitions (blocks dot subst_blocks subst_dot product_row block_rows interchange)
open RationalBlockRank (sylvester)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq
  matSub_zero_right matSub_zero_left matSub_self matAdd_sub_cancel
  matMul_sub_left matMul_sub_right transpose_matAdd transpose_matNeg transpose_matSub
  transpose_scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalLocalInversion (scaleMat subst_scaleMat wellFormedRect_scaleMat scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one integralRect_scaleMat
  determinant_scaleMat ratSmithL subst_ratSmithL ratSmithLinv subst_ratSmithLinv
  ratSmithInv subst_ratSmithInv ratSmithInv_mul_right ratSmithInv_mul_left
  rat_local_smith_unimodular_left)
open RationalLocalClearing (rowClearMat rowClearMat_integral rowClearMat_det_val rowClearMat_clears)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag
  rowBasisCoord subst_rowBasisCoord rowBasisSpan subst_rowBasisSpan rowBasis subst_rowBasis
  rowLatticeVal subst_rowLatticeVal hasFullColRank subst_hasFullColRank
  rowBasisCoord_integral rowBasisSpan_integral rowBasis_span_eq rowBasis_det_val
  fullColRank_of_witness rowLatticeVal_le_of_integral_comb rowLatticeVal_antitone)
open RationalLocalOptimalCarry (integralRect_transpose transpose_congr_matEq transpose_transpose
  transpose_matMul ratSmithInv_det_val)
open RationalLocalDefect (integralRect_subMat matEq_subMat matEq_vcat_subMat matEq_hcat_subMat
  matMul_subMat_rows matMul_subMat_cols matEq_identityMat_blockDiag
  matEq_subMat_vcat_top matEq_subMat_vcat_bot matEq_subMat_hcat_left matEq_subMat_hcat_right
  matEq_shiftPerm_vcat)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right
  scaleMat_add scaleMat_neg matInv_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private Arithmetic, `ZT`, and Submatrix Helpers -/

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u :=
  ZT.derive rfl

private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm

private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem ipra_zero_add (b : PTm n) : Γ ⊢[PRAAx] zero + b ≐ b :=
  zero_add b

private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a :=
  add_zero a

private theorem ipra_add_comm (a b : PTm n) : Γ ⊢[PRAAx] a + b ≐ b + a :=
  add_comm a b

private theorem ipra_add_assoc (a b c : PTm n) : Γ ⊢[PRAAx] (a + b) + c ≐ a + (b + c) :=
  add_assoc a b c

private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  LeanProofs.IPRA.le_add_right a b

private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  LeanProofs.IPRA.le_add_left a b

private theorem ipra_add_lt_add_left {a b c : PTm n} (h : Γ ⊢[PRAAx] lt b c) :
    Γ ⊢[PRAAx] lt (a + b) (a + c) :=
  le_congr (LeanProofs.IPRA.add_succ a b) (.eqRefl (a + c)) (add_le_add_left a h)

private theorem ipra_lt_of_add_lt_add_left {a b c : PTm n}
    (h : Γ ⊢[PRAAx] lt (c + a) (c + b)) : Γ ⊢[PRAAx] lt a b :=
  LeanProofs.IPRA.le_of_add_le_add_right
    (le_congr ((LeanProofs.IPRA.add_succ c a).eqSymm.eqTrans (add_comm c (succ a)))
      (add_comm c b) h)

private theorem ipra_add_monus_lt {p q j : PTm n} (hpj : Γ ⊢[PRAAx] le p j)
    (hj : Γ ⊢[PRAAx] lt j (p + q)) : Γ ⊢[PRAAx] lt (PTm.monus j p) q :=
  ipra_lt_of_add_lt_add_left (lt_congr (eq_add_of_le hpj) (.eqRefl (p + q)) hj)

private theorem ipra_lt_add_right {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt a (b + c) :=
  lt_of_lt_of_le h (ipra_le_add_right b c)

private theorem ipra_monus_congr {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] PTm.monus a b ≐ PTm.monus a' b' := by
  ipra_congr (PTm.monus (var 0) (var 1) : PTm 2) with [ha, hb]

private theorem ipra_monus_add_left (a b : PTm n) : Γ ⊢[PRAAx] PTm.monus (a + b) a ≐ b :=
  (ipra_monus_congr (add_comm a b) (.eqRefl a)).eqTrans (add_monus b a)

theorem subMat_congr {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr0 : Γ ⊢[PRAAx] r0 ≐ r0') (hc0 : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' := by
  ipra_congr (subMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hA, hr0, hc0, hM, hN]

theorem integralRect_dim_congr {p A M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p A M' N' := by
  refine integralRect_intro p A M' N' ?_
  let p₂ := Syn.shift (Syn.shift p); let A₂ := Syn.shift (Syn.shift A)
  let M₂ := Syn.shift (Syn.shift M); let M'₂ := Syn.shift (Syn.shift M')
  let N₂ := Syn.shift (Syn.shift N); let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N'₂ :: lt (var 1) M'₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] M₂ ≐ M'₂ := by
    simpa only [Δ, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] N₂ ≐ N'₂ := by
    simpa only [Δ, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hN.shift.shift.wk.wk
  have hA₂ : Δ ⊢[PRAAx] integralRect p₂ A₂ M₂ N₂ := by
    simpa only [Δ, p₂, A₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_integralRect, Syn.shift] using hA.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_congr (.eqRefl (var 1)) hM₂.eqSymm Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := lt_congr (.eqRefl (var 0)) hN₂.eqSymm Prf.hyp0
  exact integralRect_at hA₂ hi hj

theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N := by
  refine matEq_intro A B M N ?_
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have h₂ : Δ ⊢[PRAAx] Syn.shift (Syn.shift A) ≐ Syn.shift (Syn.shift B) := by
    simpa only [Δ, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq, Syn.shift] using
      h.shift.shift.wk.wk
  exact rationalEq_of_eq (cell_congr h₂ (.eqRefl (var 1)) (.eqRefl (var 0)))

theorem subMat_subMat (A r0 c0 M N r1 c1 m k : PTm n)
    (hm : Γ ⊢[PRAAx] le (r1 + m) M) (hn : Γ ⊢[PRAAx] le (c1 + k) N) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r0 c0 M N) r1 c1 m k)
      (subMat A (r0 + r1) (c0 + c1) m k) m k := by
  refine matEq_intro _ _ m k ?_
  let A₂ := Syn.shift (Syn.shift A)
  let r0₂ := Syn.shift (Syn.shift r0)
  let c0₂ := Syn.shift (Syn.shift c0)
  let M₂ := Syn.shift (Syn.shift M)
  let N₂ := Syn.shift (Syn.shift N)
  let r1₂ := Syn.shift (Syn.shift r1)
  let c1₂ := Syn.shift (Syn.shift c1)
  let m₂ := Syn.shift (Syn.shift m)
  let k₂ := Syn.shift (Syn.shift k)
  let Δ := lt (var 0) k₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r1₂ + m₂) M₂ := by
    simpa only [Δ, r1₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hn₂ : Δ ⊢[PRAAx] le (c1₂ + k₂) N₂ := by
    simpa only [Δ, c1₂, k₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hn.shift.shift.wk.wk
  have h1 : Δ ⊢[PRAAx] cell (subMat (subMat A₂ r0₂ c0₂ M₂ N₂) r1₂ c1₂ m₂ k₂) (var 1) (var 0) ≐
      cell (subMat A₂ r0₂ c0₂ M₂ N₂) (r1₂ + var 1) (c1₂ + var 0) :=
    subMat_at (subMat A₂ r0₂ c0₂ M₂ N₂) r1₂ c1₂ m₂ k₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have h2 : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ c0₂ M₂ N₂) (r1₂ + var 1) (c1₂ + var 0) ≐
      cell A₂ (r0₂ + (r1₂ + var 1)) (c0₂ + (c1₂ + var 0)) :=
    subMat_at A₂ r0₂ c0₂ M₂ N₂ (r1₂ + var 1) (c1₂ + var 0)
      (lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂)
      (lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp0) hn₂)
  have h3 : Δ ⊢[PRAAx] cell A₂ (r0₂ + (r1₂ + var 1)) (c0₂ + (c1₂ + var 0)) ≐
      cell A₂ ((r0₂ + r1₂) + var 1) ((c0₂ + c1₂) + var 0) :=
    cell_congr (.eqRefl A₂) (ipra_add_assoc r0₂ r1₂ (var 1)).eqSymm
      (ipra_add_assoc c0₂ c1₂ (var 0)).eqSymm
  have h4 : Δ ⊢[PRAAx] cell (subMat A₂ (r0₂ + r1₂) (c0₂ + c1₂) m₂ k₂) (var 1) (var 0) ≐
      cell A₂ ((r0₂ + r1₂) + var 1) ((c0₂ + c1₂) + var 0) :=
    subMat_at A₂ (r0₂ + r1₂) (c0₂ + c1₂) m₂ k₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  simpa only [Δ, A₂, r0₂, c0₂, M₂, N₂, r1₂, c1₂, m₂, k₂, Syn.shift, subst_subMat,
    PTm.subst_add] using rationalEq_of_eq ((h1.eqTrans h2).eqTrans (h3.eqTrans h4.eqSymm))

theorem matEq_subMat_identityMat (r M : PTm n) (hr : Γ ⊢[PRAAx] le r M) :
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
    subMat_at (identityMat M₂) zero zero r₂ r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0 |>.eqTrans
      (cell_congr (.eqRefl _) (ipra_zero_add (var 1)) (ipra_zero_add (var 0)))
  have hmid : Δ ⊢[PRAAx] cell (identityMat M₂) (var 1) (var 0) ≐
      cell (identityMat r₂) (var 1) (var 0) :=
    (identityMat_at M₂ (var 1) (var 0) hiM hjM).eqTrans
      (identityMat_at r₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm
  simpa only [Δ, r₂, M₂, Syn.shift, subst_subMat, subst_identityMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hsub.eqTrans hmid)

private theorem matEq_subMat_hcat_left_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 zero m u) (subMat A r0 zero m u) m u := by
  refine matEq_intro _ _ m u ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) u₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ zero m₂ u₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (var 0) :=
    (subMat_at (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ zero m₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (.eqRefl _) (ipra_zero_add (var 0)))
  have hMid : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (var 0) :=
    hcatMat_left A₂ B₂ M₂ u₂ c₂ (r0₂ + var 1) (var 0) hRowM Prf.hyp0
  have hR : Δ ⊢[PRAAx] cell (subMat A₂ r0₂ zero m₂ u₂) (var 1) (var 0) ≐
      cell A₂ (r0₂ + var 1) (var 0) :=
    (subMat_at A₂ r0₂ zero m₂ u₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl A₂) (.eqRefl _) (ipra_zero_add (var 0)))
  simpa only [Δ, A₂, B₂, r0₂, m₂, M₂, u₂, c₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using rationalEq_of_eq (hL.eqTrans (hMid.eqTrans hR.eqSymm))

private theorem matEq_subMat_hcat_right_gen (A B r0 m M u c : PTm n)
    (hm : Γ ⊢[PRAAx] le (r0 + m) M) :
    Γ ⊢[PRAAx] matEq (subMat (hcatMat A B M u c) r0 u m c) (subMat B r0 zero m c) m c := by
  refine matEq_intro _ _ m c ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let r0₂ := Syn.shift (Syn.shift r0)
  let m₂ := Syn.shift (Syn.shift m)
  let M₂ := Syn.shift (Syn.shift M)
  let u₂ := Syn.shift (Syn.shift u)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) c₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hm₂ : Δ ⊢[PRAAx] le (r0₂ + m₂) M₂ := by
    simpa only [Δ, r0₂, m₂, M₂, Fm.shift, List.map_map, Function.comp_apply, subst_le,
      PTm.subst_add, Syn.shift] using hm.shift.shift.wk.wk
  have hRowM : Δ ⊢[PRAAx] lt (r0₂ + var 1) M₂ :=
    lt_of_lt_of_le (ipra_add_lt_add_left Prf.hyp1) hm₂
  have hL : Δ ⊢[PRAAx] cell (subMat (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ u₂ m₂ c₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (u₂ + var 0) :=
    subMat_at (hcatMat A₂ B₂ M₂ u₂ c₂) r0₂ u₂ m₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hMid : Δ ⊢[PRAAx] cell (hcatMat A₂ B₂ M₂ u₂ c₂) (r0₂ + var 1) (u₂ + var 0) ≐
      cell B₂ (r0₂ + var 1) (PTm.monus (u₂ + var 0) u₂) :=
    hcatMat_right A₂ B₂ M₂ u₂ c₂ (r0₂ + var 1) (u₂ + var 0)
      hRowM (ipra_le_add_right u₂ (var 0)) (ipra_add_lt_add_left Prf.hyp0)
  have hMid' : Δ ⊢[PRAAx] cell B₂ (r0₂ + var 1) (PTm.monus (u₂ + var 0) u₂) ≐
      cell B₂ (r0₂ + var 1) (var 0) :=
    cell_congr (.eqRefl B₂) (.eqRefl _) (ipra_monus_add_left u₂ (var 0))
  have hR : Δ ⊢[PRAAx] cell (subMat B₂ r0₂ zero m₂ c₂) (var 1) (var 0) ≐
      cell B₂ (r0₂ + var 1) (var 0) :=
    (subMat_at B₂ r0₂ zero m₂ c₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl B₂) (.eqRefl _) (ipra_zero_add (var 0)))
  simpa only [Δ, A₂, B₂, r0₂, m₂, M₂, u₂, c₂, Syn.shift, subst_subMat, subst_hcatMat,
    ConciseIPRA.PTm.subst_zero] using
    rationalEq_of_eq (hL.eqTrans (hMid.eqTrans (hMid'.eqTrans hR.eqSymm)))

theorem det_val_mul_right {p A B m : PTm n}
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
  rw [e1, e2]

theorem det_val_split_mul {p A B C m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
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

/-! ## Section 0: Block Matrix Algebra, Jacobi Complementary Minors, and Hyperbolic Border Swap -/

/-- Rectangular matrix equality transfers across equal dimension terms. -/
theorem matEq_dim_congr {A B M M' N N' : PTm n}
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hAB : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq A B M' N' := by
  refine matEq_intro A B M' N' ?_
  let A₂ := Syn.shift (Syn.shift A)
  let B₂ := Syn.shift (Syn.shift B)
  let M₂ := Syn.shift (Syn.shift M)
  let M'₂ := Syn.shift (Syn.shift M')
  let N₂ := Syn.shift (Syn.shift N)
  let N'₂ := Syn.shift (Syn.shift N')
  let Δ := lt (var 0) N'₂ :: lt (var 1) M'₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hM₂ : Δ ⊢[PRAAx] M₂ ≐ M'₂ := by
    simpa only [Δ, M₂, M'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hM.shift.shift.wk.wk
  have hN₂ : Δ ⊢[PRAAx] N₂ ≐ N'₂ := by
    simpa only [Δ, N₂, N'₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
      Syn.shift] using hN.shift.shift.wk.wk
  have hAB₂ : Δ ⊢[PRAAx] matEq A₂ B₂ M₂ N₂ := by
    simpa only [Δ, A₂, B₂, M₂, N₂, Fm.shift, List.map_map, Function.comp_apply,
      subst_matEq, Syn.shift] using hAB.shift.shift.wk.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M₂ := lt_congr (.eqRefl (var 1)) hM₂.eqSymm Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) N₂ := lt_congr (.eqRefl (var 0)) hN₂.eqSymm Prf.hyp0
  exact matEq_at hAB₂ hi hj

/-- Square matrix left/right inverse commutativity (`A * B = I_m ⇒ B * A = I_m` and
both factors are nonsingular). -/
theorem matMul_eq_one_comm (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAB : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ nonzero (determinant B m) ⋏
      matEq (matMul B A m m m) (identityMat m) m m := by
  have hdetMul : Γ ⊢[PRAAx] rationalEq (multiply (determinant A m) (determinant B m)) scalarOne :=
    rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) A B m))
      (rationalEq_trans (determinant_congr_matEq _ (identityMat m) m hAB) (determinant_identityMat m))
  have hnzProd : Γ ⊢[PRAAx] nonzero (multiply (determinant A m) (determinant B m)) :=
    nonzero_of_rationalEq (value_one p hp).andE₁ hdetMul
  have hnzAB := (nonzero_multiply_iff (determinant A m) (determinant B m)).iffMp hnzProd
  let Ainv := ratSmithInv p A m
  have hAinvA := ratSmithInv_mul_left p A m hp hnzAB.andE₁
  have hBAinv : Γ ⊢[PRAAx] matEq B Ainv m m :=
    matEq_symm (matInv_unique A Ainv B m hAinvA hAB)
  have hBA : Γ ⊢[PRAAx] matEq (matMul B A m m m) (identityMat m) m m :=
    matEq_trans (matMul_congr_left A m m m hBAinv) hAinvA
  exact .andI hnzAB.andE₁ (.andI hnzAB.andE₂ hBA)

/-- Congruence of `blocks A B C D p q r s` in all four blocks. -/
theorem matEq_blocks {A A' B B' C C' D D' p q r s : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' p r) (hB : Γ ⊢[PRAAx] matEq B B' p s)
    (hC : Γ ⊢[PRAAx] matEq C C' q r) (hD : Γ ⊢[PRAAx] matEq D D' q s) :
    Γ ⊢[PRAAx] matEq (blocks A B C D p q r s) (blocks A' B' C' D' p q r s) (p + q) (r + s) :=
  matEq_vcatMat (matEq_hcatMat hA hB) (matEq_hcatMat hC hD)

/-- Congruence of `dot X Y A C m p q r` in all four matrix arguments. -/
theorem matEq_dot {X X' Y Y' A A' C C' m p q r : PTm n}
    (hX : Γ ⊢[PRAAx] matEq X X' m p) (hY : Γ ⊢[PRAAx] matEq Y Y' m q)
    (hA : Γ ⊢[PRAAx] matEq A A' p r) (hC : Γ ⊢[PRAAx] matEq C C' q r) :
    Γ ⊢[PRAAx] matEq (dot X Y A C m p q r) (dot X' Y' A' C' m p q r) m r :=
  matAdd_congr_matEq
    (matEq_trans (matMul_congr_left A m p r hX) (matMul_congr_right X' m p r hA))
    (matEq_trans (matMul_congr_left C m q r hY) (matMul_congr_right Y' m q r hC))

/-- Product of two `2 × 2` block matrices `blocks X Y Z W * blocks A B C D`. -/
theorem blocks_mul_blocks (X Y Z W A B C D p q r s u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blocks X Y Z W p q r s) (blocks A B C D r s u v) (p + q) (r + s) (u + v))
      (blocks (dot X Y A C p r s u) (dot X Y B D p r s v)
        (dot Z W A C q r s u) (dot Z W B D q r s v) p q u v)
      (p + q) (u + v) := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_vcat_left (hcatMat X Y p r s) (hcatMat Z W q r s)
    (blocks A B C D r s u v) p q (r + s) (u + v)
  have hTop := product_row (Γ := Γ) X Y A B C D p r s u v
  have hBot := product_row (Γ := Γ) Z W A B C D q r s u v
  exact matEq_trans h1 (matEq_vcatMat hTop hBot)

/-- Distributivity of `matAdd` over `hcatMat`. -/
theorem matAdd_hcatMat (A1 A2 B1 B2 M u c : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (hcatMat A1 A2 M u c) (hcatMat B1 B2 M u c) M (u + c))
      (hcatMat (matAdd A1 B1 M u) (matAdd A2 B2 M c) M u c) M (u + c) := by
  refine matEq_intro _ _ M (u + c) ?_
  let A1₂ := Syn.shift (Syn.shift A1); let A2₂ := Syn.shift (Syn.shift A2)
  let B1₂ := Syn.shift (Syn.shift B1); let B2₂ := Syn.shift (Syn.shift B2)
  let M₂ := Syn.shift (Syn.shift M); let u₂ := Syn.shift (Syn.shift u); let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) (u₂ + c₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hLsum : Δ ⊢[PRAAx]
      cell (matAdd (hcatMat A1₂ A2₂ M₂ u₂ c₂) (hcatMat B1₂ B2₂ M₂ u₂ c₂) M₂ (u₂ + c₂)) (var 1) (var 0) ≐
      add (cell (hcatMat A1₂ A2₂ M₂ u₂ c₂) (var 1) (var 0))
        (cell (hcatMat B1₂ B2₂ M₂ u₂ c₂) (var 1) (var 0)) :=
    matAdd_at (hcatMat A1₂ A2₂ M₂ u₂ c₂) (hcatMat B1₂ B2₂ M₂ u₂ c₂) M₂ (u₂ + c₂)
      (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have eq : Δ ⊢[PRAAx]
      cell (matAdd (hcatMat A1₂ A2₂ M₂ u₂ c₂) (hcatMat B1₂ B2₂ M₂ u₂ c₂) M₂ (u₂ + c₂)) (var 1) (var 0) ≐
      cell (hcatMat (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂) (var 1) (var 0) := by
    refine .orE (LeanProofs.IPRA.lt_or_le (var 0) u₂) ?_ ?_
    · let Δl := lt (var 0) u₂ :: Δ
      have hA : Δl ⊢[PRAAx] cell (hcatMat A1₂ A2₂ M₂ u₂ c₂) (var 1) (var 0) ≐ cell A1₂ (var 1) (var 0) :=
        hcatMat_left A1₂ A2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have hB : Δl ⊢[PRAAx] cell (hcatMat B1₂ B2₂ M₂ u₂ c₂) (var 1) (var 0) ≐ cell B1₂ (var 1) (var 0) :=
        hcatMat_left B1₂ B2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have hR1 : Δl ⊢[PRAAx]
          cell (hcatMat (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂) (var 1) (var 0) ≐
          cell (matAdd A1₂ B1₂ M₂ u₂) (var 1) (var 0) :=
        hcatMat_left (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂ (var 1) (var 0)
          Prf.hyp1.wk Prf.hyp0
      have hR2 : Δl ⊢[PRAAx] cell (matAdd A1₂ B1₂ M₂ u₂) (var 1) (var 0) ≐
          add (cell A1₂ (var 1) (var 0)) (cell B1₂ (var 1) (var 0)) :=
        matAdd_at A1₂ B1₂ M₂ u₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      exact hLsum.wk.eqTrans ((add_congr hA hB).eqTrans (hR1.eqTrans hR2).eqSymm)
    · let Δr := le u₂ (var 0) :: Δ
      have hjc : Δr ⊢[PRAAx] lt (PTm.monus (var 0) u₂) c₂ :=
        ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk
      have hA : Δr ⊢[PRAAx] cell (hcatMat A1₂ A2₂ M₂ u₂ c₂) (var 1) (var 0) ≐
          cell A2₂ (var 1) (PTm.monus (var 0) u₂) :=
        hcatMat_right A1₂ A2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hB : Δr ⊢[PRAAx] cell (hcatMat B1₂ B2₂ M₂ u₂ c₂) (var 1) (var 0) ≐
          cell B2₂ (var 1) (PTm.monus (var 0) u₂) :=
        hcatMat_right B1₂ B2₂ M₂ u₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hR1 : Δr ⊢[PRAAx]
          cell (hcatMat (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂) (var 1) (var 0) ≐
          cell (matAdd A2₂ B2₂ M₂ c₂) (var 1) (PTm.monus (var 0) u₂) :=
        hcatMat_right (matAdd A1₂ B1₂ M₂ u₂) (matAdd A2₂ B2₂ M₂ c₂) M₂ u₂ c₂ (var 1) (var 0)
          Prf.hyp1.wk Prf.hyp0 Prf.hyp0.wk
      have hR2 : Δr ⊢[PRAAx] cell (matAdd A2₂ B2₂ M₂ c₂) (var 1) (PTm.monus (var 0) u₂) ≐
          add (cell A2₂ (var 1) (PTm.monus (var 0) u₂)) (cell B2₂ (var 1) (PTm.monus (var 0) u₂)) :=
        matAdd_at A2₂ B2₂ M₂ c₂ (var 1) (PTm.monus (var 0) u₂) Prf.hyp1.wk hjc
      exact hLsum.wk.eqTrans ((add_congr hA hB).eqTrans (hR1.eqTrans hR2).eqSymm)
  simpa only [Δ, A1₂, A2₂, B1₂, B2₂, M₂, u₂, c₂, Syn.shift, subst_matAdd, subst_hcatMat,
    PTm.subst_add] using rationalEq_of_eq eq

/-- Distributivity of `matAdd` over `vcatMat`. -/
theorem matAdd_vcatMat (A1 A2 B1 B2 p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (vcatMat A1 A2 p q N) (vcatMat B1 B2 p q N) (p + q) N)
      (vcatMat (matAdd A1 B1 p N) (matAdd A2 B2 q N) p q N) (p + q) N := by
  have h1 : Γ ⊢[PRAAx] _ := transpose_matAdd (vcatMat A1 A2 p q N) (vcatMat B1 B2 p q N) (p + q) N
  have h2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (transpose_vcatMat A1 A2 p q N) (transpose_vcatMat B1 B2 p q N)
  have h3 : Γ ⊢[PRAAx] _ := matAdd_hcatMat (transpose A1 p N) (transpose A2 q N)
    (transpose B1 p N) (transpose B2 q N) N p q
  have h4 : Γ ⊢[PRAAx] _ := matEq_hcatMat (matEq_symm (transpose_matAdd A1 B1 p N))
    (matEq_symm (transpose_matAdd A2 B2 q N))
  have h5 : Γ ⊢[PRAAx] _ := matEq_symm (transpose_vcatMat (matAdd A1 B1 p N) (matAdd A2 B2 q N) p q N)
  have hT := matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matEq_trans h4 h5)))
  exact matEq_trans (matEq_symm (transpose_transpose _ (p + q) N))
    (matEq_trans (transpose_congr_matEq hT) (transpose_transpose _ (p + q) N))

/-- Distributivity of `matAdd` over `blocks`. -/
theorem blocks_add_blocks (A1 B1 C1 D1 A2 B2 C2 D2 p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (blocks A1 B1 C1 D1 p q r s) (blocks A2 B2 C2 D2 p q r s) (p + q) (r + s))
      (blocks (matAdd A1 A2 p r) (matAdd B1 B2 p s) (matAdd C1 C2 q r) (matAdd D1 D2 q s) p q r s)
      (p + q) (r + s) :=
  matEq_trans (matAdd_vcatMat _ _ _ _ p q (r + s))
    (matEq_vcatMat (matAdd_hcatMat A1 B1 A2 B2 p r s) (matAdd_hcatMat C1 D1 C2 D2 q r s))

/-- Multiplying a vertical stack by a horizontal stack yields a `2 × 2` block matrix. -/
theorem matMul_vcat_hcat_blocks (A B C D p q m r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat A B p q m) (hcatMat C D m r s) (p + q) m (r + s))
      (blocks (matMul A C p m r) (matMul A D p m s) (matMul B C q m r) (matMul B D q m s) p q r s)
      (p + q) (r + s) :=
  matEq_trans (matMul_vcat_left A B (hcatMat C D m r s) p q m (r + s))
    (matEq_vcatMat (matMul_hcat_right A C D p m r s) (matMul_hcat_right B C D q m r s))

/-- Partitioning any `(p + q) × (r + s)` matrix into its four `subMat` blocks. -/
theorem matEq_blocks_subMat (M p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq M
      (blocks (subMat M zero zero p r) (subMat M zero r p s)
        (subMat M p zero q r) (subMat M p r q s) p q r s)
      (p + q) (r + s) := by
  have hv := matEq_vcat_subMat (Γ := Γ) M p q (r + s)
  have ht := matEq_hcat_subMat (Γ := Γ) (subMat M zero zero p (r + s)) p r s
  have hb := matEq_hcat_subMat (Γ := Γ) (subMat M p zero q (r + s)) q r s
  have h11 : Γ ⊢[PRAAx] matEq (subMat (subMat M zero zero p (r + s)) zero zero p r)
      (subMat M zero zero p r) p r :=
    matEq_trans (subMat_subMat M zero zero p (r + s) zero zero p r
      (le_congr (ipra_zero_add p).eqSymm (.eqRefl p) (le_refl p))
      (le_congr (ipra_zero_add r).eqSymm (.eqRefl (r + s)) (ipra_le_add_right r s)))
      (matEq_of_eq (subMat_congr (.eqRefl M) (ipra_add_zero zero) (ipra_add_zero zero)
        (.eqRefl p) (.eqRefl r)))
  have h12 : Γ ⊢[PRAAx] matEq (subMat (subMat M zero zero p (r + s)) zero r p s)
      (subMat M zero r p s) p s :=
    matEq_trans (subMat_subMat M zero zero p (r + s) zero r p s
      (le_congr (ipra_zero_add p).eqSymm (.eqRefl p) (le_refl p)) (le_refl (r + s)))
      (matEq_of_eq (subMat_congr (.eqRefl M) (ipra_add_zero zero) (ipra_zero_add r)
        (.eqRefl p) (.eqRefl s)))
  have h21 : Γ ⊢[PRAAx] matEq (subMat (subMat M p zero q (r + s)) zero zero q r)
      (subMat M p zero q r) q r :=
    matEq_trans (subMat_subMat M p zero q (r + s) zero zero q r
      (le_congr (ipra_zero_add q).eqSymm (.eqRefl q) (le_refl q))
      (le_congr (ipra_zero_add r).eqSymm (.eqRefl (r + s)) (ipra_le_add_right r s)))
      (matEq_of_eq (subMat_congr (.eqRefl M) (ipra_add_zero p) (ipra_add_zero zero)
        (.eqRefl q) (.eqRefl r)))
  have h22 : Γ ⊢[PRAAx] matEq (subMat (subMat M p zero q (r + s)) zero r q s)
      (subMat M p r q s) q s :=
    matEq_trans (subMat_subMat M p zero q (r + s) zero r q s
      (le_congr (ipra_zero_add q).eqSymm (.eqRefl q) (le_refl q)) (le_refl (r + s)))
      (matEq_of_eq (subMat_congr (.eqRefl M) (ipra_add_zero p) (ipra_zero_add r)
        (.eqRefl q) (.eqRefl s)))
  exact matEq_trans hv (matEq_vcatMat (matEq_trans ht (matEq_hcatMat h11 h12))
    (matEq_trans hb (matEq_hcatMat h21 h22)))

/-- Transpose of a `2 × 2` block matrix. -/
theorem transpose_blocks (A B C D p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blocks A B C D p q r s) (p + q) (r + s))
      (blocks (transpose A p r) (transpose C q r) (transpose B p s) (transpose D q s) r s p q)
      (r + s) (p + q) :=
  matEq_trans (transpose_vcatMat _ _ p q (r + s))
    (matEq_trans (matEq_hcatMat (transpose_hcatMat A B p r s) (transpose_hcatMat C D q r s))
      (interchange (transpose A p r) (transpose C q r) (transpose B p s) (transpose D q s) r s p q))

/-- Valuation and nonzeroness of the determinant of `scaleMat s (identityMat m) m m`. -/
theorem val_determinant_scaleMat_id (p s m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzero s) :
    Γ ⊢[PRAAx] nonzero (determinant (scaleMat s (identityMat m) m m) m) ⋏
      ZT.eq (value p (determinant (scaleMat s (identityMat m) m m) m)) (ZT.ofNat m * value p s) := by
  have hDet : Γ ⊢[PRAAx] rationalEq (determinant (scaleMat s (identityMat m) m m) m) (power s m) :=
    rationalEq_trans (determinant_scaleMat s (identityMat m) m)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (power s m)) (determinant_identityMat m))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right (power s m)))
          (rationalEq_recode (power s m))))
  have hPow := value_power p s m hp hs
  have hc := congr_value p (determinant (scaleMat s (identityMat m) m m) m) (power s m) hp
    hPow.andE₁ hDet
  exact .andI hc.andE₁ (zt_eq_trans hc.andE₂ hPow.andE₂)

/-- **Jacobi complementary minor identity (top-left minor of `A⁻¹` vs bottom-right minor of `A`)**:
if `Ainv * A = I_{a + b}`, then `det(Ainv₁₁) * det(A) = det(A₂₂)`. -/
theorem jacobi_complementary_minor_top (A Ainv a b : PTm n)
    (hinv : Γ ⊢[PRAAx] matEq (matMul Ainv A (a + b) (a + b) (a + b)) (identityMat (a + b)) (a + b) (a + b)) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (subMat Ainv zero zero a a) a) (determinant A (a + b)))
      (determinant (subMat A a a b b) b) := by
  let Ainv11 := subMat Ainv zero zero a a
  let Ainv12 := subMat Ainv zero a a b
  let A21 := subMat A a zero b a
  let A22 := subMat A a a b b
  let U := blockUpperTri Ainv11 Ainv12 (identityMat b) a b
  let L := blockLowerTri (identityMat a) A21 A22 a b
  have hU_mul_A : Γ ⊢[PRAAx] matEq (matMul U A (a + b) (a + b) (a + b)) L (a + b) (a + b) := by
    have hUrow : Γ ⊢[PRAAx] matEq (hcatMat Ainv11 Ainv12 a a b) (subMat Ainv zero zero a (a + b)) a (a + b) :=
      matEq_symm (matEq_hcat_subMat (subMat Ainv zero zero a (a + b)) a a b |> fun h =>
        matEq_trans h (matEq_hcatMat
          (matEq_trans (subMat_subMat Ainv zero zero a (a + b) zero zero a a
              (le_congr (ipra_zero_add a).eqSymm (.eqRefl a) (le_refl a))
              (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b)))
            (matEq_of_eq (subMat_congr (.eqRefl Ainv) (ipra_add_zero zero)
              (ipra_add_zero zero) (.eqRefl a) (.eqRefl a))))
          (matEq_trans (subMat_subMat Ainv zero zero a (a + b) zero a a b
              (le_congr (ipra_zero_add a).eqSymm (.eqRefl a) (le_refl a)) (le_refl (a + b)))
            (matEq_of_eq (subMat_congr (.eqRefl Ainv) (ipra_add_zero zero)
              (ipra_zero_add a) (.eqRefl a) (.eqRefl b))))))
    have hTop : Γ ⊢[PRAAx] matEq (matMul (hcatMat Ainv11 Ainv12 a a b) A a (a + b) (a + b))
        (hcatMat (identityMat a) (zeroMat a b) a a b) a (a + b) := by
      have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left A a (a + b) (a + b) hUrow
      have p2 : Γ ⊢[PRAAx] _ := matMul_subMat_rows Ainv A zero a (a + b) (a + b) (a + b)
        (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b))
      have p3 : Γ ⊢[PRAAx] _ := matEq_subMat
        (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b))
        (le_congr (ipra_zero_add (a + b)).eqSymm (.eqRefl (a + b)) (le_refl (a + b)))
        hinv
      have hIdRows : Γ ⊢[PRAAx] matEq (subMat (identityMat (a + b)) zero zero a (a + b))
          (hcatMat (identityMat a) (zeroMat a b) a a b) a (a + b) := by
        have r1 : Γ ⊢[PRAAx] _ := matEq_subMat_vcat_top (hcatMat (identityMat a) (zeroMat a b) a a b)
          (hcatMat (zeroMat b a) (identityMat b) b a b) a b (a + b)
        have r2 : Γ ⊢[PRAAx] _ := matEq_subMat
          (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b))
          (le_congr (ipra_zero_add (a + b)).eqSymm (.eqRefl (a + b)) (le_refl (a + b)))
          (matEq_trans (matEq_identityMat_blockDiag a b) (block_rows (identityMat a) (identityMat b) a b))
        exact matEq_trans r2 r1
      exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 hIdRows))
    have hBot : Γ ⊢[PRAAx] matEq (matMul (hcatMat (zeroMat b a) (identityMat b) b a b) A b (a + b) (a + b))
        (hcatMat A21 A22 b a b) b (a + b) := by
      have hAsplit : Γ ⊢[PRAAx] matEq A (vcatMat (subMat A zero zero a (a + b))
          (hcatMat A21 A22 b a b) a b (a + b)) (a + b) (a + b) :=
        matEq_trans (matEq_vcat_subMat A a b (a + b))
          (matEq_vcatMat (matEq_refl _ a (a + b))
            (matEq_trans (matEq_hcat_subMat (subMat A a zero b (a + b)) b a b)
              (matEq_hcatMat
                (matEq_trans (subMat_subMat A a zero b (a + b) zero zero b a
                    (le_congr (ipra_zero_add b).eqSymm (.eqRefl b) (le_refl b))
                    (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b)))
                  (matEq_of_eq (subMat_congr (.eqRefl A) (ipra_add_zero a)
                    (ipra_add_zero zero) (.eqRefl b) (.eqRefl a))))
                (matEq_trans (subMat_subMat A a zero b (a + b) zero a b b
                    (le_congr (ipra_zero_add b).eqSymm (.eqRefl b) (le_refl b)) (le_refl (a + b)))
                  (matEq_of_eq (subMat_congr (.eqRefl A) (ipra_add_zero a)
                    (ipra_zero_add a) (.eqRefl b) (.eqRefl b)))))))
      exact matEq_trans (matMul_congr_right (hcatMat (zeroMat b a) (identityMat b) b a b) b (a + b) (a + b) hAsplit)
        (matEq_trans (matMul_hcat_vcat (zeroMat b a) (identityMat b) (subMat A zero zero a (a + b))
            (hcatMat A21 A22 b a b) b a b (a + b))
          (matEq_trans (matAdd_congr_matEq (matMul_zero_left b a (a + b) _) (matMul_id_left _ b (a + b)))
            (matAdd_zero_left _ b (a + b))))
    exact matEq_trans (matMul_vcat_left (hcatMat Ainv11 Ainv12 a a b)
        (hcatMat (zeroMat b a) (identityMat b) b a b) A a b (a + b) (a + b))
      (matEq_vcatMat hTop hBot)
  have hDetU : Γ ⊢[PRAAx] rationalEq (determinant U (a + b)) (determinant Ainv11 a) :=
    rationalEq_trans (determinant_blockUpperTri Ainv11 Ainv12 (identityMat b) a b)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (determinant Ainv11 a)) (determinant_identityMat b))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right (determinant Ainv11 a)))
          (rationalEq_recode (determinant Ainv11 a))))
  have hDetL : Γ ⊢[PRAAx] rationalEq (determinant L (a + b)) (determinant A22 b) :=
    rationalEq_trans (determinant_blockLowerTri (identityMat a) A21 A22 a b)
      (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat a) (rationalEq_refl (determinant A22 b)))
        (rationalEq_trans (rationalEq_of_eq ((multiply_commutative scalarOne (determinant A22 b)).eqTrans
            (multiply_one_right (determinant A22 b))))
          (rationalEq_recode (determinant A22 b))))
  have hProd : Γ ⊢[PRAAx] rationalEq (multiply (determinant U (a + b)) (determinant A (a + b)))
      (determinant L (a + b)) :=
    rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) U A (a + b)))
      (determinant_congr_matEq _ L (a + b) hU_mul_A)
  exact rationalEq_trans
    (rationalEq_multiply_congr (rationalEq_symm hDetU) (rationalEq_refl (determinant A (a + b))))
    (rationalEq_trans hProd hDetL)

/-- **Jacobi complementary minor identity (bottom-right minor of `A⁻¹` vs top-left minor of `A`)**:
if `Ainv * A = I_{a + b}`, then `det(Ainv₂₂) * det(A) = det(A₁₁)`. -/
theorem jacobi_complementary_minor_bot (A Ainv a b : PTm n)
    (hinv : Γ ⊢[PRAAx] matEq (matMul Ainv A (a + b) (a + b) (a + b)) (identityMat (a + b)) (a + b) (a + b)) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (subMat Ainv a a b b) b) (determinant A (a + b)))
      (determinant (subMat A zero zero a a) a) := by
  let Ainv21 := subMat Ainv a zero b a
  let Ainv22 := subMat Ainv a a b b
  let A11 := subMat A zero zero a a
  let A12 := subMat A zero a a b
  let L := blockLowerTri (identityMat a) Ainv21 Ainv22 a b
  let U := blockUpperTri A11 A12 (identityMat b) a b
  have hL_mul_A : Γ ⊢[PRAAx] matEq (matMul L A (a + b) (a + b) (a + b)) U (a + b) (a + b) := by
    have hLbot : Γ ⊢[PRAAx] matEq (hcatMat Ainv21 Ainv22 b a b) (subMat Ainv a zero b (a + b)) b (a + b) :=
      matEq_symm (matEq_hcat_subMat (subMat Ainv a zero b (a + b)) b a b |> fun h =>
        matEq_trans h (matEq_hcatMat
          (matEq_trans (subMat_subMat Ainv a zero b (a + b) zero zero b a
              (le_congr (ipra_zero_add b).eqSymm (.eqRefl b) (le_refl b))
              (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b)))
            (matEq_of_eq (subMat_congr (.eqRefl Ainv) (ipra_add_zero a)
              (ipra_add_zero zero) (.eqRefl b) (.eqRefl a))))
          (matEq_trans (subMat_subMat Ainv a zero b (a + b) zero a b b
              (le_congr (ipra_zero_add b).eqSymm (.eqRefl b) (le_refl b)) (le_refl (a + b)))
            (matEq_of_eq (subMat_congr (.eqRefl Ainv) (ipra_add_zero a)
              (ipra_zero_add a) (.eqRefl b) (.eqRefl b))))))
    have hTop : Γ ⊢[PRAAx] matEq (matMul (hcatMat (identityMat a) (zeroMat a b) a a b) A a (a + b) (a + b))
        (hcatMat A11 A12 a a b) a (a + b) := by
      have hAsplit : Γ ⊢[PRAAx] matEq A (vcatMat (hcatMat A11 A12 a a b)
          (subMat A a zero b (a + b)) a b (a + b)) (a + b) (a + b) :=
        matEq_trans (matEq_vcat_subMat A a b (a + b))
          (matEq_vcatMat
            (matEq_trans (matEq_hcat_subMat (subMat A zero zero a (a + b)) a a b)
              (matEq_hcatMat
                (matEq_trans (subMat_subMat A zero zero a (a + b) zero zero a a
                    (le_congr (ipra_zero_add a).eqSymm (.eqRefl a) (le_refl a))
                    (le_congr (ipra_zero_add a).eqSymm (.eqRefl (a + b)) (ipra_le_add_right a b)))
                  (matEq_of_eq (subMat_congr (.eqRefl A) (ipra_add_zero zero)
                    (ipra_add_zero zero) (.eqRefl a) (.eqRefl a))))
                (matEq_trans (subMat_subMat A zero zero a (a + b) zero a a b
                    (le_congr (ipra_zero_add a).eqSymm (.eqRefl a) (le_refl a)) (le_refl (a + b)))
                  (matEq_of_eq (subMat_congr (.eqRefl A) (ipra_add_zero zero)
                    (ipra_zero_add a) (.eqRefl a) (.eqRefl b))))))
            (matEq_refl _ b (a + b)))
      exact matEq_trans (matMul_congr_right (hcatMat (identityMat a) (zeroMat a b) a a b) a (a + b) (a + b) hAsplit)
        (matEq_trans (matMul_hcat_vcat (identityMat a) (zeroMat a b) (hcatMat A11 A12 a a b)
            (subMat A a zero b (a + b)) a a b (a + b))
          (matEq_trans (matAdd_congr_matEq (matMul_id_left _ a (a + b)) (matMul_zero_left a b (a + b) _))
            (matAdd_zero_right _ a (a + b))))
    have hBot : Γ ⊢[PRAAx] matEq (matMul (hcatMat Ainv21 Ainv22 b a b) A b (a + b) (a + b))
        (hcatMat (zeroMat b a) (identityMat b) b a b) b (a + b) := by
      have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left A b (a + b) (a + b) hLbot
      have p2 : Γ ⊢[PRAAx] _ := matMul_subMat_rows Ainv A a b (a + b) (a + b) (a + b) (le_refl (a + b))
      have p3 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (a + b))
        (le_congr (ipra_zero_add (a + b)).eqSymm (.eqRefl (a + b)) (le_refl (a + b))) hinv
      have hIdRows : Γ ⊢[PRAAx] matEq (subMat (identityMat (a + b)) a zero b (a + b))
          (hcatMat (zeroMat b a) (identityMat b) b a b) b (a + b) := by
        have r1 : Γ ⊢[PRAAx] _ := matEq_subMat_vcat_bot (hcatMat (identityMat a) (zeroMat a b) a a b)
          (hcatMat (zeroMat b a) (identityMat b) b a b) a b (a + b)
        have r2 : Γ ⊢[PRAAx] _ := matEq_subMat (le_refl (a + b))
          (le_congr (ipra_zero_add (a + b)).eqSymm (.eqRefl (a + b)) (le_refl (a + b)))
          (matEq_trans (matEq_identityMat_blockDiag a b) (block_rows (identityMat a) (identityMat b) a b))
        exact matEq_trans r2 r1
      exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 hIdRows))
    exact matEq_trans (matMul_vcat_left (hcatMat (identityMat a) (zeroMat a b) a a b)
        (hcatMat Ainv21 Ainv22 b a b) A a b (a + b) (a + b))
      (matEq_vcatMat hTop hBot)
  have hDetL : Γ ⊢[PRAAx] rationalEq (determinant L (a + b)) (determinant Ainv22 b) :=
    rationalEq_trans (determinant_blockLowerTri (identityMat a) Ainv21 Ainv22 a b)
      (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat a) (rationalEq_refl (determinant Ainv22 b)))
        (rationalEq_trans (rationalEq_of_eq ((multiply_commutative scalarOne (determinant Ainv22 b)).eqTrans
            (multiply_one_right (determinant Ainv22 b))))
          (rationalEq_recode (determinant Ainv22 b))))
  have hDetU : Γ ⊢[PRAAx] rationalEq (determinant U (a + b)) (determinant A11 a) :=
    rationalEq_trans (determinant_blockUpperTri A11 A12 (identityMat b) a b)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl (determinant A11 a)) (determinant_identityMat b))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right (determinant A11 a)))
          (rationalEq_recode (determinant A11 a))))
  have hProd : Γ ⊢[PRAAx] rationalEq (multiply (determinant L (a + b)) (determinant A (a + b)))
      (determinant U (a + b)) :=
    rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) L A (a + b)))
      (determinant_congr_matEq _ U (a + b) hL_mul_A)
  exact rationalEq_trans
    (rationalEq_multiply_congr (rationalEq_symm hDetL) (rationalEq_refl (determinant A (a + b))))
    (rationalEq_trans hProd hDetU)

/-- Associativity of horizontal block concatenation. -/
theorem hcatMat_assoc (A B C M a b c : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (hcatMat A B M a b) C M (a + b) c)
      (hcatMat A (hcatMat B C M b c) M a (b + c)) M ((a + b) + c) := by
  refine matEq_intro _ _ M ((a + b) + c) ?_
  let A₂ := Syn.shift (Syn.shift A); let B₂ := Syn.shift (Syn.shift B); let C₂ := Syn.shift (Syn.shift C)
  let M₂ := Syn.shift (Syn.shift M); let a₂ := Syn.shift (Syn.shift a)
  let b₂ := Syn.shift (Syn.shift b); let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) ((a₂ + b₂) + c₂) :: lt (var 1) M₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hjTot : Δ ⊢[PRAAx] lt (var 0) (a₂ + (b₂ + c₂)) :=
    lt_congr (.eqRefl (var 0)) (ipra_add_assoc a₂ b₂ c₂) Prf.hyp0
  have eq : Δ ⊢[PRAAx] cell (hcatMat (hcatMat A₂ B₂ M₂ a₂ b₂) C₂ M₂ (a₂ + b₂) c₂) (var 1) (var 0) ≐
      cell (hcatMat A₂ (hcatMat B₂ C₂ M₂ b₂ c₂) M₂ a₂ (b₂ + c₂)) (var 1) (var 0) := by
    refine .orE (LeanProofs.IPRA.lt_or_le (var 0) a₂) ?_ ?_
    · let Δ1 := lt (var 0) a₂ :: Δ
      have hL1 : Δ1 ⊢[PRAAx] _ := hcatMat_left (hcatMat A₂ B₂ M₂ a₂ b₂) C₂ M₂ (a₂ + b₂) c₂
        (var 1) (var 0) Prf.hyp1.wk (ipra_lt_add_right b₂ Prf.hyp0)
      have hL2 : Δ1 ⊢[PRAAx] _ := hcatMat_left A₂ B₂ M₂ a₂ b₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      have hR : Δ1 ⊢[PRAAx] _ := hcatMat_left A₂ (hcatMat B₂ C₂ M₂ b₂ c₂) M₂ a₂ (b₂ + c₂)
        (var 1) (var 0) Prf.hyp1.wk Prf.hyp0
      exact (hL1.eqTrans hL2).eqTrans hR.eqSymm
    · refine .orE (LeanProofs.IPRA.lt_or_le (var 0) (a₂ + b₂)) ?_ ?_
      · let Δ2 := lt (var 0) (a₂ + b₂) :: le a₂ (var 0) :: Δ
        have hmb : Δ2 ⊢[PRAAx] lt (PTm.monus (var 0) a₂) b₂ :=
          ipra_add_monus_lt Prf.hyp0.wk Prf.hyp0
        have hL1 : Δ2 ⊢[PRAAx] _ := hcatMat_left (hcatMat A₂ B₂ M₂ a₂ b₂) C₂ M₂ (a₂ + b₂) c₂
          (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0
        have hL2 : Δ2 ⊢[PRAAx] _ := hcatMat_right A₂ B₂ M₂ a₂ b₂ (var 1) (var 0)
          Prf.hyp1.wk.wk Prf.hyp0.wk Prf.hyp0
        have hR1 : Δ2 ⊢[PRAAx] _ := hcatMat_right A₂ (hcatMat B₂ C₂ M₂ b₂ c₂) M₂ a₂ (b₂ + c₂)
          (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk hjTot.wk.wk
        have hR2 : Δ2 ⊢[PRAAx] _ := hcatMat_left B₂ C₂ M₂ b₂ c₂ (var 1) (PTm.monus (var 0) a₂)
          Prf.hyp1.wk.wk hmb
        exact (hL1.eqTrans hL2).eqTrans (hR1.eqTrans hR2).eqSymm
      · let Δ3 := le (a₂ + b₂) (var 0) :: le a₂ (var 0) :: Δ
        let d : PTm (n + 2) := PTm.monus (var 0) (a₂ + b₂)
        have hd : Δ3 ⊢[PRAAx] lt d c₂ := ipra_add_monus_lt Prf.hyp0 Prf.hyp0.wk.wk
        have hjEq : Δ3 ⊢[PRAAx] var 0 ≐ a₂ + (b₂ + d) :=
          (eq_add_of_le (Prf.hyp0 : Δ3 ⊢[PRAAx] le (a₂ + b₂) (var 0))).eqTrans (ipra_add_assoc a₂ b₂ d)
        have hja : Δ3 ⊢[PRAAx] PTm.monus (var 0) a₂ ≐ b₂ + d :=
          monus_of_eq hjEq
        have hbja : Δ3 ⊢[PRAAx] le b₂ (PTm.monus (var 0) a₂) :=
          le_of_eq_add hja
        have hjabc : Δ3 ⊢[PRAAx] lt (PTm.monus (var 0) a₂) (b₂ + c₂) :=
          lt_congr hja.eqSymm (.eqRefl _) (ipra_add_lt_add_left hd)
        have hmonEq : Δ3 ⊢[PRAAx] PTm.monus (PTm.monus (var 0) a₂) b₂ ≐ d :=
          monus_of_eq hja
        have hL : Δ3 ⊢[PRAAx] _ := hcatMat_right (hcatMat A₂ B₂ M₂ a₂ b₂) C₂ M₂ (a₂ + b₂) c₂
          (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0 Prf.hyp0.wk.wk
        have hR1 : Δ3 ⊢[PRAAx] _ := hcatMat_right A₂ (hcatMat B₂ C₂ M₂ b₂ c₂) M₂ a₂ (b₂ + c₂)
          (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk hjTot.wk.wk
        have hR2 : Δ3 ⊢[PRAAx] _ := hcatMat_right B₂ C₂ M₂ b₂ c₂ (var 1) (PTm.monus (var 0) a₂)
          Prf.hyp1.wk.wk hbja hjabc
        have hR3 : Δ3 ⊢[PRAAx] cell C₂ (var 1) (PTm.monus (PTm.monus (var 0) a₂) b₂) ≐ cell C₂ (var 1) d :=
          cell_congr (.eqRefl C₂) (.eqRefl (var 1)) hmonEq
        exact hL.eqTrans (hR1.eqTrans (hR2.eqTrans hR3)).eqSymm
  simpa only [Δ, A₂, B₂, C₂, M₂, a₂, b₂, c₂, Syn.shift, subst_hcatMat, PTm.subst_add] using
    rationalEq_of_eq eq

/-- Associativity of vertical block concatenation. -/
theorem vcatMat_assoc (A B C a b c N : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (vcatMat A B a b N) C (a + b) c N)
      (vcatMat A (vcatMat B C b c N) a (b + c) N) ((a + b) + c) N := by
  have h1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_vcatMat (vcatMat A B a b N) C (a + b) c N)
    (matEq_hcatMat (transpose_vcatMat A B a b N) (matEq_refl (transpose C c N) N c))
  have h2 : Γ ⊢[PRAAx] _ := hcatMat_assoc (transpose A a N) (transpose B b N) (transpose C c N) N a b c
  have h3 : Γ ⊢[PRAAx] _ := matEq_symm (matEq_trans (transpose_vcatMat A (vcatMat B C b c N) a (b + c) N)
    (matEq_hcatMat (matEq_refl (transpose A a N) N a) (transpose_vcatMat B C b c N)))
  have hRdim : Γ ⊢[PRAAx] matEq
      (transpose (vcatMat A (vcatMat B C b c N) a (b + c) N) (a + (b + c)) N)
      (transpose (vcatMat A (vcatMat B C b c N) a (b + c) N) ((a + b) + c) N) N ((a + b) + c) :=
    matEq_of_eq (by
      ipra_congr (transpose (var 0) (var 1) (var 2) : PTm 3) with
        [.eqRefl (vcatMat A (vcatMat B C b c N) a (b + c) N), (ipra_add_assoc a b c).eqSymm, .eqRefl N])
  have hT := matEq_trans h1 (matEq_trans h2
    (matEq_trans (matEq_dim_congr (.eqRefl N) (ipra_add_assoc a b c).eqSymm h3) hRdim))
  exact matEq_trans (matEq_symm (transpose_transpose (vcatMat (vcatMat A B a b N) C (a + b) c N) ((a + b) + c) N))
    (matEq_trans (transpose_congr_matEq hT) (transpose_transpose (vcatMat A (vcatMat B C b c N) a (b + c) N) ((a + b) + c) N))

/-- Vertical stacking of zero matrices equals a zero matrix. -/
theorem vcatMat_zeroMat (p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (zeroMat p N) (zeroMat q N) p q N) (zeroMat (p + q) N) (p + q) N := by
  refine matEq_intro _ _ (p + q) N ?_
  let p₂ := Syn.shift (Syn.shift p); let q₂ := Syn.shift (Syn.shift q); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) (p₂ + q₂) :: Γ.map (Fm.shift ∘ Fm.shift)
  have hR : Δ ⊢[PRAAx] cell (zeroMat (p₂ + q₂) N₂) (var 1) (var 0) ≐ scalarZero :=
    zeroMat_at (p₂ + q₂) N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hL : Δ ⊢[PRAAx] cell (vcatMat (zeroMat p₂ N₂) (zeroMat q₂ N₂) p₂ q₂ N₂) (var 1) (var 0) ≐ scalarZero := by
    refine .orE (LeanProofs.IPRA.lt_or_le (var 1) p₂) ?_ ?_
    · exact (vcatMat_top _ _ p₂ q₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp0.wk).eqTrans
        (zeroMat_at p₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp0.wk)
    · exact (vcatMat_bot _ _ p₂ q₂ N₂ (var 1) (var 0) Prf.hyp0 Prf.hyp1.wk Prf.hyp0.wk).eqTrans
        (zeroMat_at q₂ N₂ (PTm.monus (var 1) p₂) (var 0) (ipra_add_monus_lt Prf.hyp0 Prf.hyp1.wk) Prf.hyp0.wk)
  simpa only [Δ, p₂, q₂, N₂, Syn.shift, subst_vcatMat, subst_zeroMat, PTm.subst_add] using
    rationalEq_of_eq (hL.eqTrans hR.eqSymm)

/-- Horizontal concatenation of zero matrices equals a zero matrix. -/
theorem hcatMat_zeroMat (M p q : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (zeroMat M p) (zeroMat M q) M p q) (zeroMat M (p + q)) M (p + q) := by
  have h1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_hcatMat (zeroMat M p) (zeroMat M q) M p q)
    (matEq_vcatMat (transpose_zeroMat M p) (transpose_zeroMat M q))
  have h2 : Γ ⊢[PRAAx] _ := matEq_trans h1 (matEq_trans (vcatMat_zeroMat p q M) (matEq_symm (transpose_zeroMat M (p + q))))
  exact matEq_trans (matEq_symm (transpose_transpose _ M (p + q)))
    (matEq_trans (transpose_congr_matEq h2) (transpose_transpose _ M (p + q)))

/-- Block-diagonal assembly of zero matrices equals a zero matrix. -/
theorem blockDiagMat_zeroMat (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (zeroMat p p) (zeroMat q q) p q) (zeroMat (p + q) (p + q)) (p + q) (p + q) :=
  matEq_trans (block_rows (zeroMat p p) (zeroMat q q) p q)
    (matEq_trans (matEq_vcatMat (hcatMat_zeroMat p p q) (hcatMat_zeroMat q p q))
      (vcatMat_zeroMat p q (p + q)))

/-- Block-diagonal associativity under explicit index sums `(a + b) + c ≐ a + (b + c)`. -/
theorem blockDiagMat_assoc (A B C a b c : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (blockDiagMat A B a b) C (a + b) c)
      (blockDiagMat A (blockDiagMat B C b c) a (b + c)) ((a + b) + c) ((a + b) + c) := by
  have hL : Γ ⊢[PRAAx] matEq (blockDiagMat (blockDiagMat A B a b) C (a + b) c)
      (blocks (blocks A (zeroMat a b) (zeroMat b a) B a b a b) (zeroMat (a + b) c)
        (zeroMat c (a + b)) C (a + b) c (a + b) c) ((a + b) + c) ((a + b) + c) :=
    matEq_trans (block_rows (blockDiagMat A B a b) C (a + b) c)
      (matEq_vcatMat (matEq_hcatMat (block_rows A B a b) (matEq_refl _ (a + b) c))
        (matEq_hcatMat (matEq_refl _ c (a + b)) (matEq_refl C c c)))
  have hR : Γ ⊢[PRAAx] matEq (blockDiagMat A (blockDiagMat B C b c) a (b + c))
      (blocks A (zeroMat a (b + c)) (zeroMat (b + c) a)
        (blocks B (zeroMat b c) (zeroMat c b) C b c b c) a (b + c) a (b + c))
      ((a + b) + c) ((a + b) + c) :=
    matEq_dim_congr (ipra_add_assoc a b c).eqSymm (ipra_add_assoc a b c).eqSymm
      (matEq_trans (block_rows A (blockDiagMat B C b c) a (b + c))
        (matEq_vcatMat (matEq_hcatMat (matEq_refl A a a) (matEq_refl _ a (b + c)))
          (matEq_hcatMat (matEq_refl _ (b + c) a) (block_rows B C b c))))
  have hTopL : Γ ⊢[PRAAx] matEq
      (hcatMat (hcatMat A (zeroMat a b) a a b) (zeroMat a c) a (a + b) c)
      (hcatMat A (zeroMat a (b + c)) a a (b + c)) a ((a + b) + c) :=
    matEq_trans (hcatMat_assoc A (zeroMat a b) (zeroMat a c) a a b c)
      (matEq_dim_congr (.eqRefl a) (ipra_add_assoc a b c).eqSymm
        (matEq_hcatMat (matEq_refl A a a) (hcatMat_zeroMat a b c)))
  have hTopR : Γ ⊢[PRAAx] matEq
      (hcatMat (hcatMat (zeroMat b a) B b a b) (zeroMat b c) b (a + b) c)
      (hcatMat (zeroMat b a) (hcatMat B (zeroMat b c) b b c) b a (b + c)) b ((a + b) + c) :=
    hcatMat_assoc (zeroMat b a) B (zeroMat b c) b a b c
  have hBotSplit : Γ ⊢[PRAAx] matEq (zeroMat c (a + b))
      (hcatMat (zeroMat c a) (zeroMat c b) c a b) c (a + b) :=
    matEq_symm (hcatMat_zeroMat c a b)
  have hTop : Γ ⊢[PRAAx] matEq
      (hcatMat (blocks A (zeroMat a b) (zeroMat b a) B a b a b) (zeroMat (a + b) c) (a + b) (a + b) c)
      (vcatMat (hcatMat A (zeroMat a (b + c)) a a (b + c))
        (hcatMat (zeroMat b a) (hcatMat B (zeroMat b c) b b c) b a (b + c)) a b ((a + b) + c))
      (a + b) ((a + b) + c) :=
    matEq_trans (matEq_hcatMat (matEq_refl _ (a + b) (a + b)) (matEq_symm (vcatMat_zeroMat a b c)))
      (matEq_trans (interchange (hcatMat A (zeroMat a b) a a b) (zeroMat a c)
          (hcatMat (zeroMat b a) B b a b) (zeroMat b c) a b (a + b) c)
        (matEq_vcatMat hTopL hTopR))
  have hBot : Γ ⊢[PRAAx] matEq (hcatMat (zeroMat c (a + b)) C c (a + b) c)
      (hcatMat (zeroMat c a) (hcatMat (zeroMat c b) C c b c) c a (b + c)) c ((a + b) + c) :=
    matEq_trans (matEq_hcatMat hBotSplit (matEq_refl C c c))
      (hcatMat_assoc (zeroMat c a) (zeroMat c b) C c a b c)
  have hMid : Γ ⊢[PRAAx] matEq
      (blocks (blocks A (zeroMat a b) (zeroMat b a) B a b a b) (zeroMat (a + b) c)
        (zeroMat c (a + b)) C (a + b) c (a + b) c)
      (blocks A (zeroMat a (b + c)) (zeroMat (b + c) a)
        (blocks B (zeroMat b c) (zeroMat c b) C b c b c) a (b + c) a (b + c))
      ((a + b) + c) ((a + b) + c) := by
    have hv := matEq_vcatMat hTop hBot
    let Rb := hcatMat (zeroMat b a) (hcatMat B (zeroMat b c) b b c) b a (b + c)
    let Rc := hcatMat (zeroMat c a) (hcatMat (zeroMat c b) C c b c) c a (b + c)
    have hAssocV : Γ ⊢[PRAAx] _ := vcatMat_assoc (hcatMat A (zeroMat a (b + c)) a a (b + c))
      Rb Rc a b c ((a + b) + c)
    have hSubBot0 : Γ ⊢[PRAAx] matEq (vcatMat Rb Rc b c ((a + b) + c)) (vcatMat Rb Rc b c (a + (b + c)))
        (b + c) (a + (b + c)) :=
      matEq_of_eq (by
        ipra_congr (vcatMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
          [.eqRefl Rb, .eqRefl Rc, .eqRefl b, .eqRefl c, ipra_add_assoc a b c])
    have hSubBot1 : Γ ⊢[PRAAx] _ := matEq_symm (interchange (zeroMat b a) (hcatMat B (zeroMat b c) b b c)
      (zeroMat c a) (hcatMat (zeroMat c b) C c b c) b c a (b + c))
    have hSubBot2 : Γ ⊢[PRAAx] _ := matEq_hcatMat (vcatMat_zeroMat (Γ := Γ) b c a)
      (matEq_refl (blocks B (zeroMat b c) (zeroMat c b) C b c b c) (b + c) (b + c))
    have hSubBot' : Γ ⊢[PRAAx] matEq (vcatMat Rb Rc b c ((a + b) + c))
        (hcatMat (zeroMat (b + c) a) (blocks B (zeroMat b c) (zeroMat c b) C b c b c) (b + c) a (b + c))
        (b + c) ((a + b) + c) :=
      matEq_dim_congr (.eqRefl (b + c)) (ipra_add_assoc a b c).eqSymm
        (matEq_trans hSubBot0 (matEq_trans hSubBot1 hSubBot2))
    have hMidOuter : Γ ⊢[PRAAx] matEq
        (vcatMat (hcatMat A (zeroMat a (b + c)) a a (b + c))
          (hcatMat (zeroMat (b + c) a) (blocks B (zeroMat b c) (zeroMat c b) C b c b c) (b + c) a (b + c))
          a (b + c) ((a + b) + c))
        (vcatMat (hcatMat A (zeroMat a (b + c)) a a (b + c))
          (hcatMat (zeroMat (b + c) a) (blocks B (zeroMat b c) (zeroMat c b) C b c b c) (b + c) a (b + c))
          a (b + c) (a + (b + c)))
        ((a + b) + c) ((a + b) + c) :=
      matEq_of_eq (by
        ipra_congr (vcatMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
          [.eqRefl (hcatMat A (zeroMat a (b + c)) a a (b + c)),
           .eqRefl (hcatMat (zeroMat (b + c) a) (blocks B (zeroMat b c) (zeroMat c b) C b c b c) (b + c) a (b + c)),
           .eqRefl a, .eqRefl (b + c), ipra_add_assoc a b c])
    have hMid' := matEq_trans hv (matEq_trans hAssocV (matEq_trans
      (matEq_dim_congr (ipra_add_assoc a b c).eqSymm (.eqRefl ((a + b) + c))
        (matEq_vcatMat (matEq_refl (hcatMat A (zeroMat a (b + c)) a a (b + c)) a ((a + b) + c)) hSubBot'))
      hMidOuter))
    dsimp only [blocks]
    exact hMid'
  exact matEq_trans hL (matEq_trans hMid (matEq_symm hR))

/-- Self-dual hyperbolic border matrix of dimension `r + (r + k)`:
`[[0, I_r, 0], [I_r, H, Y], [0, Z, G]]`. -/
def hypBorderMat (H Y Z G r k : PTm n) : PTm n :=
  blocks (zeroMat r r) (hcatMat (identityMat r) (zeroMat r k) r r k)
    (vcatMat (identityMat r) (zeroMat k r) r k r) (blocks H Y Z G r k r k) r (r + k) r (r + k)

ipra_subst hypBorderMat [subst_blocks, subst_zeroMat, subst_hcatMat, subst_vcatMat,
  subst_identityMat, PTm.subst_add]

/-- Swapping the two hyperbolic blocks turns `hypBorderMat H Y Z G r k` into a block
upper-triangular matrix with diagonal blocks `I_r` and `[[I_r, 0], [Z, G]]`, so its determinant
equals `det (shiftPermMat r r) (r + r) * det G` (with `(det (shiftPermMat r r))^2 = 1`). -/
theorem det_swapped_hyperbolic_border (H Y Z G r k : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r))
        (determinant (hypBorderMat H Y Z G r k) (r + (r + k))))
      (determinant G k) ⋏
    rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r)) (determinant (shiftPermMat r r) (r + r)))
      scalarOne := by
  let N := r + (r + k)
  let N' := (r + r) + k
  let M := hypBorderMat H Y Z G r k
  let R0 := hcatMat (zeroMat r r) (hcatMat (identityMat r) (zeroMat r k) r r k) r r (r + k)
  let R1 := hcatMat (identityMat r) (hcatMat H Y r r k) r r (r + k)
  let R2 := hcatMat (zeroMat k r) (hcatMat Z G k r k) k r (r + k)
  have hM_rows : Γ ⊢[PRAAx] matEq M (vcatMat (vcatMat R0 R1 r r N) R2 (r + r) k N') N' N' := by
    have hBot : Γ ⊢[PRAAx] matEq (hcatMat (vcatMat (identityMat r) (zeroMat k r) r k r)
        (blocks H Y Z G r k r k) (r + k) r (r + k)) (vcatMat R1 R2 r k N) (r + k) N :=
      interchange (identityMat r) (hcatMat H Y r r k) (zeroMat k r) (hcatMat Z G k r k) r k r (r + k)
    have hM1 : Γ ⊢[PRAAx] matEq M (vcatMat R0 (vcatMat R1 R2 r k N) r (r + k) N) N N :=
      matEq_vcatMat (matEq_refl R0 r N) hBot
    have hInnerCol : Γ ⊢[PRAAx] matEq (vcatMat (vcatMat R0 R1 r r N) R2 (r + r) k N)
        (vcatMat (vcatMat R0 R1 r r N) R2 (r + r) k N') N' N' :=
      matEq_of_eq (by
        ipra_congr (vcatMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
          [.eqRefl (vcatMat R0 R1 r r N), .eqRefl R2, .eqRefl (r + r), .eqRefl k,
           (ipra_add_assoc r r k).eqSymm])
    exact matEq_trans (matEq_dim_congr (ipra_add_assoc r r k).eqSymm (ipra_add_assoc r r k).eqSymm hM1)
      (matEq_trans (matEq_dim_congr (.eqRefl N') (ipra_add_assoc r r k).eqSymm
          (matEq_symm (vcatMat_assoc R0 R1 R2 r r k N)))
        hInnerCol)
  let P := blockDiagMat (shiftPermMat r r) (identityMat k) (r + r) k
  have hP_mul_M : Γ ⊢[PRAAx] matEq (matMul P M N' N' N')
      (blockUpperTri (identityMat r) (hcatMat H Y r r k) (blockLowerTri (identityMat r) Z G r k) r (r + k))
      N N := by
    have hPM1 : Γ ⊢[PRAAx] matEq (matMul P M N' N' N')
        (matMul P (vcatMat (vcatMat R0 R1 r r N) R2 (r + r) k N') N' N' N') N' N' :=
      matMul_congr_right P N' N' N' hM_rows
    have hPM2 : Γ ⊢[PRAAx] matEq
        (matMul P (vcatMat (vcatMat R0 R1 r r N) R2 (r + r) k N') N' N' N')
        (vcatMat (matMul (shiftPermMat r r) (vcatMat R0 R1 r r N) (r + r) (r + r) N')
          (matMul (identityMat k) R2 k k N') (r + r) k N') N' N' :=
      matMul_blockDiag_vcat (shiftPermMat r r) (identityMat k) (vcatMat R0 R1 r r N) R2 (r + r) k N'
    have hSwap : Γ ⊢[PRAAx] matEq (matMul (shiftPermMat r r) (vcatMat R0 R1 r r N) (r + r) (r + r) N')
        (vcatMat R1 R0 r r N) (r + r) N' :=
      matEq_trans (matEq_of_eq (matMul_congr (.eqRefl (shiftPermMat r r)) (.eqRefl (vcatMat R0 R1 r r N))
          (.eqRefl (r + r)) (.eqRefl (r + r)) (ipra_add_assoc r r k)))
        (matEq_dim_congr (.eqRefl (r + r)) (ipra_add_assoc r r k).eqSymm (matEq_shiftPerm_vcat R0 R1 r r N))
    have hIdR2 : Γ ⊢[PRAAx] matEq (matMul (identityMat k) R2 k k N') R2 k N' :=
      matMul_id_left R2 k N'
    have hOuterCol : Γ ⊢[PRAAx] matEq (vcatMat (vcatMat R1 R0 r r N) R2 (r + r) k N')
        (vcatMat (vcatMat R1 R0 r r N) R2 (r + r) k N) N' N' :=
      matEq_of_eq (by
        ipra_congr (vcatMat (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
          [.eqRefl (vcatMat R1 R0 r r N), .eqRefl R2, .eqRefl (r + r), .eqRefl k,
           ipra_add_assoc r r k])
    have hPM3 : Γ ⊢[PRAAx] matEq (matMul P M N' N' N')
        (vcatMat (vcatMat R1 R0 r r N) R2 (r + r) k N) N N :=
      matEq_dim_congr (ipra_add_assoc r r k) (ipra_add_assoc r r k)
        (matEq_trans hPM1 (matEq_trans hPM2 (matEq_trans (matEq_vcatMat hSwap hIdR2) hOuterCol)))
    have hReassoc : Γ ⊢[PRAAx] matEq (vcatMat (vcatMat R1 R0 r r N) R2 (r + r) k N)
        (vcatMat R1 (vcatMat R0 R2 r k N) r (r + k) N) N N :=
      matEq_dim_congr (ipra_add_assoc r r k) (.eqRefl N) (vcatMat_assoc R1 R0 R2 r r k N)
    have hLow : Γ ⊢[PRAAx] matEq (vcatMat R0 R2 r k N)
        (hcatMat (zeroMat (r + k) r) (blockLowerTri (identityMat r) Z G r k) (r + k) r (r + k))
        (r + k) N := by
      have hi : Γ ⊢[PRAAx] _ := matEq_symm (interchange (zeroMat r r) (hcatMat (identityMat r) (zeroMat r k) r r k)
        (zeroMat k r) (hcatMat Z G k r k) r k r (r + k))
      dsimp only [blockLowerTri, blocks]
      exact matEq_trans hi (matEq_hcatMat (vcatMat_zeroMat (Γ := Γ) r k r)
        (matEq_refl (vcatMat (hcatMat (identityMat r) (zeroMat r k) r r k) (hcatMat Z G k r k) r k (r + k))
          (r + k) (r + k)))
    exact matEq_trans hPM3 (matEq_trans hReassoc (matEq_vcatMat (matEq_refl R1 r N) hLow))
  have hDetP : Γ ⊢[PRAAx] rationalEq (determinant P N') (determinant (shiftPermMat r r) (r + r)) :=
    rationalEq_trans (determinant_blockDiag (shiftPermMat r r) (identityMat k) (r + r) k)
      (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (determinant_identityMat k))
        (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)))
  have hDetRHS : Γ ⊢[PRAAx] rationalEq
      (determinant (blockUpperTri (identityMat r) (hcatMat H Y r r k) (blockLowerTri (identityMat r) Z G r k) r (r + k)) N)
      (determinant G k) := by
    have d1 := determinant_blockUpperTri (Γ := Γ) (identityMat r) (hcatMat H Y r r k)
      (blockLowerTri (identityMat r) Z G r k) r (r + k)
    have d2 := determinant_blockLowerTri (Γ := Γ) (identityMat r) Z G r k
    have d1' := rationalEq_trans d1 (rationalEq_trans
      (rationalEq_multiply_congr (determinant_identityMat r) d2)
      (rationalEq_multiply_congr (rationalEq_refl scalarOne)
        (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat r) (rationalEq_refl (determinant G k)))
          (rationalEq_trans (rationalEq_of_eq ((multiply_commutative scalarOne (determinant G k)).eqTrans
              (multiply_one_right (determinant G k)))) (rationalEq_recode (determinant G k))))))
    exact rationalEq_trans d1' (rationalEq_trans
      (rationalEq_of_eq ((multiply_commutative scalarOne (determinant G k)).eqTrans
        (multiply_one_right (determinant G k))))
      (rationalEq_recode (determinant G k)))
  have hDetMul : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r)) (determinant M N))
      (determinant G k) := by
    have hMdim : Γ ⊢[PRAAx] rationalEq (determinant M N) (determinant M N') :=
      rationalEq_of_eq (determinant_congr (.eqRefl M) (ipra_add_assoc r r k).eqSymm)
    have hPMdet := rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) P M N'))
      (rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl (matMul P M N' N' N')) (ipra_add_assoc r r k)))
        (rationalEq_trans (determinant_congr_matEq _ _ N hP_mul_M) hDetRHS))
    exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_symm hDetP) hMdim) hPMdet
  have hDetInvEq : Γ ⊢[PRAAx] rationalEq (determinant (shiftPermInvMat r r) (r + r))
      (determinant (shiftPermMat r r) (r + r)) :=
    rationalEq_trans (rationalEq_symm (determinant_congr_matEq _ _ (r + r)
        (RationalBlockTriangular.transpose_shiftPermMat r r)))
      (determinant_transpose (shiftPermMat r r) (r + r))
  have hDetSq : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r)) (determinant (shiftPermMat r r) (r + r)))
      scalarOne :=
    rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm hDetInvEq))
      (rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) (shiftPermMat r r) (shiftPermInvMat r r) (r + r)))
        (rationalEq_trans (determinant_congr_matEq _ _ (r + r) (shiftPerm_inv r r))
          (determinant_identityMat (r + r))))
  exact .andI hDetMul hDetSq

/-- `p`-adic valuation form of `det_swapped_hyperbolic_border`. -/
theorem det_swapped_hyperbolic_border_val (p H Y Z G r k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx]
      (nonzero (determinant G k) ⟶
        nonzero (determinant (hypBorderMat H Y Z G r k) (r + (r + k))) ⋏
          ZT.eq (value p (determinant (hypBorderMat H Y Z G r k) (r + (r + k))))
            (value p (determinant G k))) ⋏
      (nonzero (determinant (hypBorderMat H Y Z G r k) (r + (r + k))) ⟶
        nonzero (determinant G k) ⋏
          ZT.eq (value p (determinant (hypBorderMat H Y Z G r k) (r + (r + k))))
            (value p (determinant G k))) := by
  have hSw := det_swapped_hyperbolic_border (Γ := Γ) H Y Z G r k
  have hSunit := unimodular_det_unit p (shiftPermMat r r) (shiftPermInvMat r r) (r + r) hp
    (shiftPermMat_unimodular p r r hp)
  let s := determinant (shiftPermMat r r) (r + r)
  let m := determinant (hypBorderMat H Y Z G r k) (r + (r + k))
  let g := determinant G k
  have hGtoM : Γ ⊢[PRAAx] nonzero g ⟶ nonzero m ⋏ ZT.eq (value p m) (value p g) := by
    refine .impI ?_
    let Δ := nonzero g :: Γ
    have hp' : Δ ⊢[PRAAx] prime p := hp.wk
    have hSunit' : Δ ⊢[PRAAx] nonzero s ⋏ ZT.eq (value p s) (ZT.ofNat zero) := hSunit.wk
    have hmEq : Δ ⊢[PRAAx] rationalEq m (multiply s g) := by
      have p1 : Δ ⊢[PRAAx] rationalEq (multiply s m) g := hSw.andE₁.wk
      have p2 : Δ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_refl s) p1
      have p3 : Δ ⊢[PRAAx] _ := rationalEq_of_eq (multiply_associative (Γ := Δ) s s m)
      have p4 : Δ ⊢[PRAAx] _ := rationalEq_multiply_congr hSw.andE₂.wk (rationalEq_refl m)
      have p5 : Δ ⊢[PRAAx] _ := rationalEq_trans
        (rationalEq_of_eq ((multiply_commutative scalarOne m).eqTrans (multiply_one_right m)))
        (rationalEq_recode m)
      exact rationalEq_trans (rationalEq_symm p5) (rationalEq_trans (rationalEq_symm p4) (rationalEq_trans p3 p2))
    have hvm := value_multiply p s g hp' hSunit'.andE₁ Prf.hyp0
    have hc := congr_value p m (multiply s g) hp' hvm.andE₁ hmEq
    refine .andI hc.andE₁ (ZT.derive ?_)
    have eC := ZT.toZ_eq hc.andE₂
    have eM := ZT.toZ_eq hvm.andE₂
    have eS := ZT.toZ_eq hSunit'.andE₂
    dsimp only [Δ] at eC eM eS ⊢
    rw [ZT.toZ_add] at eM
    rw [eC, eM, eS, ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.zero_add]
  have hMtoG : Γ ⊢[PRAAx] nonzero m ⟶ nonzero g ⋏ ZT.eq (value p m) (value p g) := by
    refine .impI ?_
    let Δ := nonzero m :: Γ
    have hp' : Δ ⊢[PRAAx] prime p := hp.wk
    have hSunit' : Δ ⊢[PRAAx] nonzero s ⋏ ZT.eq (value p s) (ZT.ofNat zero) := hSunit.wk
    have hvm := value_multiply p s m hp' hSunit'.andE₁ Prf.hyp0
    have hc := congr_value p g (multiply s m) hp' hvm.andE₁ (rationalEq_symm hSw.andE₁.wk)
    refine .andI hc.andE₁ (ZT.derive ?_)
    have eC := ZT.toZ_eq hc.andE₂
    have eM := ZT.toZ_eq hvm.andE₂
    have eS := ZT.toZ_eq hSunit'.andE₂
    dsimp only [Δ] at eC eM eS ⊢
    rw [ZT.toZ_add] at eM
    rw [eC, eM, eS, ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.zero_add]
  exact .andI hGtoM hMtoG

/-- Bordered Hermitian Gram matrix `([F | P])^T * J * [F | P] + diag(0_k, c * I_ρ)`
of dimension `(k + ρ) × (k + ρ)`. -/
def borderedGram (J F P c π k ρ : PTm n) : PTm n :=
  matAdd
    (matMul (matMul (transpose (hcatMat F P π k ρ) π (k + ρ)) J (k + ρ) π π)
      (hcatMat F P π k ρ) (k + ρ) π (k + ρ))
    (blockDiagMat (zeroMat k k) (scaleMat c (identityMat ρ) ρ ρ) k ρ)
    (k + ρ) (k + ρ)

ipra_subst borderedGram [subst_matAdd, subst_matMul, subst_transpose, subst_hcatMat,
  subst_blockDiagMat, subst_zeroMat, subst_scaleMat, subst_identityMat, PTm.subst_add]

open RationalBorderMetric (bordered)

/-- Stabilization of a Gram determinant with arbitrary matrix border `C` by a dual isotropic pair `(U, D)` (`W := [U | D | F]`):
if `J^T = J`, `U^T J U = 0`, `U^T J D = I_r`, `U^T J F = 0`, `U^T J P = 0`, then
`det(shiftPermMat r r) * det(bordered J C W P π ((r + r) + k) ρ) = det(bordered J C F P π k ρ)`. -/
theorem det_wide_gram_matrix (J U D F P C π r k ρ : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) U r π r) (zeroMat r r) r r)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) D r π r) (identityMat r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) F r π k) (zeroMat r k) r k)
    (hUP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) P r π ρ) (zeroMat r ρ) r ρ) :
    let W := hcatMat (hcatMat U D π r r) F π (r + r) k
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r))
        (determinant (bordered J C W P π ((r + r) + k) ρ) (((r + r) + k) + ρ)))
      (determinant (bordered J C F P π k ρ) (k + ρ)) := by
  intro W
  let Z := hcatMat F P π k ρ
  let G := bordered J C F P π k ρ
  let H := matMul (matMul (transpose D π r) J r π π) D r π r
  let Y := matMul (matMul (transpose D π r) J r π π) Z r π (k + ρ)
  let Z' := matMul (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) D (k + ρ) π r
  let N := ((r + r) + k) + ρ
  let M_dim := r + (r + (k + ρ))
  have hDim : Γ ⊢[PRAAx] N ≐ M_dim :=
    (ipra_add_assoc (r + r) k ρ).eqTrans (ipra_add_assoc r r (k + ρ))
  have hColReassoc : Γ ⊢[PRAAx] matEq (hcatMat W P π ((r + r) + k) ρ)
      (hcatMat U (hcatMat D Z π r (k + ρ)) π r (r + (k + ρ))) π M_dim := by
    have p1 : Γ ⊢[PRAAx] _ := hcatMat_assoc (hcatMat U D π r r) F P π (r + r) k ρ
    have p2 : Γ ⊢[PRAAx] _ := hcatMat_assoc U D Z π r r (k + ρ)
    exact matEq_trans (matEq_dim_congr (.eqRefl π) hDim p1)
      (matEq_dim_congr (.eqRefl π) (ipra_add_assoc r r (k + ρ)) p2)
  have hDU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose D π r) J r π π) U r π r) (identityMat r) r r := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_congr_matEq hUD
    have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (matMul (transpose U π r) J r π π) D r π r)
      (matMul_congr_right (transpose D π r) r π r
        (matEq_trans (transpose_matMul (transpose U π r) J r π π)
          (matEq_trans (matMul_congr_left (transpose (transpose U π r) r π) π π r hJsym)
            (matMul_congr_right J π π r (transpose_transpose U π r)))))
    have t3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose D π r) J U r π π r
    exact matEq_trans t3 (matEq_trans (matEq_symm t2) (matEq_trans t1 (transpose_identityMat r)))
  have hUZ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) Z r π (k + ρ))
      (zeroMat r (k + ρ)) r (k + ρ) :=
    matEq_trans (matMul_hcat_right (matMul (transpose U π r) J r π π) F P r π k ρ)
      (matEq_trans (matEq_hcatMat hUF hUP) (hcatMat_zeroMat r k ρ))
  have hZU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) U (k + ρ) π r)
      (zeroMat (k + ρ) r) (k + ρ) r := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_congr_matEq hUZ
    have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (matMul (transpose U π r) J r π π) Z r π (k + ρ))
      (matMul_congr_right (transpose Z π (k + ρ)) (k + ρ) π r
        (matEq_trans (transpose_matMul (transpose U π r) J r π π)
          (matEq_trans (matMul_congr_left (transpose (transpose U π r) r π) π π r hJsym)
            (matMul_congr_right J π π r (transpose_transpose U π r)))))
    have t3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose Z π (k + ρ)) J U (k + ρ) π π r
    exact matEq_trans t3 (matEq_trans (matEq_symm t2) (matEq_trans t1 (transpose_zeroMat r (k + ρ))))
  have hDiagC : Γ ⊢[PRAAx] matEq
      (blockDiagMat (zeroMat ((r + r) + k) ((r + r) + k)) C ((r + r) + k) ρ)
      (blocks (zeroMat r r) (zeroMat r (r + (k + ρ))) (zeroMat (r + (k + ρ)) r)
        (blocks (zeroMat r r) (zeroMat r (k + ρ)) (zeroMat (k + ρ) r)
          (blockDiagMat (zeroMat k k) C k ρ) r (k + ρ) r (k + ρ))
        r (r + (k + ρ)) r (r + (k + ρ))) M_dim M_dim := by
    let Cρ := C
    let Ckρ := blockDiagMat (zeroMat k k) Cρ k ρ
    have e1 : Γ ⊢[PRAAx] matEq (blockDiagMat (zeroMat ((r + r) + k) ((r + r) + k)) Cρ ((r + r) + k) ρ)
        (blockDiagMat (blockDiagMat (blockDiagMat (zeroMat r r) (zeroMat r r) r r) (zeroMat k k) (r + r) k)
          Cρ ((r + r) + k) ρ) N N :=
      matEq_blockDiagMat
        (matEq_symm (matEq_trans (matEq_blockDiagMat (blockDiagMat_zeroMat (Γ := Γ) r r) (matEq_refl (zeroMat k k) k k))
          (blockDiagMat_zeroMat (r + r) k)))
        (matEq_refl Cρ ρ ρ)
    have e2 : Γ ⊢[PRAAx] _ := blockDiagMat_assoc (blockDiagMat (zeroMat r r) (zeroMat r r) r r)
      (zeroMat k k) Cρ (r + r) k ρ
    have e3 : Γ ⊢[PRAAx] _ := matEq_dim_congr (ipra_add_assoc r r (k + ρ)) (ipra_add_assoc r r (k + ρ))
      (blockDiagMat_assoc (zeroMat r r) (zeroMat r r) Ckρ r r (k + ρ))
    have e4 : Γ ⊢[PRAAx] matEq (blockDiagMat (zeroMat r r) (blockDiagMat (zeroMat r r) Ckρ r (k + ρ)) r (r + (k + ρ)))
        (blocks (zeroMat r r) (zeroMat r (r + (k + ρ))) (zeroMat (r + (k + ρ)) r)
          (blocks (zeroMat r r) (zeroMat r (k + ρ)) (zeroMat (k + ρ) r) Ckρ r (k + ρ) r (k + ρ))
          r (r + (k + ρ)) r (r + (k + ρ))) M_dim M_dim :=
      matEq_trans (block_rows (zeroMat r r) (blockDiagMat (zeroMat r r) Ckρ r (k + ρ)) r (r + (k + ρ)))
        (matEq_vcatMat (matEq_refl _ r M_dim)
          (matEq_hcatMat (matEq_refl _ (r + (k + ρ)) r) (block_rows (zeroMat r r) Ckρ r (k + ρ))))
    exact matEq_trans (matEq_dim_congr hDim hDim e1)
      (matEq_trans (matEq_dim_congr hDim hDim e2) (matEq_trans e3 e4))
  have hGramPattern : Γ ⊢[PRAAx] matEq (bordered J C W P π ((r + r) + k) ρ)
      (hypBorderMat H Y Z' G r (k + ρ)) M_dim M_dim := by
    let Qcol := hcatMat D Z π r (k + ρ)
    let UQ := hcatMat U Qcol π r (r + (k + ρ))
    have hGram1 : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose (hcatMat W P π ((r + r) + k) ρ) π N) J N π π)
          (hcatMat W P π ((r + r) + k) ρ) N π N)
        (matMul (matMul (transpose UQ π M_dim) J M_dim π π) UQ M_dim π M_dim) M_dim M_dim := by
      let WP := hcatMat W P π ((r + r) + k) ρ
      have hColDim : Γ ⊢[PRAAx] matEq
          (matMul (matMul (transpose WP π N) J N π π) WP N π N)
          (matMul (matMul (transpose WP π N) J N π π) WP N π M_dim) M_dim M_dim :=
        matEq_of_eq (matMul_congr (.eqRefl (matMul (transpose WP π N) J N π π))
          (.eqRefl WP) (.eqRefl N) (.eqRefl π) hDim)
      have hCongr : Γ ⊢[PRAAx] matEq
          (matMul (matMul (transpose WP π N) J N π π) WP N π M_dim)
          (matMul (matMul (transpose WP π N) J N π π) UQ N π M_dim) N M_dim :=
        matMul_congr_right (matMul (transpose WP π N) J N π π) N π M_dim hColReassoc
      have hT1 : Γ ⊢[PRAAx] matEq (transpose WP π N) (transpose WP π M_dim) M_dim π :=
        matEq_of_eq (by
          ipra_congr (transpose (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl WP, .eqRefl π, hDim])
      have hT2 : Γ ⊢[PRAAx] matEq (transpose WP π M_dim) (transpose UQ π M_dim) M_dim π :=
        transpose_congr_matEq hColReassoc
      have hL1 : Γ ⊢[PRAAx] matEq (matMul (transpose WP π N) J N π π)
          (matMul (transpose WP π N) J M_dim π π) M_dim π :=
        matEq_of_eq (matMul_congr (.eqRefl (transpose WP π N)) (.eqRefl J) hDim (.eqRefl π) (.eqRefl π))
      have hL2 : Γ ⊢[PRAAx] matEq (matMul (transpose WP π N) J M_dim π π)
          (matMul (transpose UQ π M_dim) J M_dim π π) M_dim π :=
        matMul_congr_left J M_dim π π (matEq_trans hT1 hT2)
      have hL3 : Γ ⊢[PRAAx] matEq
          (matMul (matMul (transpose WP π N) J N π π) UQ N π M_dim)
          (matMul (matMul (transpose WP π N) J N π π) UQ M_dim π M_dim) M_dim M_dim :=
        matEq_of_eq (matMul_congr (.eqRefl (matMul (transpose WP π N) J N π π))
          (.eqRefl UQ) hDim (.eqRefl π) (.eqRefl M_dim))
      have hL4 : Γ ⊢[PRAAx] matEq
          (matMul (matMul (transpose WP π N) J N π π) UQ M_dim π M_dim)
          (matMul (matMul (transpose UQ π M_dim) J M_dim π π) UQ M_dim π M_dim) M_dim M_dim :=
        matMul_congr_left UQ M_dim π M_dim (matEq_trans hL1 hL2)
      exact matEq_trans hColDim (matEq_trans (matEq_dim_congr hDim (.eqRefl M_dim) hCongr)
        (matEq_trans hL3 hL4))
    have hUZQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) Qcol r π (r + (k + ρ)))
        (hcatMat (identityMat r) (zeroMat r (k + ρ)) r r (k + ρ)) r (r + (k + ρ)) :=
      matEq_trans (matMul_hcat_right (matMul (transpose U π r) J r π π) D Z r π r (k + ρ))
        (matEq_hcatMat hUD hUZ)
    have hQZU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Qcol π (r + (k + ρ))) J (r + (k + ρ)) π π) U (r + (k + ρ)) π r)
        (vcatMat (identityMat r) (zeroMat (k + ρ) r) r (k + ρ) r) (r + (k + ρ)) r :=
      matEq_trans (matMul_congr_left U (r + (k + ρ)) π r
          (matEq_trans (matMul_congr_left J (r + (k + ρ)) π π (transpose_hcatMat D Z π r (k + ρ)))
            (matMul_vcat_left (transpose D π r) (transpose Z π (k + ρ)) J r (k + ρ) π π)))
        (matEq_trans (matMul_vcat_left (matMul (transpose D π r) J r π π)
            (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) U r (k + ρ) π r)
          (matEq_vcatMat hDU hZU))
    have hQQ : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose Qcol π (r + (k + ρ))) J (r + (k + ρ)) π π) Qcol (r + (k + ρ)) π (r + (k + ρ)))
        (blocks H Y Z' (matMul (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) Z (k + ρ) π (k + ρ)) r (k + ρ) r (k + ρ))
        (r + (k + ρ)) (r + (k + ρ)) := by
      have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left Qcol (r + (k + ρ)) π (r + (k + ρ))
        (matEq_trans (matMul_congr_left J (r + (k + ρ)) π π (transpose_hcatMat D Z π r (k + ρ)))
          (matMul_vcat_left (transpose D π r) (transpose Z π (k + ρ)) J r (k + ρ) π π))
      exact matEq_trans p1 (matMul_vcat_hcat_blocks (matMul (transpose D π r) J r π π)
        (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) D Z r (k + ρ) π r (k + ρ))
    have hGramUQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose UQ π M_dim) J M_dim π π) UQ M_dim π M_dim)
        (blocks (zeroMat r r) (hcatMat (identityMat r) (zeroMat r (k + ρ)) r r (k + ρ))
          (vcatMat (identityMat r) (zeroMat (k + ρ) r) r (k + ρ) r)
          (blocks H Y Z' (matMul (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) Z (k + ρ) π (k + ρ))
            r (k + ρ) r (k + ρ)) r (r + (k + ρ)) r (r + (k + ρ))) M_dim M_dim := by
      have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left UQ M_dim π M_dim
        (matEq_trans (matMul_congr_left J M_dim π π (transpose_hcatMat U Qcol π r (r + (k + ρ))))
          (matMul_vcat_left (transpose U π r) (transpose Qcol π (r + (k + ρ))) J r (r + (k + ρ)) π π))
      have q2 : Γ ⊢[PRAAx] _ := matMul_vcat_hcat_blocks (matMul (transpose U π r) J r π π)
        (matMul (transpose Qcol π (r + (k + ρ))) J (r + (k + ρ)) π π) U Qcol r (r + (k + ρ)) π r (r + (k + ρ))
      exact matEq_trans q1 (matEq_trans q2 (matEq_blocks hUU hUZQ hQZU hQQ))
    have hAddDim : Γ ⊢[PRAAx] matEq (bordered J C W P π ((r + r) + k) ρ)
        (matAdd
          (matMul (matMul (transpose (hcatMat W P π ((r + r) + k) ρ) π N) J N π π)
            (hcatMat W P π ((r + r) + k) ρ) N π N)
          (blockDiagMat (zeroMat ((r + r) + k) ((r + r) + k)) C ((r + r) + k) ρ)
          M_dim M_dim) M_dim M_dim :=
      matEq_of_eq (by
        dsimp only [bordered, RationalMatrixTraceAndProjectors.metricGram]
        ipra_congr (matAdd (var 0) (var 1) (var 2) (var 3) : PTm 4) with
          [.eqRefl _, .eqRefl _, hDim, hDim])
    have hSum : Γ ⊢[PRAAx] matEq (bordered J C W P π ((r + r) + k) ρ)
        (blocks
          (matAdd (zeroMat r r) (zeroMat r r) r r)
          (matAdd (hcatMat (identityMat r) (zeroMat r (k + ρ)) r r (k + ρ)) (zeroMat r (r + (k + ρ))) r (r + (k + ρ)))
          (matAdd (vcatMat (identityMat r) (zeroMat (k + ρ) r) r (k + ρ) r) (zeroMat (r + (k + ρ)) r) (r + (k + ρ)) r)
          (matAdd
            (blocks H Y Z' (matMul (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) Z (k + ρ) π (k + ρ))
              r (k + ρ) r (k + ρ))
            (blocks (zeroMat r r) (zeroMat r (k + ρ)) (zeroMat (k + ρ) r)
              (blockDiagMat (zeroMat k k) C k ρ) r (k + ρ) r (k + ρ))
            (r + (k + ρ)) (r + (k + ρ)))
          r (r + (k + ρ)) r (r + (k + ρ))) M_dim M_dim :=
      matEq_trans hAddDim
        (matEq_trans (matAdd_congr_matEq hGram1 hDiagC |> fun h =>
            matEq_trans h (matAdd_congr_matEq hGramUQ (matEq_refl _ M_dim M_dim)))
          (blocks_add_blocks _ _ _ _ _ _ _ _ r (r + (k + ρ)) r (r + (k + ρ))))
    have hBR : Γ ⊢[PRAAx] matEq
        (matAdd
          (blocks H Y Z' (matMul (matMul (transpose Z π (k + ρ)) J (k + ρ) π π) Z (k + ρ) π (k + ρ))
            r (k + ρ) r (k + ρ))
          (blocks (zeroMat r r) (zeroMat r (k + ρ)) (zeroMat (k + ρ) r)
            (blockDiagMat (zeroMat k k) C k ρ) r (k + ρ) r (k + ρ))
          (r + (k + ρ)) (r + (k + ρ)))
        (blocks H Y Z' G r (k + ρ) r (k + ρ)) (r + (k + ρ)) (r + (k + ρ)) :=
      matEq_trans (blocks_add_blocks _ _ _ _ _ _ _ _ r (k + ρ) r (k + ρ))
        (matEq_blocks (matAdd_zero_right H r r) (matAdd_zero_right Y r (k + ρ))
          (matAdd_zero_right Z' (k + ρ) r) (matEq_refl G (k + ρ) (k + ρ)))
    exact matEq_trans hSum (matEq_blocks (matAdd_zero_right (zeroMat r r) r r)
      (matAdd_zero_right _ r (r + (k + ρ))) (matAdd_zero_right _ (r + (k + ρ)) r) hBR)
  have hDetDim : Γ ⊢[PRAAx] rationalEq
      (determinant (bordered J C W P π ((r + r) + k) ρ) N)
      (determinant (hypBorderMat H Y Z' G r (k + ρ)) M_dim) :=
    rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) hDim))
      (determinant_congr_matEq _ _ M_dim hGramPattern)
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) hDetDim)
    (det_swapped_hyperbolic_border H Y Z' G r (k + ρ)).andE₁

/-- Stabilization of the bordered Gram determinant by a dual isotropic pair `(U, D)` (`W := [U | D | F]`):
if `J^T = J`, `U^T J U = 0`, `U^T J D = I_r`, `U^T J F = 0`, `U^T J P = 0`, then
`det(shiftPermMat r r) * det(borderedGram J W P c π ((r + r) + k) ρ) = det(borderedGram J F P c π k ρ)`. -/
theorem det_wide_gram_border (J U D F P c π r k ρ : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) U r π r) (zeroMat r r) r r)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) D r π r) (identityMat r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) F r π k) (zeroMat r k) r k)
    (hUP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) P r π ρ) (zeroMat r ρ) r ρ) :
    let W := hcatMat (hcatMat U D π r r) F π (r + r) k
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r))
        (determinant (borderedGram J W P c π ((r + r) + k) ρ) (((r + r) + k) + ρ)))
      (determinant (borderedGram J F P c π k ρ) (k + ρ)) :=
  det_wide_gram_matrix J U D F P (scaleMat c (identityMat ρ) ρ ρ) π r k ρ hJsym hUU hUD hUF hUP

/-- `p`-adic valuation form of `det_wide_gram_border`. -/
theorem det_wide_gram_border_val (p J U D F P c π r k ρ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) U r π r) (zeroMat r r) r r)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) D r π r) (identityMat r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) F r π k) (zeroMat r k) r k)
    (hUP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) P r π ρ) (zeroMat r ρ) r ρ)
    (hG : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F P c π k ρ) (k + ρ))) :
    let W := hcatMat (hcatMat U D π r r) F π (r + r) k
    Γ ⊢[PRAAx] nonzero (determinant (borderedGram J W P c π ((r + r) + k) ρ) (((r + r) + k) + ρ)) ⋏
      ZT.eq (value p (determinant (borderedGram J W P c π ((r + r) + k) ρ) (((r + r) + k) + ρ)))
        (value p (determinant (borderedGram J F P c π k ρ) (k + ρ))) := by
  intro W
  have hDetEq := det_wide_gram_border J U D F P c π r k ρ hJsym hUU hUD hUF hUP
  have hSunit := unimodular_det_unit p (shiftPermMat r r) (shiftPermInvMat r r) (r + r) hp
    (shiftPermMat_unimodular p r r hp)
  have hSq := (det_swapped_hyperbolic_border (Γ := Γ) (zeroMat r r) (zeroMat r (k + ρ))
    (zeroMat (k + ρ) r) (borderedGram J F P c π k ρ) r (k + ρ)).andE₂
  let s := determinant (shiftPermMat r r) (r + r)
  let m := determinant (borderedGram J W P c π ((r + r) + k) ρ) (((r + r) + k) + ρ)
  let g := determinant (borderedGram J F P c π k ρ) (k + ρ)
  have hmEq : Γ ⊢[PRAAx] rationalEq m (multiply s g) := by
    have p2 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_refl s) hDetEq
    have p3 : Γ ⊢[PRAAx] _ := rationalEq_of_eq (multiply_associative (Γ := Γ) s s m)
    have p4 : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr hSq (rationalEq_refl m)
    have p5 : Γ ⊢[PRAAx] _ := rationalEq_trans
      (rationalEq_of_eq ((multiply_commutative scalarOne m).eqTrans (multiply_one_right m)))
      (rationalEq_recode m)
    exact rationalEq_trans (rationalEq_symm p5) (rationalEq_trans (rationalEq_symm p4) (rationalEq_trans p3 p2))
  have hvm := value_multiply p s g hp hSunit.andE₁ hG
  have hc := congr_value p m (multiply s g) hp hvm.andE₁ hmEq
  refine .andI hc.andE₁ (ZT.derive ?_)
  have eC := ZT.toZ_eq hc.andE₂
  have eM := ZT.toZ_eq hvm.andE₂
  have eS := ZT.toZ_eq hSunit.andE₂
  dsimp only [s, m, g] at eC eM eS ⊢
  rw [ZT.toZ_add] at eM
  rw [eC, eM, eS, ZT.toZ_ofNat]
  simp only [LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.zero_add]

/-! ## Section 1: Constructive `p`-Local Primitive Saturation, Unimodular Extension, and Orthogonal Bases -/

/-- Matrix `X` (`π × σ`) is `p`-primitive with `p`-integral left inverse `L` (`σ × π`). -/
def isPrimitiveCols (p X L π σ : PTm n) : Fm PTm n :=
  integralRect p X π σ ⋏ integralRect p L σ π ⋏
    matEq (matMul L X σ π σ) (identityMat σ) σ σ

@[simp] theorem subst_isPrimitiveCols {l : ℕ} (τ : Fin n → PTm l) (p X L π σ : PTm n) :
    (isPrimitiveCols p X L π σ).subst τ =
      isPrimitiveCols (Syn.subst τ p) (Syn.subst τ X) (Syn.subst τ L)
        (Syn.subst τ π) (Syn.subst τ σ) := by
  simp only [isPrimitiveCols, Fm.subst_and, subst_integralRect, subst_matEq, subst_matMul,
    subst_identityMat]

/-- Constructive `p`-primitive saturation `colSatPrim p F π σ := rowBasisSpan p F π σ` (`π × σ`). -/
def colSatPrim (p F π σ : PTm n) : PTm n := rowBasisSpan p F π σ

/-- `p`-integral left inverse `colSatLeftInv p F π σ := rowBasisCoord p F π σ` (`σ × π`)
of `colSatPrim p F π σ`. -/
def colSatLeftInv (p F π σ : PTm n) : PTm n := rowBasisCoord p F π σ

/-- `σ × σ` saturation factor `colSatFactor p F π σ := rowBasis p F π σ = colSatLeftInv · F`. -/
def colSatFactor (p F π σ : PTm n) : PTm n := rowBasis p F π σ

/-- Rational inverse `colSatInv p F π σ := ratSmithInv p (colSatFactor p F π σ) σ` (`σ × σ`). -/
def colSatInv (p F π σ : PTm n) : PTm n := ratSmithInv p (colSatFactor p F π σ) σ

/-- Signed `p`-adic valuation `colSatVal p F π σ := rowLatticeVal p F π σ` of `[ℤ_(p)^σ : preimage(F)]`. -/
def colSatVal (p F π σ : PTm n) : ZT n := rowLatticeVal p F π σ

@[simp] theorem subst_colSatPrim {l : ℕ} (τ : Fin n → PTm l) (p F π σ : PTm n) :
    Syn.subst τ (colSatPrim p F π σ) =
      colSatPrim (Syn.subst τ p) (Syn.subst τ F) (Syn.subst τ π) (Syn.subst τ σ) := by
  simp only [colSatPrim, subst_rowBasisSpan]

@[simp] theorem subst_colSatLeftInv {l : ℕ} (τ : Fin n → PTm l) (p F π σ : PTm n) :
    Syn.subst τ (colSatLeftInv p F π σ) =
      colSatLeftInv (Syn.subst τ p) (Syn.subst τ F) (Syn.subst τ π) (Syn.subst τ σ) := by
  simp only [colSatLeftInv, subst_rowBasisCoord]

@[simp] theorem subst_colSatFactor {l : ℕ} (τ : Fin n → PTm l) (p F π σ : PTm n) :
    Syn.subst τ (colSatFactor p F π σ) =
      colSatFactor (Syn.subst τ p) (Syn.subst τ F) (Syn.subst τ π) (Syn.subst τ σ) := by
  simp only [colSatFactor, subst_rowBasis]

@[simp] theorem subst_colSatInv {l : ℕ} (τ : Fin n → PTm l) (p F π σ : PTm n) :
    Syn.subst τ (colSatInv p F π σ) =
      colSatInv (Syn.subst τ p) (Syn.subst τ F) (Syn.subst τ π) (Syn.subst τ σ) := by
  simp only [colSatInv, subst_ratSmithInv, subst_colSatFactor]

@[simp] theorem subst_colSatVal {l : ℕ} (τ : Fin n → PTm l) (p F π σ : PTm n) :
    ZT.subst τ (colSatVal p F π σ) =
      colSatVal (Syn.subst τ p) (Syn.subst τ F) (Syn.subst τ π) (Syn.subst τ σ) := by
  simp only [colSatVal, subst_rowLatticeVal]

theorem colSatPrim_integral (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) :
    Γ ⊢[PRAAx] integralRect p (colSatPrim p F π σ) π σ :=
  rowBasisSpan_integral p F π σ hp hσπ

theorem colSatLeftInv_integral (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) :
    Γ ⊢[PRAAx] integralRect p (colSatLeftInv p F π σ) σ π :=
  rowBasisCoord_integral p F π σ hp hσπ

theorem colSatFactor_integral (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hF : Γ ⊢[PRAAx] integralRect p F π σ) :
    Γ ⊢[PRAAx] integralRect p (colSatFactor p F π σ) σ σ :=
  integralRect_matMul p (colSatLeftInv p F π σ) F σ π σ hp (colSatLeftInv_integral p F π σ hp hσπ) hF

/-- `colSatPrim p F π σ` is constructively `p`-primitive with left inverse `colSatLeftInv p F π σ`. -/
theorem colSat_prim_isPrimitive (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) :
    Γ ⊢[PRAAx] isPrimitiveCols p (colSatPrim p F π σ) (colSatLeftInv p F π σ) π σ := by
  have hPrim := colSatPrim_integral p F π σ hp hσπ
  have hLeft := colSatLeftInv_integral p F π σ hp hσπ
  have hLLinv := (rat_local_smith_unimodular_left p F π σ hp).andE₂.andE₂.andE₁
  have h0σ : Γ ⊢[PRAAx] le (zero + σ) π :=
    le_congr (ipra_zero_add σ).eqSymm (.eqRefl π) hσπ
  have hr_ss : Γ ⊢[PRAAx] le (zero + σ) σ :=
    le_congr (ipra_zero_add σ).eqSymm (.eqRefl σ) (le_refl σ)
  have hmulRows : Γ ⊢[PRAAx] _ := matMul_subMat_rows (ratSmithL p F π σ) (ratSmithLinv p F π σ)
    zero σ π π π h0σ
  have hmulCols : Γ ⊢[PRAAx] _ := matMul_subMat_cols (subMat (ratSmithL p F π σ) zero zero σ π)
    (ratSmithLinv p F π σ) σ π zero σ π h0σ
  have hwrapRows : Γ ⊢[PRAAx] _ := matEq_subMat hr_ss h0σ hmulRows
  have hmerge : Γ ⊢[PRAAx] matEq
      (subMat (subMat (matMul (ratSmithL p F π σ) (ratSmithLinv p F π σ) π π π) zero zero σ π)
        zero zero σ σ)
      (subMat (matMul (ratSmithL p F π σ) (ratSmithLinv p F π σ) π π π) zero zero σ σ) σ σ :=
    matEq_trans (subMat_subMat (matMul (ratSmithL p F π σ) (ratSmithLinv p F π σ) π π π)
        zero zero σ π zero zero σ σ hr_ss h0σ)
      (matEq_of_eq (subMat_congr (.eqRefl _) (ipra_add_zero zero) (ipra_add_zero zero)
        (.eqRefl σ) (.eqRefl σ)))
  have hsubId := matEq_subMat h0σ h0σ hLLinv
  have hId := matEq_subMat_identityMat σ π hσπ
  have hProd := matEq_trans hmulCols (matEq_trans hwrapRows (matEq_trans hmerge (matEq_trans hsubId hId)))
  exact .andI hPrim (.andI hLeft hProd)

/-- Canonical primitive-saturated factorization `F = colSatPrim * colSatFactor`. -/
theorem colSat_factorization (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) :
    Γ ⊢[PRAAx] matEq F (matMul (colSatPrim p F π σ) (colSatFactor p F π σ) π σ σ) π σ :=
  rowBasis_span_eq p F π σ hp hσπ

/-- `colSatFactor p F π σ` is nonsingular with determinant valuation equal to `colSatVal p F π σ`. -/
theorem colSatFactor_det_val (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] nonzero (determinant (colSatFactor p F π σ) σ) ⋏
      ZT.eq (value p (determinant (colSatFactor p F π σ) σ)) (colSatVal p F π σ) :=
  rowBasis_det_val p F π σ hp hσπ hrank

theorem colSatInv_mul_right (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] matEq (matMul (colSatFactor p F π σ) (colSatInv p F π σ) σ σ σ) (identityMat σ) σ σ :=
  ratSmithInv_mul_right p (colSatFactor p F π σ) σ hp (colSatFactor_det_val p F π σ hp hσπ hrank).andE₁

theorem colSatInv_mul_left (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] matEq (matMul (colSatInv p F π σ) (colSatFactor p F π σ) σ σ σ) (identityMat σ) σ σ :=
  ratSmithInv_mul_left p (colSatFactor p F π σ) σ hp (colSatFactor_det_val p F π σ hp hσπ hrank).andE₁

theorem colSatInv_det_val (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] nonzero (determinant (colSatInv p F π σ) σ) ⋏
      ZT.eq (value p (determinant (colSatInv p F π σ) σ)) (-colSatVal p F π σ) := by
  have hFdet := colSatFactor_det_val p F π σ hp hσπ hrank
  have hInv := ratSmithInv_det_val p (colSatFactor p F π σ) σ hp hFdet.andE₁
  refine .andI hInv.andE₁ (ZT.derive ?_)
  have ei := ZT.toZ_eq hInv.andE₂
  have ef := ZT.toZ_eq hFdet.andE₂
  dsimp only [colSatInv]
  simp only [ZT.toZ_neg] at ei ⊢
  rw [ei, ef]

/-- Saturation action: `F * colSatInv p F π σ = colSatPrim p F π σ`. -/
theorem colSat_inv_prim (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] matEq (matMul F (colSatInv p F π σ) π σ σ) (colSatPrim p F π σ) π σ := by
  have h1 : Γ ⊢[PRAAx] _ := matMul_congr_left (colSatInv p F π σ) π σ σ (colSat_factorization p F π σ hp hσπ)
  have h2 : Γ ⊢[PRAAx] _ := matMul_assoc (colSatPrim p F π σ) (colSatFactor p F π σ)
    (colSatInv p F π σ) π σ σ σ
  have h3 : Γ ⊢[PRAAx] _ := matMul_congr_right (colSatPrim p F π σ) π σ σ
    (colSatInv_mul_right p F π σ hp hσπ hrank)
  exact matEq_trans h1 (matEq_trans h2 (matEq_trans h3 (matMul_id_right (colSatPrim p F π σ) π σ)))

/-- Universal preimage characterization (`preimageLattice = colSatFactor⁻¹(ℤ_(p)^σ)`):
`F * Y` is `p`-integral iff `colSatFactor p F π σ * Y` is `p`-integral. -/
theorem colSat_preimage_iff (p F Y π σ m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p (matMul F Y π σ m) π m)
      (integralRect p (matMul (colSatFactor p F π σ) Y σ σ m) σ m) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := integralRect p (matMul F Y π σ m) π m :: Γ
    have hL : Δ ⊢[PRAAx] matEq (matMul (colSatFactor p F π σ) Y σ σ m)
        (matMul (colSatLeftInv p F π σ) (matMul F Y π σ m) σ π m) σ m :=
      matMul_assoc (colSatLeftInv p F π σ) F Y σ π σ m
    have hRInt : Δ ⊢[PRAAx] integralRect p
        (matMul (colSatLeftInv p F π σ) (matMul F Y π σ m) σ π m) σ m :=
      integralRect_matMul p (colSatLeftInv p F π σ) (matMul F Y π σ m) σ π m hp.wk
        (colSatLeftInv_integral p F π σ hp.wk hσπ.wk) Prf.hyp0
    exact integralRect_congr_matEq p _ _ σ m hp.wk (wellFormedRect_matMul _ _ _ _ _) hL hRInt
  · let Δ := integralRect p (matMul (colSatFactor p F π σ) Y σ σ m) σ m :: Γ
    have hL : Δ ⊢[PRAAx] matEq (matMul F Y π σ m)
        (matMul (colSatPrim p F π σ) (matMul (colSatFactor p F π σ) Y σ σ m) π σ m) π m :=
      matEq_trans (matMul_congr_left Y π σ m (colSat_factorization p F π σ hp.wk hσπ.wk))
        (matMul_assoc (colSatPrim p F π σ) (colSatFactor p F π σ) Y π σ σ m)
    have hRInt : Δ ⊢[PRAAx] integralRect p
        (matMul (colSatPrim p F π σ) (matMul (colSatFactor p F π σ) Y σ σ m) π σ m) π m :=
      integralRect_matMul p (colSatPrim p F π σ) (matMul (colSatFactor p F π σ) Y σ σ m)
        π σ m hp.wk (colSatPrim_integral p F π σ hp.wk hσπ.wk) Prf.hyp0
    exact integralRect_congr_matEq p _ _ π m hp.wk (wellFormedRect_matMul _ _ _ _ _) hL hRInt

/-- When `F` is `p`-integral of full column rank, `0 ≤ colSatVal p F π σ`. -/
theorem colSatVal_nonneg_of_integral (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hF : Γ ⊢[PRAAx] integralRect p F π σ)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (colSatVal p F π σ) := by
  have hDet := colSatFactor_det_val p F π σ hp hσπ hrank
  have hNonneg := integral_nonnegative p (colSatFactor p F π σ) σ hp
    (integralMatrix_of_integralRect (colSatFactor_integral p F π σ hp hσπ hF))
  exact zle_congr (zt_eq_refl _) hDet.andE₂ hNonneg

/-- Left multiplication by a `p`-integral matrix can only shrink the preimage lattice (hence
increase `colSatVal`): if `P * F` has full column rank, `colSatVal p F ≤ colSatVal p (P * F)`. -/
theorem colSatVal_le_leftMul (p P F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hP : Γ ⊢[PRAAx] integralRect p P π π)
    (hrankPF : Γ ⊢[PRAAx] hasFullColRank p (matMul P F π π σ) π σ) :
    Γ ⊢[PRAAx] hasFullColRank p F π σ ⋏
      zle (colSatVal p F π σ) (colSatVal p (matMul P F π π σ) π σ) :=
  rowLatticeVal_antitone p (matMul P F π π σ) F P π π σ hp hσπ hσπ hP
    (matEq_refl (matMul P F π π σ) π σ) hrankPF

/-- Unimodular extension (`PartnerAlgebra.exists_firstCols_iff`): any `p`-primitive `π × σ`
matrix `X` (with left inverse `L`) extends constructively to a `π × π` `p`-unimodular matrix
whose first `σ` columns equal `X`. -/
theorem colSat_unimodular_extend (p X L π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hprim : Γ ⊢[PRAAx] isPrimitiveCols p X L π σ) :
    let d := PTm.monus π σ
    let U := matMul (ratSmithLinv p X π σ)
      (blockDiagMat (colSatFactor p X π σ) (identityMat d) σ d) π π π
    let Uinv := matMul (blockDiagMat (matMul L (colSatPrim p X π σ) σ π σ) (identityMat d) σ d)
      (ratSmithL p X π σ) π π π
    Γ ⊢[PRAAx] unimodular p U Uinv π ⋏ matEq (subMat U zero zero π σ) X π σ := by
  intro d U Uinv
  let Linv := ratSmithLinv p X π σ
  let Lmat := ratSmithL p X π σ
  let D := colSatFactor p X π σ
  let Xprim := colSatPrim p X π σ
  let L' := matMul L Xprim σ π σ
  have hXInt := hprim.andE₁
  have hLInt := hprim.andE₂.andE₁
  have hLX := hprim.andE₂.andE₂
  have hDInt : Γ ⊢[PRAAx] integralRect p D σ σ := colSatFactor_integral p X π σ hp hσπ hXInt
  have hPrim := colSat_prim_isPrimitive p X π σ hp hσπ
  have hL'Int : Γ ⊢[PRAAx] integralRect p L' σ σ :=
    integralRect_matMul p L Xprim σ π σ hp hLInt hPrim.andE₁
  have hL'D : Γ ⊢[PRAAx] matEq (matMul L' D σ σ σ) (identityMat σ) σ σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc L Xprim D σ π σ σ
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right L σ π σ (matEq_symm (colSat_factorization p X π σ hp hσπ))
    exact matEq_trans p1 (matEq_trans p2 hLX)
  have hDL' := (matMul_eq_one_comm p L' D σ hp hL'D).andE₂.andE₂
  have hDim : Γ ⊢[PRAAx] σ + d ≐ π := (eq_add_of_le hσπ).eqSymm
  have hBD_D_Int : Γ ⊢[PRAAx] integralRect p (blockDiagMat D (identityMat d) σ d) π π :=
    integralRect_dim_congr hDim hDim
      (integralRect_blockDiagMat p D (identityMat d) σ d hp hDInt (integralRect_identityMat p d hp))
  have hBD_L'_Int : Γ ⊢[PRAAx] integralRect p (blockDiagMat L' (identityMat d) σ d) π π :=
    integralRect_dim_congr hDim hDim
      (integralRect_blockDiagMat p L' (identityMat d) σ d hp hL'Int (integralRect_identityMat p d hp))
  have hSmU := rat_local_smith_unimodular_left p X π σ hp
  have hUInt : Γ ⊢[PRAAx] integralRect p U π π :=
    integralRect_matMul p Linv (blockDiagMat D (identityMat d) σ d) π π π hp hSmU.andE₂.andE₁ hBD_D_Int
  have hUinvInt : Γ ⊢[PRAAx] integralRect p Uinv π π :=
    integralRect_matMul p (blockDiagMat L' (identityMat d) σ d) Lmat π π π hp hBD_L'_Int hSmU.andE₁
  have hBD_DL' : Γ ⊢[PRAAx] matEq
      (matMul (blockDiagMat D (identityMat d) σ d) (blockDiagMat L' (identityMat d) σ d) π π π)
      (identityMat π) π π := by
    have b1 : Γ ⊢[PRAAx] matEq
        (matMul (blockDiagMat D (identityMat d) σ d) (blockDiagMat L' (identityMat d) σ d) π π π)
        (matMul (blockDiagMat D (identityMat d) σ d) (blockDiagMat L' (identityMat d) σ d)
          (σ + d) (σ + d) (σ + d)) π π :=
      matEq_of_eq (matMul_congr (.eqRefl (blockDiagMat D (identityMat d) σ d))
        (.eqRefl (blockDiagMat L' (identityMat d) σ d)) hDim.eqSymm hDim.eqSymm hDim.eqSymm)
    have b2 : Γ ⊢[PRAAx] matEq
        (matMul (blockDiagMat D (identityMat d) σ d) (blockDiagMat L' (identityMat d) σ d)
          (σ + d) (σ + d) (σ + d))
        (blockDiagMat (matMul D L' σ σ σ) (matMul (identityMat d) (identityMat d) d d d) σ d)
        π π :=
      matEq_dim_congr hDim hDim (blockDiagMat_mul D (identityMat d) L' (identityMat d) σ d)
    have b3 : Γ ⊢[PRAAx] matEq
        (blockDiagMat (matMul D L' σ σ σ) (matMul (identityMat d) (identityMat d) d d d) σ d)
        (blockDiagMat (identityMat σ) (identityMat d) σ d) π π :=
      matEq_dim_congr hDim hDim (matEq_blockDiagMat hDL' (matMul_id_left (identityMat d) d d))
    have b4 : Γ ⊢[PRAAx] matEq (blockDiagMat (identityMat σ) (identityMat d) σ d)
        (identityMat (σ + d)) π π :=
      matEq_dim_congr hDim hDim (matEq_symm (matEq_identityMat_blockDiag σ d))
    have b5 : Γ ⊢[PRAAx] matEq (identityMat (σ + d)) (identityMat π) π π :=
      matEq_of_eq (by ipra_congr (identityMat (var 0) : PTm 1) with [hDim])
    exact matEq_trans b1 (matEq_trans b2 (matEq_trans b3 (matEq_trans b4 b5)))
  have hUUinv : Γ ⊢[PRAAx] matEq (matMul U Uinv π π π) (identityMat π) π π := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc Linv (blockDiagMat D (identityMat d) σ d) Uinv π π π π
    have q2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (blockDiagMat D (identityMat d) σ d)
      (blockDiagMat L' (identityMat d) σ d) Lmat π π π π)
    have q3 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left Lmat π π π hBD_DL') (matMul_id_left Lmat π π)
    exact matEq_trans q1 (matEq_trans (matMul_congr_right Linv π π π (matEq_trans q2 q3)) hSmU.andE₂.andE₂.andE₂)
  have hUinvU := (matMul_eq_one_comm p U Uinv π hp hUUinv).andE₂.andE₂
  have hCols : Γ ⊢[PRAAx] matEq (subMat U zero zero π σ) X π σ := by
    have h0σ : Γ ⊢[PRAAx] le (zero + σ) π :=
      le_congr (ipra_zero_add σ).eqSymm (.eqRefl π) hσπ
    have c1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_subMat_cols Linv (blockDiagMat D (identityMat d) σ d)
      π π zero σ π h0σ)
    have c2 : Γ ⊢[PRAAx] matEq (subMat (blockDiagMat D (identityMat d) σ d) zero zero π σ)
        (vcatMat D (zeroMat d σ) σ d σ) π σ := by
      refine matEq_intro _ _ π σ ?_
      let D₂ := Syn.shift (Syn.shift D); let d₂ := Syn.shift (Syn.shift d)
      let π₂ := Syn.shift (Syn.shift π); let σ₂ := Syn.shift (Syn.shift σ)
      let Δ := lt (var 0) σ₂ :: lt (var 1) π₂ :: Γ.map (Fm.shift ∘ Fm.shift)
      have hSub : Δ ⊢[PRAAx] cell (subMat (blockDiagMat D₂ (identityMat d₂) σ₂ d₂) zero zero π₂ σ₂) (var 1) (var 0) ≐
          cell (blockDiagMat D₂ (identityMat d₂) σ₂ d₂) (var 1) (var 0) :=
        (subMat_at _ zero zero π₂ σ₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
          (cell_congr (.eqRefl _) (ipra_zero_add (var 1)) (ipra_zero_add (var 0)))
      have hDim₂ : Δ ⊢[PRAAx] σ₂ + d₂ ≐ π₂ := by
        simpa only [Δ, σ₂, d₂, π₂, Fm.shift, List.map_map, Function.comp_apply, Fm.subst_eq,
          PTm.subst_add, Syn.shift] using hDim.shift.shift.wk.wk
      have eq : Δ ⊢[PRAAx] cell (blockDiagMat D₂ (identityMat d₂) σ₂ d₂) (var 1) (var 0) ≐
          cell (vcatMat D₂ (zeroMat d₂ σ₂) σ₂ d₂ σ₂) (var 1) (var 0) := by
        refine .orE (LeanProofs.IPRA.lt_or_le (var 1) σ₂) ?_ ?_
        · exact (blockDiagMat_tl D₂ (identityMat d₂) σ₂ d₂ (var 1) (var 0)
              Prf.hyp0 (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) σ₂).wk).eqTrans
            (vcatMat_top D₂ (zeroMat d₂ σ₂) σ₂ d₂ σ₂ (var 1) (var 0)
              Prf.hyp0 (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) σ₂).wk).eqSymm
        · have h1le : (le σ₂ (var 1) :: Δ) ⊢[PRAAx] le σ₂ (var 1) := Prf.hyp0
          have h1π : (le σ₂ (var 1) :: Δ) ⊢[PRAAx] lt (var 1) (σ₂ + d₂) :=
            lt_congr (.eqRefl (var 1)) hDim₂.eqSymm.wk (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) π₂).wk
          have h0σ : (le σ₂ (var 1) :: Δ) ⊢[PRAAx] lt (var 0) σ₂ :=
            (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) σ₂).wk
          have hid : (le σ₂ (var 1) :: Δ) ⊢[PRAAx] lt (PTm.monus (var 1) σ₂) d₂ :=
            ipra_add_monus_lt h1le h1π
          exact (blockDiagMat_bl D₂ (identityMat d₂) σ₂ d₂ (var 1) (var 0) h1le h1π h0σ).eqTrans
            ((zeroMat_at d₂ σ₂ (PTm.monus (var 1) σ₂) (var 0) hid h0σ).eqSymm.eqTrans
              (vcatMat_bot D₂ (zeroMat d₂ σ₂) σ₂ d₂ σ₂ (var 1) (var 0) h1le h1π h0σ).eqSymm)
      simpa only [Δ, D₂, d₂, π₂, σ₂, D, d, Syn.shift, subst_subMat, subst_blockDiagMat,
        subst_identityMat, subst_vcatMat, subst_zeroMat, PTm.subst_monus, ConciseIPRA.PTm.subst_zero] using
        rationalEq_of_eq (hSub.eqTrans eq)
    have c3 : Γ ⊢[PRAAx] matEq (matMul Linv (vcatMat D (zeroMat d σ) σ d σ) π (σ + d) σ)
        (matMul Xprim D π σ σ) π σ := by
      have m1 : Γ ⊢[PRAAx] matEq
          (matMul Linv (vcatMat D (zeroMat d σ) σ d σ) π (σ + d) σ)
          (matMul (hcatMat (subMat Linv zero zero π σ) (subMat Linv zero σ π d) π σ d)
            (vcatMat D (zeroMat d σ) σ d σ) π (σ + d) σ) π σ :=
        matMul_congr_left (vcatMat D (zeroMat d σ) σ d σ) π (σ + d) σ
          (matEq_hcat_subMat (Γ := Γ) Linv π σ d)
      have m2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat (subMat Linv zero zero π σ) (subMat Linv zero σ π d)
        D (zeroMat d σ) π σ d σ
      exact matEq_trans m1 (matEq_trans m2 (matEq_trans
        (matAdd_congr_matEq (matEq_refl (matMul Xprim D π σ σ) π σ) (matMul_zero_right π d σ _))
        (matAdd_zero_right (matMul Xprim D π σ σ) π σ)))
    have c4 : Γ ⊢[PRAAx] matEq
        (matMul Linv (vcatMat D (zeroMat d σ) σ d σ) π (σ + d) σ)
        (matMul Linv (vcatMat D (zeroMat d σ) σ d σ) π π σ) π σ :=
      matEq_of_eq (matMul_congr (.eqRefl Linv) (.eqRefl (vcatMat D (zeroMat d σ) σ d σ))
        (.eqRefl π) hDim (.eqRefl σ))
    exact matEq_trans c1 (matEq_trans (matMul_congr_right Linv π π σ c2)
      (matEq_trans (matEq_symm c4) (matEq_trans c3 (matEq_symm (colSat_factorization p X π σ hp hσπ)))))
  exact .andI (.andI hUInt (.andI hUinvInt (.andI hUUinv hUinvU))) hCols

/-- Having any rational left inverse `L * F = I_σ` (with `σ ≤ π`) implies `hasFullColRank p F π σ`. -/
theorem hasFullColRank_of_leftInv (p F L π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π)
    (hLF : Γ ⊢[PRAAx] matEq (matMul L F σ π σ) (identityMat σ) σ σ) :
    Γ ⊢[PRAAx] hasFullColRank p F π σ := by
  let K := rowClearMat p L σ π
  let KL := matMul K L σ σ π
  have hKL_int : Γ ⊢[PRAAx] integralRect p KL σ π := rowClearMat_clears p L σ π hp
  have hKdet := rowClearMat_det_val p L σ π hp
  have hKLF_eq : Γ ⊢[PRAAx] matEq (matMul KL F σ π σ) K σ σ :=
    matEq_trans (matMul_assoc K L F σ σ π σ)
      (matEq_trans (matMul_congr_right K σ σ σ hLF) (matMul_id_right K σ σ))
  have hKLF_det : Γ ⊢[PRAAx] nonzero (determinant (matMul KL F σ π σ) σ) :=
    nonzero_of_rationalEq hKdet.andE₁ (determinant_congr_matEq _ K σ hKLF_eq)
  exact fullColRank_of_witness p F KL π σ hp hσπ hKL_int hKLF_det

private theorem subMat_top_vcat_add_zero {C1 C2 B a b N : PTm n}
    (hB0 : Γ ⊢[PRAAx] matEq (subMat B zero zero a N) (zeroMat a N) a N) :
    Γ ⊢[PRAAx] matEq (subMat (matAdd (vcatMat C1 C2 a b N) B (a + b) N) zero zero a N) C1 a N := by
  refine matEq_intro _ _ a N ?_
  let C1₂ := Syn.shift (Syn.shift C1); let C2₂ := Syn.shift (Syn.shift C2)
  let B₂ := Syn.shift (Syn.shift B)
  let a₂ := Syn.shift (Syn.shift a); let b₂ := Syn.shift (Syn.shift b); let N₂ := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N₂ :: lt (var 1) a₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hB₂ : Δ ⊢[PRAAx] matEq (subMat B₂ zero zero a₂ N₂) (zeroMat a₂ N₂) a₂ N₂ := by
    simpa only [Δ, B₂, a₂, N₂, Fm.shift, List.map_map, Function.comp_apply, subst_matEq,
      subst_subMat, subst_zeroMat, ConciseIPRA.PTm.subst_zero, Syn.shift] using hB0.shift.shift.wk.wk
  have h1sum : Δ ⊢[PRAAx] lt (var 1) (a₂ + b₂) :=
    lt_of_lt_of_le (Prf.hyp1 : Δ ⊢[PRAAx] lt (var 1) a₂) (ipra_le_add_right a₂ b₂)
  have hSub : Δ ⊢[PRAAx] cell (subMat (matAdd (vcatMat C1₂ C2₂ a₂ b₂ N₂) B₂ (a₂ + b₂) N₂) zero zero a₂ N₂) (var 1) (var 0) ≐
      add (cell (vcatMat C1₂ C2₂ a₂ b₂ N₂) (var 1) (var 0)) (cell B₂ (var 1) (var 0)) :=
    ((subMat_at (matAdd (vcatMat C1₂ C2₂ a₂ b₂ N₂) B₂ (a₂ + b₂) N₂) zero zero a₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (ipra_zero_add (var 1)) (ipra_zero_add (var 0)))).eqTrans
      (matAdd_at (vcatMat C1₂ C2₂ a₂ b₂ N₂) B₂ (a₂ + b₂) N₂ (var 1) (var 0) h1sum Prf.hyp0)
  have hC1cell : Δ ⊢[PRAAx] cell (vcatMat C1₂ C2₂ a₂ b₂ N₂) (var 1) (var 0) ≐ cell C1₂ (var 1) (var 0) :=
    vcatMat_top C1₂ C2₂ a₂ b₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0
  have hBsub : Δ ⊢[PRAAx] cell B₂ (var 1) (var 0) ≐ cell (subMat B₂ zero zero a₂ N₂) (var 1) (var 0) :=
    ((subMat_at B₂ zero zero a₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
      (cell_congr (.eqRefl _) (ipra_zero_add (var 1)) (ipra_zero_add (var 0)))).eqSymm
  have hB0cell : Δ ⊢[PRAAx] rationalEq (cell (subMat B₂ zero zero a₂ N₂) (var 1) (var 0)) scalarZero :=
    rationalEq_trans (matEq_at hB₂ Prf.hyp1 Prf.hyp0)
      (rationalEq_of_eq (zeroMat_at a₂ N₂ (var 1) (var 0) Prf.hyp1 Prf.hyp0))
  have req := rationalEq_trans (rationalEq_of_eq hSub)
    (rationalEq_trans (rationalEq_add_congr (rationalEq_of_eq hC1cell)
        (rationalEq_trans (rationalEq_of_eq hBsub) hB0cell))
      (rationalEq_trans (rationalEq_of_eq (RationalDivision.add_zero_right _)) (rationalEq_recode _)))
  simpa only [Δ, C1₂, C2₂, B₂, a₂, b₂, N₂, Syn.shift, subst_subMat, subst_matAdd, subst_vcatMat,
    PTm.subst_add, ConciseIPRA.PTm.subst_zero] using req

/-- Invertibility of `borderedGram J F P c π σ ρ` (with `σ ≤ π`) implies `hasFullColRank p F π σ`. -/
theorem hasFullColRank_of_bordered_gram_nz (p J F P c π σ ρ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π)
    (hN : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F P c π σ ρ) (σ + ρ))) :
    Γ ⊢[PRAAx] hasFullColRank p F π σ := by
  let Z := hcatMat F P π σ ρ
  let G := borderedGram J F P c π σ ρ
  let Ginv := ratSmithInv p G (σ + ρ)
  have hGGinv := ratSmithInv_mul_right p G (σ + ρ) hp hN
  let Ginv1 := subMat Ginv zero zero (σ + ρ) σ
  have hZ_right : Γ ⊢[PRAAx] matEq
      (matMul G Ginv1 (σ + ρ) (σ + ρ) σ)
      (vcatMat (identityMat σ) (zeroMat ρ σ) σ ρ σ) (σ + ρ) σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_subMat_cols G Ginv (σ + ρ) (σ + ρ) zero σ (σ + ρ)
      (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ))
    have p2 : Γ ⊢[PRAAx] _ := matEq_subMat
      (le_congr (ipra_zero_add (σ + ρ)).eqSymm (.eqRefl (σ + ρ)) (le_refl (σ + ρ)))
      (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ)) hGGinv
    have hIdCols : Γ ⊢[PRAAx] matEq (subMat (identityMat (σ + ρ)) zero zero (σ + ρ) σ)
        (vcatMat (identityMat σ) (zeroMat ρ σ) σ ρ σ) (σ + ρ) σ := by
      have r1 : Γ ⊢[PRAAx] _ := matEq_subMat_hcat_left (vcatMat (identityMat σ) (zeroMat ρ σ) σ ρ σ)
        (vcatMat (zeroMat σ ρ) (identityMat ρ) σ ρ ρ) (σ + ρ) σ ρ
      have r2 : Γ ⊢[PRAAx] _ := matEq_subMat
        (le_congr (ipra_zero_add (σ + ρ)).eqSymm (.eqRefl (σ + ρ)) (le_refl (σ + ρ)))
        (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ))
        (matEq_trans (matEq_identityMat_blockDiag σ ρ)
          (matEq_trans (block_rows (identityMat σ) (identityMat ρ) σ ρ)
            (matEq_symm (interchange (identityMat σ) (zeroMat σ ρ) (zeroMat ρ σ) (identityMat ρ) σ ρ σ ρ))))
      exact matEq_trans r2 r1
    exact matEq_trans p1 (matEq_trans p2 hIdCols)
  have h11 : Γ ⊢[PRAAx] matEq (matMul (subMat G zero zero σ (σ + ρ)) Ginv1 σ (σ + ρ) σ)
      (identityMat σ) σ σ :=
    matEq_trans (matMul_subMat_rows G Ginv1 zero σ (σ + ρ) (σ + ρ) σ
        (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ)))
      (matEq_trans (matEq_subMat (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ))
          (le_congr (ipra_zero_add σ).eqSymm (.eqRefl σ) (le_refl σ)) hZ_right)
        (matEq_subMat_vcat_top (identityMat σ) (zeroMat ρ σ) σ ρ σ))
  have hC1_zero : Γ ⊢[PRAAx] matEq (subMat (blockDiagMat (zeroMat σ σ) (scaleMat c (identityMat ρ) ρ ρ) σ ρ)
      zero zero σ (σ + ρ)) (zeroMat σ (σ + ρ)) σ (σ + ρ) :=
    matEq_trans (matEq_subMat (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ))
        (le_congr (ipra_zero_add (σ + ρ)).eqSymm (.eqRefl (σ + ρ)) (le_refl (σ + ρ)))
        (block_rows (zeroMat σ σ) (scaleMat c (identityMat ρ) ρ ρ) σ ρ))
      (matEq_trans (matEq_subMat_vcat_top (hcatMat (zeroMat σ σ) (zeroMat σ ρ) σ σ ρ)
          (hcatMat (zeroMat ρ σ) (scaleMat c (identityMat ρ) ρ ρ) ρ σ ρ) σ ρ (σ + ρ))
        (hcatMat_zeroMat σ σ ρ))
  have hTopG : Γ ⊢[PRAAx] matEq (subMat G zero zero σ (σ + ρ))
      (matMul (matMul (transpose F π σ) J σ π π) Z σ π (σ + ρ)) σ (σ + ρ) := by
    let T1 := matMul (matMul (transpose F π σ) J σ π π) Z σ π (σ + ρ)
    let T2 := matMul (matMul (transpose P π ρ) J ρ π π) Z ρ π (σ + ρ)
    let Bmat := blockDiagMat (zeroMat σ σ) (scaleMat c (identityMat ρ) ρ ρ) σ ρ
    have hZJT : Γ ⊢[PRAAx] matEq
        (matMul (matMul (transpose Z π (σ + ρ)) J (σ + ρ) π π) Z (σ + ρ) π (σ + ρ))
        (vcatMat T1 T2 σ ρ (σ + ρ)) (σ + ρ) (σ + ρ) :=
      matEq_trans (matMul_congr_left Z (σ + ρ) π (σ + ρ)
          (matEq_trans (matMul_congr_left J (σ + ρ) π π (transpose_hcatMat F P π σ ρ))
            (matMul_vcat_left (transpose F π σ) (transpose P π ρ) J σ ρ π π)))
        (matMul_vcat_left (matMul (transpose F π σ) J σ π π)
          (matMul (transpose P π ρ) J ρ π π) Z σ ρ π (σ + ρ))
    have g1 : Γ ⊢[PRAAx] matEq (subMat G zero zero σ (σ + ρ))
        (subMat (matAdd (vcatMat T1 T2 σ ρ (σ + ρ)) Bmat (σ + ρ) (σ + ρ)) zero zero σ (σ + ρ))
        σ (σ + ρ) :=
      matEq_subMat (le_congr (ipra_zero_add σ).eqSymm (.eqRefl (σ + ρ)) (ipra_le_add_right σ ρ))
        (le_congr (ipra_zero_add (σ + ρ)).eqSymm (.eqRefl (σ + ρ)) (le_refl (σ + ρ)))
        (matAdd_congr_matEq hZJT (matEq_refl Bmat (σ + ρ) (σ + ρ)))
    exact matEq_trans g1 (subMat_top_vcat_add_zero hC1_zero)
  let Rcol := matMul (matMul J Z π π (σ + ρ)) Ginv1 π (σ + ρ) σ
  let L := transpose Rcol π σ
  have hFT_R : Γ ⊢[PRAAx] matEq (matMul (transpose F π σ) Rcol σ π σ) (identityMat σ) σ σ := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose F π σ) (matMul J Z π π (σ + ρ)) Ginv1 σ π (σ + ρ) σ
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left Ginv1 σ (σ + ρ) σ
      (matEq_symm (matMul_assoc (transpose F π σ) J Z σ π π (σ + ρ)))
    have q3 : Γ ⊢[PRAAx] _ := matMul_congr_left Ginv1 σ (σ + ρ) σ (matEq_symm hTopG)
    exact matEq_trans (matEq_symm q1) (matEq_trans q2 (matEq_trans q3 h11))
  have hLF : Γ ⊢[PRAAx] matEq (matMul L F σ π σ) (identityMat σ) σ σ := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_congr_matEq hFT_R
    have t2 : Γ ⊢[PRAAx] _ := transpose_matMul (transpose F π σ) Rcol σ π σ
    have t3 : Γ ⊢[PRAAx] _ := matMul_congr_right L σ π σ (transpose_transpose F π σ)
    exact matEq_trans (matEq_symm t3) (matEq_trans (matEq_symm t2) (matEq_trans t1 (transpose_identityMat σ)))
  exact hasFullColRank_of_leftInv p F L π σ hp hσπ hLF

/-- `LatticeCovolumes.fromRows_mul_fromCols_eq_one`: if `P * Q = I_σ`, `P * n = 0`, and `l * n = I_τ`,
then `[P; l - l * Q * P] * [Q | n] = I_{σ + τ}`. -/
theorem fromRows_mul_fromCols_eq_one (P Q n' l π σ τ : PTm n)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul P Q σ π σ) (identityMat σ) σ σ)
    (hPn : Γ ⊢[PRAAx] matEq (matMul P n' σ π τ) (zeroMat σ τ) σ τ)
    (hln : Γ ⊢[PRAAx] matEq (matMul l n' τ π τ) (identityMat τ) τ τ) :
    let B' := vcatMat P (matSub l (matMul (matMul l Q τ π σ) P τ σ π) τ π) σ τ π
    let B := hcatMat Q n' π σ τ
    Γ ⊢[PRAAx] matEq (matMul B' B (σ + τ) π (σ + τ)) (identityMat (σ + τ)) (σ + τ) (σ + τ) := by
  intro B' B
  let L2 := matSub l (matMul (matMul l Q τ π σ) P τ σ π) τ π
  have hL2Q : Γ ⊢[PRAAx] matEq (matMul L2 Q τ π σ) (zeroMat τ σ) τ σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_sub_left l (matMul (matMul l Q τ π σ) P τ σ π) Q τ π σ
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul l Q τ π σ) P Q τ σ π σ
    have p3 : Γ ⊢[PRAAx] _ := matEq_trans p2
      (matEq_trans (matMul_congr_right (matMul l Q τ π σ) τ σ σ hPQ)
        (matMul_id_right (matMul l Q τ π σ) τ σ))
    exact matEq_trans p1 (matEq_trans (matSub_congr_matEq (matEq_refl (matMul l Q τ π σ) τ σ) p3)
      (matSub_self (matMul l Q τ π σ) τ σ))
  have hL2n : Γ ⊢[PRAAx] matEq (matMul L2 n' τ π τ) (identityMat τ) τ τ := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_sub_left l (matMul (matMul l Q τ π σ) P τ σ π) n' τ π τ
    have q2 : Γ ⊢[PRAAx] _ := matMul_assoc (matMul l Q τ π σ) P n' τ σ π τ
    have q3 : Γ ⊢[PRAAx] _ := matEq_trans q2
      (matEq_trans (matMul_congr_right (matMul l Q τ π σ) τ σ τ hPn)
        (matMul_zero_right τ σ τ (matMul l Q τ π σ)))
    exact matEq_trans q1 (matEq_trans (matSub_congr_matEq hln q3) (matSub_zero_right (identityMat τ) τ τ))
  have hProd : Γ ⊢[PRAAx] matEq (matMul B' B (σ + τ) π (σ + τ))
      (blocks (identityMat σ) (zeroMat σ τ) (zeroMat τ σ) (identityMat τ) σ τ σ τ)
      (σ + τ) (σ + τ) :=
    matEq_trans (matMul_vcat_hcat_blocks P L2 Q n' σ τ π σ τ)
      (matEq_blocks hPQ hPn hL2Q hL2n)
  exact matEq_trans hProd (matEq_symm (matEq_trans (matEq_identityMat_blockDiag σ τ)
    (block_rows (identityMat σ) (identityMat τ) σ τ)))

/-- Orthogonal basis `[J⁻¹ * rᵀ | n]` associated with `F` and primitive `n`, where `r = colSatLeftInv p F (σ + τ) σ`. -/
def orthBasisMat (p Jinv F n' σ τ : PTm n) : PTm n :=
  let π := σ + τ
  let Q := matMul Jinv (transpose (colSatLeftInv p F π σ) σ π) π π σ
  hcatMat Q n' π σ τ

/-- Constructive inverse `[ (colSatPrim F)ᵀ * J ; l - l * Q * (colSatPrim F)ᵀ * J ]` of `orthBasisMat`. -/
def orthBasisInv (p J Jinv F l σ τ : PTm n) : PTm n :=
  let π := σ + τ
  let P := matMul (transpose (colSatPrim p F π σ) π σ) J σ π π
  let Q := matMul Jinv (transpose (colSatLeftInv p F π σ) σ π) π π σ
  vcatMat P (matSub l (matMul (matMul l Q τ π σ) P τ σ π) τ π) σ τ π

@[simp] theorem subst_orthBasisMat {m : ℕ} (τ_sub : Fin n → PTm m) (p Jinv F n' σ τ : PTm n) :
    Syn.subst τ_sub (orthBasisMat p Jinv F n' σ τ) =
      orthBasisMat (Syn.subst τ_sub p) (Syn.subst τ_sub Jinv) (Syn.subst τ_sub F)
        (Syn.subst τ_sub n') (Syn.subst τ_sub σ) (Syn.subst τ_sub τ) := by
  simp only [orthBasisMat, subst_hcatMat, subst_matMul, subst_transpose, subst_colSatLeftInv,
    PTm.subst_add]

@[simp] theorem subst_orthBasisInv {m : ℕ} (τ_sub : Fin n → PTm m) (p J Jinv F l σ τ : PTm n) :
    Syn.subst τ_sub (orthBasisInv p J Jinv F l σ τ) =
      orthBasisInv (Syn.subst τ_sub p) (Syn.subst τ_sub J) (Syn.subst τ_sub Jinv)
        (Syn.subst τ_sub F) (Syn.subst τ_sub l) (Syn.subst τ_sub σ) (Syn.subst τ_sub τ) := by
  simp only [orthBasisInv, subst_vcatMat, subst_matSub, subst_matMul, subst_transpose,
    subst_colSatPrim, subst_colSatLeftInv, PTm.subst_add]

/-- When `J` is unimodular over `ℤ_(p)`, `F` has full column rank, `n` is primitive, and `Fᵀ J n = 0`,
`orthBasisMat p Jinv F n σ τ` is unimodular over `ℤ_(p)` with explicit inverse `orthBasisInv`. -/
theorem orthBasis_unimodular (p J Jinv F n' l σ τ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (σ + τ))
    (hrank : Γ ⊢[PRAAx] hasFullColRank p F (σ + τ) σ)
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (σ + τ) τ)
    (hFn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose F (σ + τ) σ) J σ (σ + τ) (σ + τ))
      n' σ (σ + τ) τ) (zeroMat σ τ) σ τ) :
    Γ ⊢[PRAAx] unimodular p (orthBasisMat p Jinv F n' σ τ) (orthBasisInv p J Jinv F l σ τ) (σ + τ) := by
  let π := σ + τ
  let Fprim := colSatPrim p F π σ
  let r := colSatLeftInv p F π σ
  let a := colSatInv p F π σ
  let P := matMul (transpose Fprim π σ) J σ π π
  let Q := matMul Jinv (transpose r σ π) π π σ
  let B := orthBasisMat p Jinv F n' σ τ
  let B' := orthBasisInv p J Jinv F l σ τ
  have hσπ : Γ ⊢[PRAAx] le σ π := ipra_le_add_right σ τ
  have hJInt := hJ.andE₁
  have hJinvInt := hJ.andE₂.andE₁
  have hJJinv := hJ.andE₂.andE₂.andE₁
  have hPrim := colSat_prim_isPrimitive p F π σ hp hσπ
  have hPInt : Γ ⊢[PRAAx] integralRect p P σ π :=
    integralRect_matMul p (transpose Fprim π σ) J σ π π hp
      (integralRect_transpose p Fprim π σ hPrim.andE₁) hJInt
  have hQInt : Γ ⊢[PRAAx] integralRect p Q π σ :=
    integralRect_matMul p Jinv (transpose r σ π) π π σ hp hJinvInt
      (integralRect_transpose p r σ π hPrim.andE₂.andE₁)
  have hBInt : Γ ⊢[PRAAx] integralRect p B π π :=
    integralRect_hcatMat p Q n' π σ τ hQInt hn.andE₁
  have hL2Int : Γ ⊢[PRAAx] integralRect p (matSub l (matMul (matMul l Q τ π σ) P τ σ π) τ π) τ π :=
    integralRect_matAdd p l (matNeg (matMul (matMul l Q τ π σ) P τ σ π) τ π) τ π hp
      hn.andE₂.andE₁ (integralRect_matNeg p _ τ π hp
        (integralRect_matMul p (matMul l Q τ π σ) P τ σ π hp
          (integralRect_matMul p l Q τ π σ hp hn.andE₂.andE₁ hQInt) hPInt))
  have hB'Int : Γ ⊢[PRAAx] integralRect p B' π π :=
    integralRect_vcatMat p P _ σ τ π hPInt hL2Int
  have hPQ : Γ ⊢[PRAAx] matEq (matMul P Q σ π σ) (identityMat σ) σ σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose Fprim π σ) J Q σ π π σ
    have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc J Jinv (transpose r σ π) π π π σ)
    have p3 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left (transpose r σ π) π π σ hJJinv)
      (matMul_id_left (transpose r σ π) π σ)
    have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (transpose_matMul r Fprim σ π σ))
      (transpose_congr_matEq hPrim.andE₂.andE₂)
    exact matEq_trans p1 (matEq_trans (matMul_congr_right (transpose Fprim π σ) σ π σ (matEq_trans p2 p3))
      (matEq_trans p4 (transpose_identityMat σ)))
  have hPn : Γ ⊢[PRAAx] matEq (matMul P n' σ π τ) (zeroMat σ τ) σ τ := by
    have hFprim : Γ ⊢[PRAAx] matEq Fprim (matMul F a π σ σ) π σ :=
      matEq_symm (colSat_inv_prim p F π σ hp hσπ hrank)
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left n' σ π τ
      (matMul_congr_left J σ π π (matEq_trans (transpose_congr_matEq hFprim) (transpose_matMul F a π σ σ)))
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left n' σ π τ (matMul_assoc (transpose a σ σ) (transpose F π σ) J σ σ π π)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose a σ σ) (matMul (transpose F π σ) J σ π π) n' σ σ π τ
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3 (matEq_trans
      (matMul_congr_right (transpose a σ σ) σ σ τ hFn) (matMul_zero_right σ σ τ (transpose a σ σ)))))
  have hLeft : Γ ⊢[PRAAx] matEq (matMul B' B π π π) (identityMat π) π π :=
    fromRows_mul_fromCols_eq_one P Q n' l π σ τ hPQ hPn hn.andE₂.andE₂
  have hRight := (matMul_eq_one_comm p B' B π hp hLeft).andE₂.andE₂
  exact .andI hBInt (.andI hB'Int (.andI hRight hLeft))

/-- Orthogonal complement representation (`LatticeCovolumes.exists_mulVec_eq_of_orthogonal`):
if `nᵀ J X = 0` under the hypotheses of `orthBasis_unimodular` and `Jᵀ = J`, then `X` lies in the
`ℤ_(p)`-span of `colSatPrim F` (and hence in the rational column span of `F`):
`colSatPrim * (colSatLeftInv * X) = X` and `F * (colSatInv * colSatLeftInv * X) = X`. -/
theorem exists_mulVec_eq_of_orthogonal (p J Jinv F n' l X σ τ b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J (σ + τ) (σ + τ)) J (σ + τ) (σ + τ))
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (σ + τ))
    (hrank : Γ ⊢[PRAAx] hasFullColRank p F (σ + τ) σ)
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (σ + τ) τ)
    (hFn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose F (σ + τ) σ) J σ (σ + τ) (σ + τ))
      n' σ (σ + τ) τ) (zeroMat σ τ) σ τ)
    (hnX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose n' (σ + τ) τ) J τ (σ + τ) (σ + τ))
      X τ (σ + τ) b) (zeroMat τ b) τ b) :
    let π := σ + τ
    Γ ⊢[PRAAx]
      matEq (matMul (colSatPrim p F π σ) (matMul (colSatLeftInv p F π σ) X σ π b) π σ b) X π b ⋏
      matEq (matMul F (matMul (colSatInv p F π σ) (matMul (colSatLeftInv p F π σ) X σ π b) σ σ b) π σ b)
        X π b := by
  intro π
  let B := orthBasisMat p Jinv F n' σ τ
  let B' := orthBasisInv p J Jinv F l σ τ
  let Fprim := colSatPrim p F π σ
  let r := colSatLeftInv p F π σ
  let a := colSatInv p F π σ
  let P := matMul (transpose Fprim π σ) J σ π π
  let Q := matMul Jinv (transpose r σ π) π π σ
  let L2 := matSub l (matMul (matMul l Q τ π σ) P τ σ π) τ π
  have hσπ : Γ ⊢[PRAAx] le σ π := ipra_le_add_right σ τ
  have hUnim := orthBasis_unimodular p J Jinv F n' l σ τ hp hJ hrank hn hFn
  have hBB' := hUnim.andE₂.andE₂.andE₁
  have hJJinv := hJ.andE₂.andE₂.andE₁
  have hJinvJ := hJ.andE₂.andE₂.andE₂
  -- `Jinv * (B * B')ᵀ * J = I_π` and look at `(B * B')ᵀ = B'ᵀ * Bᵀ = [Pᵀ | L2ᵀ] * [Qᵀ; n'ᵀ]`
  have hJinv_T_J : Γ ⊢[PRAAx] matEq
      (matMul (matMul Jinv (transpose (matMul B B' π π π) π π) π π π) J π π π)
      (identityMat π) π π :=
    matEq_trans (matMul_congr_left J π π π
        (matMul_congr_right Jinv π π π (matEq_trans (transpose_congr_matEq hBB') (transpose_identityMat π))))
      (matEq_trans (matMul_congr_left J π π π (matMul_id_right Jinv π π)) hJinvJ)
  -- `Bᵀ * J * X = [Qᵀ * J * X; n'ᵀ * J * X] = [r * X; 0]` since `Qᵀ J = r Jinvᵀ J = r (J⁻¹)ᵀ J` ->
  -- WAIT: note `(Jinv)ᵀ = Jinv` because `Jᵀ = J` and `J * Jinv = I_π ⇒ Jinvᵀ * J = I_π ⇒ Jinvᵀ = Jinv`!
  have hJinvSym : Γ ⊢[PRAAx] matEq (transpose Jinv π π) Jinv π π := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_congr_matEq hJinvJ) (transpose_identityMat π)
    have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul Jinv J π π π)
      (matMul_congr_left (transpose Jinv π π) π π π hJsym)
    exact matEq_symm (matInv_unique J Jinv (transpose Jinv π π) π hJinvJ (matEq_trans (matEq_symm t2) t1))
  have hQTX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Q π σ) J σ π π) X σ π b)
      (matMul r X σ π b) σ b := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left J σ π π (matEq_trans (transpose_matMul Jinv (transpose r σ π) π π σ)
      (matMul_congr_left (transpose Jinv π π) σ π π (transpose_transpose r σ π)))
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left J σ π π (matMul_congr_right r σ π π hJinvSym)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc r Jinv J σ π π π
    have q4 : Γ ⊢[PRAAx] matEq (matMul (transpose Q π σ) J σ π π) r σ π :=
      matEq_trans q1 (matEq_trans q2 (matEq_trans q3
        (matEq_trans (matMul_congr_right r σ π π hJinvJ) (matMul_id_right r σ π))))
    exact matMul_congr_left X σ π b q4
  have hBTJX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose B π π) J π π π) X π π b)
      (vcatMat (matMul r X σ π b) (zeroMat τ b) σ τ b) π b := by
    have b1 : Γ ⊢[PRAAx] _ := matMul_congr_left X π π b
      (matEq_trans (matMul_congr_left J π π π (transpose_hcatMat Q n' π σ τ))
        (matMul_vcat_left (transpose Q π σ) (transpose n' π τ) J σ τ π π))
    have b2 : Γ ⊢[PRAAx] _ := matMul_vcat_left (matMul (transpose Q π σ) J σ π π)
      (matMul (transpose n' π τ) J τ π π) X σ τ π b
    exact matEq_trans b1 (matEq_trans b2 (matEq_vcatMat hQTX hnX))
  have hJinvPT : Γ ⊢[PRAAx] matEq (matMul Jinv (transpose P σ π) π π σ) Fprim π σ := by
    have p1 : Γ ⊢[PRAAx] _ := transpose_matMul (transpose Fprim π σ) J σ π π
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_left (transpose (transpose Fprim π σ) σ π) π π σ hJsym
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right J π π σ (transpose_transpose Fprim π σ)
    have p4 : Γ ⊢[PRAAx] _ := matMul_congr_right Jinv π π σ (matEq_trans p1 (matEq_trans p2 p3))
    have p5 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Jinv J Fprim π π π σ)
    exact matEq_trans p4 (matEq_trans p5 (matEq_trans (matMul_congr_left Fprim π π σ hJinvJ) (matMul_id_left Fprim π σ)))
  have hFirst : Γ ⊢[PRAAx] matEq (matMul Fprim (matMul r X σ π b) π σ b) X π b := by
    have t1 : Γ ⊢[PRAAx] matEq (transpose (matMul B B' π π π) π π)
        (matMul (hcatMat (transpose P σ π) (transpose L2 τ π) π σ τ) (transpose B π π) π π π) π π :=
      matEq_trans (transpose_matMul B B' π π π)
        (matMul_congr_left (transpose B π π) π π π (transpose_vcatMat P L2 σ τ π))
    have t2 : Γ ⊢[PRAAx] matEq
        (matMul (matMul Jinv (transpose (matMul B B' π π π) π π) π π π) (matMul J X π π b) π π b)
        (matMul (matMul Jinv (hcatMat (transpose P σ π) (transpose L2 τ π) π σ τ) π π π)
          (matMul (transpose B π π) (matMul J X π π b) π π b) π π b) π b := by
      have c1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul J X π π b) π π b
        (matMul_congr_right Jinv π π π t1)
      have c2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_congr_left (matMul J X π π b) π π b
        (matMul_assoc Jinv (hcatMat (transpose P σ π) (transpose L2 τ π) π σ τ) (transpose B π π) π π π π))
      have c3 : Γ ⊢[PRAAx] _ := matMul_assoc
        (matMul Jinv (hcatMat (transpose P σ π) (transpose L2 τ π) π σ τ) π π π)
        (transpose B π π) (matMul J X π π b) π π π b
      exact matEq_trans c1 (matEq_trans c2 c3)
    have t3 : Γ ⊢[PRAAx] matEq (matMul Jinv (hcatMat (transpose P σ π) (transpose L2 τ π) π σ τ) π π π)
        (hcatMat Fprim (matMul Jinv (transpose L2 τ π) π π τ) π σ τ) π π :=
      matEq_trans (matMul_hcat_right Jinv (transpose P σ π) (transpose L2 τ π) π π σ τ)
        (matEq_hcatMat hJinvPT (matEq_refl (matMul Jinv (transpose L2 τ π) π π τ) π τ))
    have t4 : Γ ⊢[PRAAx] matEq (matMul (transpose B π π) (matMul J X π π b) π π b)
        (vcatMat (matMul r X σ π b) (zeroMat τ b) σ τ b) π b :=
      matEq_trans (matEq_symm (matMul_assoc (transpose B π π) J X π π π b)) hBTJX
    have t5 : Γ ⊢[PRAAx] matEq
        (matMul (hcatMat Fprim (matMul Jinv (transpose L2 τ π) π π τ) π σ τ)
          (vcatMat (matMul r X σ π b) (zeroMat τ b) σ τ b) π π b)
        (matMul Fprim (matMul r X σ π b) π σ b) π b :=
      matEq_trans (matMul_hcat_vcat Fprim (matMul Jinv (transpose L2 τ π) π π τ)
          (matMul r X σ π b) (zeroMat τ b) π σ τ b)
        (matEq_trans (matAdd_congr_matEq (matEq_refl (matMul Fprim (matMul r X σ π b) π σ b) π b)
            (matMul_zero_right π τ b (matMul Jinv (transpose L2 τ π) π π τ)))
          (matAdd_zero_right (matMul Fprim (matMul r X σ π b) π σ b) π b))
    have tL : Γ ⊢[PRAAx] matEq
        (matMul (matMul Jinv (transpose (matMul B B' π π π) π π) π π π) (matMul J X π π b) π π b)
        X π b :=
      matEq_trans (matEq_symm (matMul_assoc
          (matMul Jinv (transpose (matMul B B' π π π) π π) π π π) J X π π π b))
        (matEq_trans (matMul_congr_left X π π b hJinv_T_J) (matMul_id_left X π b))
    have tR : Γ ⊢[PRAAx] matEq
        (matMul (matMul Jinv (transpose (matMul B B' π π π) π π) π π π) (matMul J X π π b) π π b)
        (matMul Fprim (matMul r X σ π b) π σ b) π b :=
      matEq_trans t2 (matEq_trans
        (matEq_trans
          (matMul_congr_left (matMul (transpose B π π) (matMul J X π π b) π π b) π π b t3)
          (matMul_congr_right (hcatMat Fprim (matMul Jinv (transpose L2 τ π) π π τ) π σ τ) π π b t4))
        t5)
    exact matEq_symm (matEq_trans (matEq_symm tL) tR)
  have hSecond : Γ ⊢[PRAAx] matEq (matMul F (matMul a (matMul r X σ π b) σ σ b) π σ b) X π b := by
    have s1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc F a (matMul r X σ π b) π σ σ b)
    have s2 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul r X σ π b) π σ b
      (colSat_inv_prim p F π σ hp hσπ hrank)
    exact matEq_trans s1 (matEq_trans s2 hFirst)
  exact .andI hFirst hSecond

end LeanProofs.IPRA.Analysis.RationalLocalJacobi


