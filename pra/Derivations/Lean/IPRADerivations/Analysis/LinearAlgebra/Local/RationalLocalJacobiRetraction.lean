import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi

/-!
# Complementary-Lattice Jacobi Discriminants and Isotropic Retraction Stabilization

Companion module to `RationalLocalJacobi` (outside `GRH/`) formalizing the constructive iPRA
analogues of:
- `LatticeCovolumes.one_add_fromRows_mul_fromCols_eq`,
  `LatticeCovolumes.genIndex_det_orthogonal_mul_submoduleIndex_sq`, and
  `LatticeCovolumes.Filling.jacobi_perp_discriminant`: exact `p`-adic complementary-lattice
  discriminant identities (`perpBorderForm`, `perpMat`, `jacobi_basis_tri_eq`,
  `jacobi_perp_discriminant`, `jacobi_perp_discriminant_of_det_nz`);
- `LatticeCovolumes.Filling.jacobi_retracted`: isotropic retraction (`dualRetractionCols`,
  `exists_integral_dual_retraction`, `retractProj`, `retractCols`), retraction Gram preservation
  (`gram_retract`, `gram_retract_border`), preimage valuation monotonicity under retraction
  (`colSatVal_retracted_le_stabilized`), orthogonal span preservation
  (`span_retracted_of_span_wide`), and the stabilized Jacobi identity (`jacobi_retracted`,
  `jacobi_retracted_val_upper`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalLocalJacobiRetraction

open_ipra
open LeanProofs.IPRA (one two add_zero zero_add add_comm add_assoc eq_add_of_le le_antisymm le_trans)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply subst_add subst_multiply)
open RationalAlgebra (multiply_commutative multiply_associative)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalDivision (divide subtract reciprocal subst_reciprocal reciprocal_nonzero
  multiply_reciprocal_right multiply_one_right add_zero_right rationalEq_of_eq rationalEq_refl
  rationalEq_symm rationalEq_trans rationalEq_recode rationalEq_multiply_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalPrimeValuation (nonzero subst_nonzero value subst_value congr_value value_multiply
  value_power)
open RationalPrimeValuationOrder (value_one value_reciprocal zle_refl zle_trans zle_congr
  zle_add zle_neg nonzero_of_rationalEq)
open RationalMatrixAlgebra (identityMat subst_identityMat unimodular unimodular_det_unit integralRect
  integralRect_matMul integralRect_identityMat integralMatrix_of_integralRect subst_integralRect
  matEq matEq_refl matEq_symm matEq_trans matEq_congr subst_matEq
  matMul matMul_congr matMul_congr_left matMul_congr_right matMul_assoc
  matMul_id_left matMul_id_right subst_matMul
  determinant_congr determinant_congr_matEq determinant_matMul determinant_identityMat)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalBlockMatrices (subMat subst_subMat hcatMat subst_hcatMat integralRect_hcatMat
  vcatMat subst_vcatMat integralRect_vcatMat blockDiagMat subst_blockDiagMat
  blockDiagMat_mul determinant_blockDiag)
open RationalBlockTriangular (zeroMat subst_zeroMat integralRect_zeroMat matNeg subst_matNeg
  integralRect_matNeg matNeg_congr_matEq matAdd subst_matAdd integralRect_matAdd matAdd_congr_matEq
  matAdd_comm matAdd_assoc matAdd_zero_left matAdd_zero_right matAdd_neg_cancel
  matEq_hcatMat matEq_vcatMat matEq_blockDiagMat matMul_zero_left matMul_zero_right
  matMul_vcat_left matMul_hcat_vcat
  blockLowerTri subst_blockLowerTri blockUpperTri subst_blockUpperTri
  determinant_blockLowerTri determinant_blockUpperTri determinant_transpose
  transpose_zeroMat transpose_identityMat transpose_vcatMat transpose_hcatMat)
open RationalBlockPartitions (blocks block_rows)
open RationalBlockRank (sylvester)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_zero_right
  matSub_zero_left matSub_self matAdd_sub_cancel matMul_sub_left matMul_sub_right
  transpose_matSub transpose_scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right scaleMat_scaleMat scaleMat_one integralRect_scaleMat determinant_scaleMat)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag hasFullColRank subst_hasFullColRank)
open RationalLocalOptimalCarry (integralRect_transpose transpose_congr_matEq transpose_transpose
  transpose_matMul)
open RationalLocalDefect (matEq_subMat matEq_vcat_subMat matMul_subMat_rows matMul_subMat_cols
  matEq_identityMat_blockDiag matEq_subMat_vcat_top matEq_subMat_vcat_bot matEq_subMat_hcat_left)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right
  scaleMat_add scaleMat_neg)
open RationalLocalJacobi (subMat_congr integralRect_dim_congr matEq_of_eq subMat_subMat
  matEq_subMat_identityMat det_val_mul_right det_val_split_mul matEq_dim_congr matMul_eq_one_comm
  matEq_blocks blocks_mul_blocks blocks_add_blocks matMul_vcat_hcat_blocks transpose_blocks
  val_determinant_scaleMat_id hcatMat_zeroMat vcatMat_zeroMat borderedGram subst_borderedGram
  det_wide_gram_border det_wide_gram_border_val isPrimitiveCols subst_isPrimitiveCols
  colSatPrim subst_colSatPrim colSatLeftInv subst_colSatLeftInv colSatFactor subst_colSatFactor
  colSatInv subst_colSatInv colSatVal subst_colSatVal colSatPrim_integral colSat_prim_isPrimitive
  colSat_factorization colSatFactor_det_val colSatInv_det_val colSat_inv_prim colSat_preimage_iff
  hasFullColRank_of_bordered_gram_nz fromRows_mul_fromCols_eq_one orthBasisMat subst_orthBasisMat
  orthBasisInv subst_orthBasisInv orthBasis_unimodular exists_mulVec_eq_of_orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private Arithmetic, `ZT`, `matNeg`, and `scaleMat` Helpers -/

private theorem ipra_zero_add (b : PTm n) : Γ ⊢[PRAAx] zero + b ≐ b := zero_add b
private theorem ipra_add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a := add_zero a
private theorem ipra_le_add_right (a b : PTm n) : Γ ⊢[PRAAx] le a (a + b) :=
  LeanProofs.IPRA.le_add_right a b
private theorem ipra_le_add_left (a b : PTm n) : Γ ⊢[PRAAx] le a (b + a) :=
  LeanProofs.IPRA.le_add_left a b

private theorem zt_eq_refl (u : ZT n) : Γ ⊢[PRAAx] u.eq u := ZT.derive rfl
private theorem zt_eq_symm {u v : ZT n} (h : Γ ⊢[PRAAx] u.eq v) : Γ ⊢[PRAAx] v.eq u :=
  ZT.derive (ZT.toZ_eq h).symm
private theorem zt_eq_trans {u v w : ZT n} (h₁ : Γ ⊢[PRAAx] u.eq v) (h₂ : Γ ⊢[PRAAx] v.eq w) :
    Γ ⊢[PRAAx] u.eq w :=
  ZT.derive ((ZT.toZ_eq h₁).trans (ZT.toZ_eq h₂))

private theorem zt_two_mul_add (u : ZT n) : Γ ⊢[PRAAx] (ZT.ofNat two * u).eq (u + u) := by
  refine ZT.derive ?_
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, ZT.toZ_add, two, one,
    LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero, map_add, map_one, map_zero]
  ring

private theorem integralRect_matSub (p A B M N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p (matSub A B M N) M N :=
  integralRect_matAdd p A (matNeg B M N) M N hp hA (integralRect_matNeg p B M N hp hB)

private theorem matNeg_matNeg (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (matNeg A M N) M N) A M N := by
  have h1 : Γ ⊢[PRAAx] matEq (matAdd (matNeg A M N) (matNeg (matNeg A M N) M N) M N)
      (zeroMat M N) M N := matAdd_neg_cancel (matNeg A M N) M N
  have hCancel : Γ ⊢[PRAAx] matEq
      (matAdd A (matAdd (matNeg A M N) (matNeg (matNeg A M N) M N) M N) M N)
      (matNeg (matNeg A M N) M N) M N := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_symm (matAdd_assoc A (matNeg A M N) (matNeg (matNeg A M N) M N) M N)
    have p2 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matAdd_neg_cancel A M N)
      (matEq_refl (matNeg (matNeg A M N) M N) M N)
    have p3 : Γ ⊢[PRAAx] _ := matAdd_zero_left (matNeg (matNeg A M N) M N) M N
    exact matEq_trans p1 (matEq_trans p2 p3)
  have hAzero : Γ ⊢[PRAAx] matEq
      (matAdd A (matAdd (matNeg A M N) (matNeg (matNeg A M N) M N) M N) M N) A M N :=
    matEq_trans (matAdd_congr_matEq (matEq_refl A M N) h1) (matAdd_zero_right A M N)
  exact matEq_trans (matEq_symm hCancel) hAzero

private theorem matSub_matNeg (A B M N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub A (matNeg B M N) M N) (matAdd A B M N) M N :=
  matAdd_congr_matEq (matEq_refl A M N) (matNeg_matNeg B M N)

private theorem scaleMat_id_mul_inv (c ρ : PTm n) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat c (identityMat ρ) ρ ρ)
        (scaleMat (reciprocal c) (identityMat ρ) ρ ρ) ρ ρ ρ)
      (identityMat ρ) ρ ρ := by
  have p1 : Γ ⊢[PRAAx] _ := scaleMat_mul_left (reciprocal c) (scaleMat c (identityMat ρ) ρ ρ)
    (identityMat ρ) ρ ρ ρ
  have p2 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq (rationalEq_refl (reciprocal c))
    (matMul_id_right (scaleMat c (identityMat ρ) ρ ρ) ρ ρ)
  have p3 : Γ ⊢[PRAAx] _ := scaleMat_scaleMat (reciprocal c) c (identityMat ρ) ρ ρ
  have p4 : Γ ⊢[PRAAx] _ := scaleMat_congr_matEq
    (rationalEq_of_eq ((multiply_commutative (reciprocal c) c).eqTrans (multiply_reciprocal_right c hc)))
    (matEq_refl (identityMat ρ) ρ ρ)
  have p5 : Γ ⊢[PRAAx] _ := scaleMat_one (identityMat ρ) ρ ρ
  exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_trans p4 p5)))

/-! ## Section 1: Complementary-Lattice Jacobi Discriminant -/

/-- Perturbed bilinear/Hermitian form `J + c⁻¹ · J P Pᵀ J` on `π × π`. -/
def perpBorderForm (J P c π ρ : PTm n) : PTm n :=
  matAdd J
    (scaleMat (reciprocal c) (matMul (matMul J P π π ρ) (matMul (transpose P π ρ) J ρ π π) π ρ π) π π)
    π π

/-- Complementary-lattice Hermitian Gram matrix `n'ᵀ · (J + c⁻¹ · J P Pᵀ J) · n'` on `τ × τ`. -/
def perpMat (J P n' c π τ ρ : PTm n) : PTm n :=
  matMul (matMul (transpose n' π τ) (perpBorderForm J P c π ρ) τ π π) n' τ π τ

@[simp] theorem subst_perpBorderForm {m : ℕ} (τ_sub : Fin n → PTm m) (J P c π ρ : PTm n) :
    Syn.subst τ_sub (perpBorderForm J P c π ρ) =
      perpBorderForm (Syn.subst τ_sub J) (Syn.subst τ_sub P) (Syn.subst τ_sub c)
        (Syn.subst τ_sub π) (Syn.subst τ_sub ρ) := by
  simp only [perpBorderForm, subst_matAdd, subst_scaleMat, subst_reciprocal, subst_matMul, subst_transpose]

@[simp] theorem subst_perpMat {m : ℕ} (τ_sub : Fin n → PTm m) (J P n' c π τ ρ : PTm n) :
    Syn.subst τ_sub (perpMat J P n' c π τ ρ) =
      perpMat (Syn.subst τ_sub J) (Syn.subst τ_sub P) (Syn.subst τ_sub n')
        (Syn.subst τ_sub c) (Syn.subst τ_sub π) (Syn.subst τ_sub τ) (Syn.subst τ_sub ρ) := by
  simp only [perpMat, subst_matMul, subst_transpose, subst_perpBorderForm]

/-- `LatticeCovolumes.one_add_fromRows_mul_fromCols_eq`:
with `P_row := (F * a)ᵀ * J` and `P_row * Q = I_σ`,
`I_{σ+ρ} + Y * X = blockLowerTri aᵀ C I_ρ * borderedGram J F P c * blockDiagMat a (c⁻¹ • I_ρ)`. -/
theorem one_add_fromRows_mul_fromCols_eq (J Jinv F a Q P c π σ ρ : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hJinvJ : Γ ⊢[PRAAx] matEq (matMul Jinv J π π π) (identityMat π) π π)
    (hPQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (matMul F a π σ σ) π σ) J σ π π) Q σ π σ)
      (identityMat σ) σ σ)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    let P_row := matMul (transpose (matMul F a π σ σ) π σ) J σ π π
    let PtJ := matMul (transpose P π ρ) J ρ π π
    let X := hcatMat (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ)
      (scaleMat (reciprocal c) P π ρ) π σ ρ
    let Y := vcatMat P_row (matMul PtJ (matSub (identityMat π) (matMul Q P_row π σ π) π π) ρ π π) σ ρ π
    let C := matNeg (matMul (matMul PtJ Q ρ π σ) (transpose a σ σ) ρ σ σ) ρ σ
    Γ ⊢[PRAAx] matEq
      (matAdd (identityMat (σ + ρ)) (matMul Y X (σ + ρ) π (σ + ρ)) (σ + ρ) (σ + ρ))
      (matMul
        (matMul (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ)
          (borderedGram J F P c π σ ρ) (σ + ρ) (σ + ρ) (σ + ρ))
        (blockDiagMat a (scaleMat (reciprocal c) (identityMat ρ) ρ ρ) σ ρ)
        (σ + ρ) (σ + ρ) (σ + ρ))
      (σ + ρ) (σ + ρ) := by
  intro P_row PtJ X Y C
  let Z := hcatMat F P π σ ρ
  let G11 := matMul (matMul (transpose F π σ) J σ π π) F σ π σ
  let G12 := matMul (matMul (transpose F π σ) J σ π π) P σ π ρ
  let G21 := matMul PtJ F ρ π σ
  let G22_raw := matMul PtJ P ρ π ρ
  let Cρ := scaleMat (reciprocal c) (identityMat ρ) ρ ρ
  let Kρ := scaleMat c (identityMat ρ) ρ ρ
  let IminusQP := matSub (identityMat π) (matMul Q P_row π σ π) π π
  have hPu : Γ ⊢[PRAAx] matEq (matMul Jinv (transpose P_row σ π) π π σ) (matMul F a π σ σ) π σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_right Jinv π π σ
      (matEq_trans (transpose_matMul (transpose (matMul F a π σ σ) π σ) J σ π π)
        (matEq_trans (matMul_congr_left (transpose (transpose (matMul F a π σ σ) π σ) σ π) π π σ hJsym)
          (matMul_congr_right J π π σ (transpose_transpose (matMul F a π σ σ) π σ))))
    have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc Jinv J (matMul F a π σ σ) π π π σ)
    exact matEq_trans p1 (matEq_trans p2
      (matEq_trans (matMul_congr_left (matMul F a π σ σ) π π σ hJinvJ)
        (matMul_id_left (matMul F a π σ σ) π σ)))
  have hP_Fa : Γ ⊢[PRAAx] matEq (matMul P_row (matMul F a π σ σ) σ π σ)
      (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ) σ σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul F a π σ σ) σ π σ
      (matEq_trans (matMul_congr_left J σ π π (transpose_matMul F a π σ σ))
        (matMul_assoc (transpose a σ σ) (transpose F π σ) J σ σ π π))
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose a σ σ) (matMul (transpose F π σ) J σ π π)
      (matMul F a π σ σ) σ σ π σ
    have p3 : Γ ⊢[PRAAx] _ := matMul_congr_right (transpose a σ σ) σ σ σ
      (matEq_symm (matMul_assoc (matMul (transpose F π σ) J σ π π) F a σ π σ σ))
    have p4 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (transpose a σ σ) G11 a σ σ σ σ)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 p4))
  have hP_P : Γ ⊢[PRAAx] matEq (matMul P_row P σ π ρ) (matMul (transpose a σ σ) G12 σ σ ρ) σ ρ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left P σ π ρ
      (matEq_trans (matMul_congr_left J σ π π (transpose_matMul F a π σ σ))
        (matMul_assoc (transpose a σ σ) (transpose F π σ) J σ σ π π))
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose a σ σ) (matMul (transpose F π σ) J σ π π) P σ σ π ρ
    exact matEq_trans p1 p2
  have hIminusQ : Γ ⊢[PRAAx] matEq (matMul IminusQP Q π π σ) (zeroMat π σ) π σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_sub_left (identityMat π) (matMul Q P_row π σ π) Q π π σ
    have p2 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_assoc Q P_row Q π σ π σ)
      (matEq_trans (matMul_congr_right Q π σ σ hPQ) (matMul_id_right Q π σ))
    exact matEq_trans p1 (matEq_trans (matSub_congr_matEq (matMul_id_left Q π σ) p2) (matSub_self Q π σ))
  have hL11 : Γ ⊢[PRAAx] matEq
      (matAdd (identityMat σ) (matMul P_row (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) σ π σ) σ σ)
      (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ) σ σ := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_right P_row σ π σ (matSub_congr_matEq hPu (matEq_refl Q π σ))
    have q2 : Γ ⊢[PRAAx] _ := matMul_sub_right P_row (matMul F a π σ σ) Q σ π σ
    have q3 : Γ ⊢[PRAAx] _ := matSub_congr_matEq hP_Fa hPQ
    have q4 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (identityMat σ) σ σ)
      (matEq_trans q1 (matEq_trans q2 q3))
    have q5 : Γ ⊢[PRAAx] _ := matAdd_comm (identityMat σ)
      (matSub (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ) (identityMat σ) σ σ) σ σ
    exact matEq_trans q4 (matEq_trans q5 (matAdd_sub_cancel _ (identityMat σ) σ σ))
  have hL12 : Γ ⊢[PRAAx] matEq
      (matAdd (zeroMat σ ρ) (matMul P_row (scaleMat (reciprocal c) P π ρ) σ π ρ) σ ρ)
      (matMul (matMul (transpose a σ σ) G12 σ σ ρ) Cρ σ ρ ρ) σ ρ := by
    have qL : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_zero_left (matMul P_row (scaleMat (reciprocal c) P π ρ) σ π ρ) σ ρ)
      (matEq_trans (scaleMat_mul_left (reciprocal c) P_row P σ π ρ)
        (scaleMat_congr_matEq (rationalEq_refl (reciprocal c)) hP_P))
    have qR : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose a σ σ) G12 σ σ ρ) Cρ σ ρ ρ)
        (scaleMat (reciprocal c) (matMul (transpose a σ σ) G12 σ σ ρ) σ ρ) σ ρ :=
      matEq_trans (scaleMat_mul_left (reciprocal c) (matMul (transpose a σ σ) G12 σ σ ρ) (identityMat ρ) σ ρ ρ)
        (scaleMat_congr_matEq (rationalEq_refl (reciprocal c))
          (matMul_id_right (matMul (transpose a σ σ) G12 σ σ ρ) σ ρ))
    exact matEq_trans qL (matEq_symm qR)
  have hPTJ_Iminus_G12 : Γ ⊢[PRAAx] matEq
      (matMul (matMul PtJ IminusQP ρ π π) P ρ π ρ)
      (matAdd (matMul C G12 ρ σ ρ) G22_raw ρ ρ) ρ ρ := by
    have s1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_assoc PtJ IminusQP P ρ π π ρ)
      (matMul_congr_right PtJ ρ π ρ
        (matEq_trans (matMul_sub_left (identityMat π) (matMul Q P_row π σ π) P π π ρ)
          (matSub_congr_matEq (matMul_id_left P π ρ)
            (matEq_trans (matMul_assoc Q P_row P π σ π ρ) (matMul_congr_right Q π σ ρ hP_P)))))
    have s2 : Γ ⊢[PRAAx] _ := matMul_sub_right PtJ P (matMul Q (matMul (transpose a σ σ) G12 σ σ ρ) π σ ρ) ρ π ρ
    have s3 : Γ ⊢[PRAAx] matEq
        (matMul PtJ (matMul Q (matMul (transpose a σ σ) G12 σ σ ρ) π σ ρ) ρ π ρ)
        (matMul (matNeg C ρ σ) G12 ρ σ ρ) ρ ρ := by
      have k1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc PtJ Q (matMul (transpose a σ σ) G12 σ σ ρ) ρ π σ ρ)
      have k2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul PtJ Q ρ π σ) (transpose a σ σ) G12 ρ σ σ ρ)
      have k3 : Γ ⊢[PRAAx] _ := matMul_congr_left G12 ρ σ ρ
        (matEq_symm (matNeg_matNeg (matMul (matMul PtJ Q ρ π σ) (transpose a σ σ) ρ σ σ) ρ σ))
      exact matEq_trans k1 (matEq_trans k2 k3)
    have s4 : Γ ⊢[PRAAx] _ := matSub_congr_matEq (matEq_refl G22_raw ρ ρ)
      (matEq_trans s3 (matMul_neg_left C G12 ρ σ ρ))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s4
      (matEq_trans (matSub_matNeg G22_raw (matMul C G12 ρ σ ρ) ρ ρ)
        (matAdd_comm G22_raw (matMul C G12 ρ σ ρ) ρ ρ))))
  have hL21 : Γ ⊢[PRAAx] matEq
      (matAdd (zeroMat ρ σ) (matMul (matMul PtJ IminusQP ρ π π)
        (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) ρ π σ) ρ σ)
      (matMul (matAdd (matMul C G11 ρ σ σ) G21 ρ σ) a ρ σ σ) ρ σ := by
    have s1 : Γ ⊢[PRAAx] _ := matAdd_zero_left (matMul (matMul PtJ IminusQP ρ π π)
      (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) ρ π σ) ρ σ
    have s2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul PtJ IminusQP ρ π π) ρ π σ
      (matSub_congr_matEq hPu (matEq_refl Q π σ))
    have s3 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_assoc PtJ IminusQP (matSub (matMul F a π σ σ) Q π σ) ρ π π σ)
      (matMul_congr_right PtJ ρ π σ (matEq_trans (matMul_sub_right IminusQP (matMul F a π σ σ) Q π π σ)
        (matEq_trans (matSub_congr_matEq (matEq_refl _ π σ) hIminusQ) (matSub_zero_right _ π σ))))
    have s4 : Γ ⊢[PRAAx] _ := matMul_congr_right PtJ ρ π σ
      (matEq_trans (matMul_sub_left (identityMat π) (matMul Q P_row π σ π) (matMul F a π σ σ) π π σ)
        (matSub_congr_matEq (matMul_id_left (matMul F a π σ σ) π σ)
          (matEq_trans (matMul_assoc Q P_row (matMul F a π σ σ) π σ π σ)
            (matMul_congr_right Q π σ σ hP_Fa))))
    have s5 : Γ ⊢[PRAAx] _ := matMul_sub_right PtJ (matMul F a π σ σ)
      (matMul Q (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ) π σ σ) ρ π σ
    have s6a : Γ ⊢[PRAAx] matEq (matMul PtJ (matMul F a π σ σ) ρ π σ) (matMul G21 a ρ σ σ) ρ σ :=
      matEq_symm (matMul_assoc PtJ F a ρ π σ σ)
    have s6b : Γ ⊢[PRAAx] matEq
        (matMul PtJ (matMul Q (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ) π σ σ) ρ π σ)
        (matMul (matNeg C ρ σ) (matMul G11 a σ σ σ) ρ σ σ) ρ σ := by
      have k1 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc PtJ Q
        (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ) ρ π σ σ)
      have k2 : Γ ⊢[PRAAx] _ := matMul_congr_right (matMul PtJ Q ρ π σ) ρ σ σ
        (matMul_assoc (transpose a σ σ) G11 a σ σ σ σ)
      have k3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (matMul PtJ Q ρ π σ) (transpose a σ σ)
        (matMul G11 a σ σ σ) ρ σ σ σ)
      have k4 : Γ ⊢[PRAAx] _ := matMul_congr_left (matMul G11 a σ σ σ) ρ σ σ
        (matEq_symm (matNeg_matNeg (matMul (matMul PtJ Q ρ π σ) (transpose a σ σ) ρ σ σ) ρ σ))
      exact matEq_trans k1 (matEq_trans k2 (matEq_trans k3 k4))
    have s7 : Γ ⊢[PRAAx] matEq
        (matSub (matMul G21 a ρ σ σ) (matMul (matNeg C ρ σ) (matMul G11 a σ σ σ) ρ σ σ) ρ σ)
        (matMul (matAdd (matMul C G11 ρ σ σ) G21 ρ σ) a ρ σ σ) ρ σ :=
      matEq_trans (matSub_congr_matEq (matEq_refl (matMul G21 a ρ σ σ) ρ σ)
          (matMul_neg_left C (matMul G11 a σ σ σ) ρ σ σ))
        (matEq_trans (matSub_matNeg (matMul G21 a ρ σ σ) (matMul C (matMul G11 a σ σ σ) ρ σ σ) ρ σ)
          (matEq_trans (matAdd_comm (matMul G21 a ρ σ σ) (matMul C (matMul G11 a σ σ σ) ρ σ σ) ρ σ)
            (matEq_trans (matAdd_congr_matEq (matEq_symm (matMul_assoc C G11 a ρ σ σ σ))
                (matEq_refl (matMul G21 a ρ σ σ) ρ σ))
              (matEq_symm (matMul_add_left (matMul C G11 ρ σ σ) G21 a ρ σ σ)))))
    exact matEq_trans s1 (matEq_trans s2 (matEq_trans s3 (matEq_trans s4 (matEq_trans s5
      (matEq_trans (matSub_congr_matEq s6a s6b) s7)))))
  have hL22 : Γ ⊢[PRAAx] matEq
      (matAdd (identityMat ρ) (matMul (matMul PtJ IminusQP ρ π π) (scaleMat (reciprocal c) P π ρ) ρ π ρ) ρ ρ)
      (matMul (matAdd (matMul C G12 ρ σ ρ) (matAdd G22_raw Kρ ρ ρ) ρ ρ) Cρ ρ ρ ρ) ρ ρ := by
    have qL : Γ ⊢[PRAAx] _ := matEq_trans
      (matAdd_congr_matEq (matEq_refl (identityMat ρ) ρ ρ)
        (matEq_trans (scaleMat_mul_left (reciprocal c) (matMul PtJ IminusQP ρ π π) P ρ π ρ)
          (scaleMat_congr_matEq (rationalEq_refl (reciprocal c)) hPTJ_Iminus_G12)))
      (matAdd_comm (identityMat ρ) (scaleMat (reciprocal c) (matAdd (matMul C G12 ρ σ ρ) G22_raw ρ ρ) ρ ρ) ρ ρ)
    have qR1 : Γ ⊢[PRAAx] _ := matMul_congr_left Cρ ρ ρ ρ
      (matEq_symm (matAdd_assoc (matMul C G12 ρ σ ρ) G22_raw Kρ ρ ρ))
    have qR2 : Γ ⊢[PRAAx] _ := matMul_add_left (matAdd (matMul C G12 ρ σ ρ) G22_raw ρ ρ) Kρ Cρ ρ ρ ρ
    have qR3 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_left (reciprocal c)
        (matAdd (matMul C G12 ρ σ ρ) G22_raw ρ ρ) (identityMat ρ) ρ ρ ρ)
      (scaleMat_congr_matEq (rationalEq_refl (reciprocal c))
        (matMul_id_right (matAdd (matMul C G12 ρ σ ρ) G22_raw ρ ρ) ρ ρ))
    exact matEq_trans qL (matEq_symm (matEq_trans qR1 (matEq_trans qR2
      (matAdd_congr_matEq qR3 (scaleMat_id_mul_inv c ρ hc)))))
  have hLHS : Γ ⊢[PRAAx] matEq
      (matAdd (identityMat (σ + ρ)) (matMul Y X (σ + ρ) π (σ + ρ)) (σ + ρ) (σ + ρ))
      (blocks
        (matAdd (identityMat σ) (matMul P_row (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) σ π σ) σ σ)
        (matAdd (zeroMat σ ρ) (matMul P_row (scaleMat (reciprocal c) P π ρ) σ π ρ) σ ρ)
        (matAdd (zeroMat ρ σ) (matMul (matMul PtJ IminusQP ρ π π)
          (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) ρ π σ) ρ σ)
        (matAdd (identityMat ρ) (matMul (matMul PtJ IminusQP ρ π π) (scaleMat (reciprocal c) P π ρ) ρ π ρ) ρ ρ)
        σ ρ σ ρ) (σ + ρ) (σ + ρ) :=
    matEq_trans (matAdd_congr_matEq
        (matEq_trans (matEq_identityMat_blockDiag σ ρ) (block_rows (identityMat σ) (identityMat ρ) σ ρ))
        (matMul_vcat_hcat_blocks P_row (matMul PtJ IminusQP ρ π π)
          (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) (scaleMat (reciprocal c) P π ρ)
          σ ρ π σ ρ))
      (blocks_add_blocks _ _ _ _ _ _ _ _ σ ρ σ ρ)
  have hGramBlocks : Γ ⊢[PRAAx] matEq (borderedGram J F P c π σ ρ)
      (blocks G11 G12 G21 (matAdd G22_raw Kρ ρ ρ) σ ρ σ ρ) (σ + ρ) (σ + ρ) := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left Z (σ + ρ) π (σ + ρ)
      (matEq_trans (matMul_congr_left J (σ + ρ) π π (transpose_hcatMat F P π σ ρ))
        (matMul_vcat_left (transpose F π σ) (transpose P π ρ) J σ ρ π π))
    have p2 : Γ ⊢[PRAAx] _ := matMul_vcat_hcat_blocks (matMul (transpose F π σ) J σ π π) PtJ F P σ ρ π σ ρ
    have p3 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matEq_trans p1 p2) (block_rows (zeroMat σ σ) Kρ σ ρ))
      (blocks_add_blocks G11 G12 G21 G22_raw (zeroMat σ σ) (zeroMat σ ρ) (zeroMat ρ σ) Kρ σ ρ σ ρ)
    exact matEq_trans p3 (matEq_blocks (matAdd_zero_right G11 σ σ) (matAdd_zero_right G12 σ ρ)
      (matAdd_zero_right G21 ρ σ) (matEq_refl (matAdd G22_raw Kρ ρ ρ) ρ ρ))
  have hRHS_step1 : Γ ⊢[PRAAx] matEq
      (matMul (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ) (borderedGram J F P c π σ ρ)
        (σ + ρ) (σ + ρ) (σ + ρ))
      (blocks
        (matMul (transpose a σ σ) G11 σ σ σ)
        (matMul (transpose a σ σ) G12 σ σ ρ)
        (matAdd (matMul C G11 ρ σ σ) G21 ρ σ)
        (matAdd (matMul C G12 ρ σ ρ) (matAdd G22_raw Kρ ρ ρ) ρ ρ)
        σ ρ σ ρ) (σ + ρ) (σ + ρ) := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_right (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ)
      (σ + ρ) (σ + ρ) (σ + ρ) hGramBlocks
    have p2 : Γ ⊢[PRAAx] _ := blocks_mul_blocks (transpose a σ σ) (zeroMat σ ρ) C (identityMat ρ)
      G11 G12 G21 (matAdd G22_raw Kρ ρ ρ) σ ρ σ ρ σ ρ
    have b11 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matEq_refl (matMul (transpose a σ σ) G11 σ σ σ) σ σ)
        (matMul_zero_left σ ρ σ G21)) (matAdd_zero_right (matMul (transpose a σ σ) G11 σ σ σ) σ σ)
    have b12 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matEq_refl (matMul (transpose a σ σ) G12 σ σ ρ) σ ρ)
        (matMul_zero_left σ ρ ρ (matAdd G22_raw Kρ ρ ρ)))
      (matAdd_zero_right (matMul (transpose a σ σ) G12 σ σ ρ) σ ρ)
    have b21 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matMul C G11 ρ σ σ) ρ σ) (matMul_id_left G21 ρ σ)
    have b22 : Γ ⊢[PRAAx] _ := matAdd_congr_matEq (matEq_refl (matMul C G12 ρ σ ρ) ρ ρ)
      (matMul_id_left (matAdd G22_raw Kρ ρ ρ) ρ ρ)
    exact matEq_trans p1 (matEq_trans p2 (matEq_blocks b11 b12 b21 b22))
  have hRHS : Γ ⊢[PRAAx] matEq
      (matMul (matMul (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ) (borderedGram J F P c π σ ρ)
        (σ + ρ) (σ + ρ) (σ + ρ)) (blockDiagMat a Cρ σ ρ) (σ + ρ) (σ + ρ) (σ + ρ))
      (blocks
        (matMul (matMul (transpose a σ σ) G11 σ σ σ) a σ σ σ)
        (matMul (matMul (transpose a σ σ) G12 σ σ ρ) Cρ σ ρ ρ)
        (matMul (matAdd (matMul C G11 ρ σ σ) G21 ρ σ) a ρ σ σ)
        (matMul (matAdd (matMul C G12 ρ σ ρ) (matAdd G22_raw Kρ ρ ρ) ρ ρ) Cρ ρ ρ ρ)
        σ ρ σ ρ) (σ + ρ) (σ + ρ) := by
    let M11 := matMul (transpose a σ σ) G11 σ σ σ
    let M12 := matMul (transpose a σ σ) G12 σ σ ρ
    let M21 := matAdd (matMul C G11 ρ σ σ) G21 ρ σ
    let M22 := matAdd (matMul C G12 ρ σ ρ) (matAdd G22_raw Kρ ρ ρ) ρ ρ
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left (blockDiagMat a Cρ σ ρ) (σ + ρ) (σ + ρ) (σ + ρ) hRHS_step1
    have p2 : Γ ⊢[PRAAx] _ := matMul_congr_right (blocks M11 M12 M21 M22 σ ρ σ ρ) (σ + ρ) (σ + ρ) (σ + ρ)
      (block_rows a Cρ σ ρ)
    have p3 : Γ ⊢[PRAAx] _ := blocks_mul_blocks M11 M12 M21 M22 a (zeroMat σ ρ) (zeroMat ρ σ) Cρ σ ρ σ ρ σ ρ
    have b11 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matEq_refl (matMul M11 a σ σ σ) σ σ)
        (matMul_zero_right σ ρ σ M12)) (matAdd_zero_right (matMul M11 a σ σ σ) σ σ)
    have b12 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matMul_zero_right σ σ ρ M11)
        (matEq_refl (matMul M12 Cρ σ ρ ρ) σ ρ)) (matAdd_zero_left (matMul M12 Cρ σ ρ ρ) σ ρ)
    have b21 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matEq_refl (matMul M21 a ρ σ σ) ρ σ)
        (matMul_zero_right ρ ρ σ M22)) (matAdd_zero_right (matMul M21 a ρ σ σ) ρ σ)
    have b22 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq (matMul_zero_right ρ σ ρ M21)
        (matEq_refl (matMul M22 Cρ ρ ρ ρ) ρ ρ)) (matAdd_zero_left (matMul M22 Cρ ρ ρ ρ) ρ ρ)
    exact matEq_trans p1 (matEq_trans p2 (matEq_trans p3 (matEq_blocks b11 b12 b21 b22)))
  exact matEq_trans hLHS (matEq_trans (matEq_blocks hL11 hL12 hL21 hL22) (matEq_symm hRHS))

/-- Basis change to block-upper-triangular form in `jacobi_perp_discriminant`:
with `H := J * (I_π + X * Y)` and `B := [Jinv * rᵀ | n']`,
`det(Bᵀ * H * B) = det(perpMat J P n' c π τ ρ)`. -/
theorem jacobi_basis_tri_eq (J Jinv F a r n' P c σ τ ρ : PTm n)
    (hJJinv : Γ ⊢[PRAAx] matEq (matMul J Jinv (σ + τ) (σ + τ) (σ + τ)) (identityMat (σ + τ)) (σ + τ) (σ + τ))
    (hPQ : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matMul F a (σ + τ) σ σ) (σ + τ) σ) J σ (σ + τ) (σ + τ))
        (matMul Jinv (transpose r σ (σ + τ)) (σ + τ) (σ + τ) σ) σ (σ + τ) σ)
      (identityMat σ) σ σ)
    (hPn : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matMul F a (σ + τ) σ σ) (σ + τ) σ) J σ (σ + τ) (σ + τ))
        n' σ (σ + τ) τ)
      (zeroMat σ τ) σ τ) :
    let π := σ + τ
    let P_row := matMul (transpose (matMul F a π σ σ) π σ) J σ π π
    let PtJ := matMul (transpose P π ρ) J ρ π π
    let Q := matMul Jinv (transpose r σ π) π π σ
    let B := hcatMat Q n' π σ τ
    let X := hcatMat (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ)
      (scaleMat (reciprocal c) P π ρ) π σ ρ
    let Y := vcatMat P_row (matMul PtJ (matSub (identityMat π) (matMul Q P_row π σ π) π π) ρ π π) σ ρ π
    let H := matMul J (matAdd (identityMat π) (matMul X Y π (σ + ρ) π) π π) π π π
    Γ ⊢[PRAAx] rationalEq (determinant (matMul (matMul (transpose B π π) H π π π) B π π π) π)
      (determinant (perpMat J P n' c π τ ρ) τ) := by
  intro π P_row PtJ Q B X Y H
  let IminusQP := matSub (identityMat π) (matMul Q P_row π σ π) π π
  have hJX : Γ ⊢[PRAAx] matEq (matMul J X π π (σ + ρ))
      (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
        (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ) π (σ + ρ) := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_hcat_right J
      (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ) (scaleMat (reciprocal c) P π ρ) π π σ ρ
    have pL : Γ ⊢[PRAAx] _ := matEq_trans (matMul_sub_right J (matMul Jinv (transpose P_row σ π) π π σ) Q π π σ)
      (matSub_congr_matEq (matEq_trans (matEq_symm (matMul_assoc J Jinv (transpose P_row σ π) π π π σ))
        (matEq_trans (matMul_congr_left (transpose P_row σ π) π π σ hJJinv)
          (matMul_id_left (transpose P_row σ π) π σ))) (matEq_refl (matMul J Q π π σ) π σ))
    have pR : Γ ⊢[PRAAx] _ := scaleMat_mul_left (reciprocal c) J P π π ρ
    exact matEq_trans p1 (matEq_hcatMat pL pR)
  have hHsplit : Γ ⊢[PRAAx] matEq H
      (matAdd J (matMul (matMul J X π π (σ + ρ)) Y π (σ + ρ) π) π π) π π :=
    matEq_trans (matMul_add_right J (identityMat π) (matMul X Y π (σ + ρ) π) π π π)
      (matAdd_congr_matEq (matMul_id_right J π π) (matEq_symm (matMul_assoc J X Y π π (σ + ρ) π)))
  have hYQ : Γ ⊢[PRAAx] matEq (matMul Y Q (σ + ρ) π σ)
      (vcatMat (identityMat σ) (zeroMat ρ σ) σ ρ σ) (σ + ρ) σ := by
    have pBot : Γ ⊢[PRAAx] matEq (matMul (matMul PtJ IminusQP ρ π π) Q ρ π σ) (zeroMat ρ σ) ρ σ := by
      have k1 : Γ ⊢[PRAAx] _ := matMul_assoc PtJ IminusQP Q ρ π π σ
      have k2 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_sub_left (identityMat π) (matMul Q P_row π σ π) Q π π σ)
        (matSub_congr_matEq (matMul_id_left Q π σ)
          (matEq_trans (matMul_assoc Q P_row Q π σ π σ)
            (matEq_trans (matMul_congr_right Q π σ σ hPQ) (matMul_id_right Q π σ))))
      exact matEq_trans k1 (matEq_trans (matMul_congr_right PtJ ρ π σ (matEq_trans k2 (matSub_self Q π σ)))
        (matMul_zero_right ρ π σ PtJ))
    exact matEq_trans (matMul_vcat_left P_row (matMul PtJ IminusQP ρ π π) Q σ ρ π σ)
      (matEq_vcatMat hPQ pBot)
  have hYn : Γ ⊢[PRAAx] matEq (matMul Y n' (σ + ρ) π τ)
      (vcatMat (zeroMat σ τ) (matMul PtJ n' ρ π τ) σ ρ τ) (σ + ρ) τ := by
    have pBot : Γ ⊢[PRAAx] matEq (matMul (matMul PtJ IminusQP ρ π π) n' ρ π τ) (matMul PtJ n' ρ π τ) ρ τ := by
      have k1 : Γ ⊢[PRAAx] _ := matMul_assoc PtJ IminusQP n' ρ π π τ
      have k2 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_sub_left (identityMat π) (matMul Q P_row π σ π) n' π π τ)
        (matSub_congr_matEq (matMul_id_left n' π τ)
          (matEq_trans (matMul_assoc Q P_row n' π σ π τ)
            (matEq_trans (matMul_congr_right Q π σ τ hPn) (matMul_zero_right π σ τ Q))))
      exact matEq_trans k1 (matMul_congr_right PtJ ρ π τ (matEq_trans k2 (matSub_zero_right n' π τ)))
    exact matEq_trans (matMul_vcat_left P_row (matMul PtJ IminusQP ρ π π) n' σ ρ π τ)
      (matEq_vcatMat hPn pBot)
  have hHQ : Γ ⊢[PRAAx] matEq (matMul H Q π π σ) (transpose P_row σ π) π σ := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left Q π π σ hHsplit)
      (matMul_add_left J (matMul (matMul J X π π (σ + ρ)) Y π (σ + ρ) π) Q π π σ)
    have p2 : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul J X π π (σ + ρ)) Y π (σ + ρ) π) Q π π σ)
        (matMul (matMul J X π π (σ + ρ)) (matMul Y Q (σ + ρ) π σ) π (σ + ρ) σ) π σ :=
      matMul_assoc (matMul J X π π (σ + ρ)) Y Q π (σ + ρ) π σ
    have p3 : Γ ⊢[PRAAx] matEq (matMul (matMul J X π π (σ + ρ)) (matMul Y Q (σ + ρ) π σ) π (σ + ρ) σ)
        (matMul (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
            (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ)
          (vcatMat (identityMat σ) (zeroMat ρ σ) σ ρ σ) π (σ + ρ) σ) π σ :=
      matEq_trans (matMul_congr_left (matMul Y Q (σ + ρ) π σ) π (σ + ρ) σ hJX)
        (matMul_congr_right (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
          (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ) π (σ + ρ) σ hYQ)
    have p4 : Γ ⊢[PRAAx] matEq (matMul (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
            (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ)
          (vcatMat (identityMat σ) (zeroMat ρ σ) σ ρ σ) π (σ + ρ) σ)
        (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ) π σ :=
      matEq_trans (matMul_hcat_vcat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
          (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) (identityMat σ) (zeroMat ρ σ) π σ ρ σ)
        (matEq_trans (matAdd_congr_matEq
            (matMul_id_right (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ) π σ)
            (matMul_zero_right π ρ σ (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ)))
          (matAdd_zero_right (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ) π σ))
    have pJXYQ : Γ ⊢[PRAAx] matEq (matAdd (matMul J Q π π σ)
        (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ) π σ) (transpose P_row σ π) π σ :=
      matEq_trans (matAdd_comm (matMul J Q π π σ) (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ) π σ)
        (matAdd_sub_cancel (transpose P_row σ π) (matMul J Q π π σ) π σ)
    exact matEq_trans p1 (matEq_trans (matAdd_congr_matEq (matEq_refl (matMul J Q π π σ) π σ)
      (matEq_trans p2 (matEq_trans p3 p4))) pJXYQ)
  have hQHQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Q π σ) H σ π π) Q σ π σ) (identityMat σ) σ σ :=
    matEq_trans (matMul_assoc (transpose Q π σ) H Q σ π π σ)
      (matEq_trans (matMul_congr_right (transpose Q π σ) σ π σ hHQ)
        (matEq_trans (matEq_symm (transpose_matMul P_row Q σ π σ))
          (matEq_trans (transpose_congr_matEq hPQ) (transpose_identityMat σ))))
  have hnHQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose n' π τ) H τ π π) Q τ π σ) (zeroMat τ σ) τ σ :=
    matEq_trans (matMul_assoc (transpose n' π τ) H Q τ π π σ)
      (matEq_trans (matMul_congr_right (transpose n' π τ) τ π σ hHQ)
        (matEq_trans (matEq_symm (transpose_matMul P_row n' σ π τ))
          (matEq_trans (transpose_congr_matEq hPn) (transpose_zeroMat σ τ))))
  have hHn : Γ ⊢[PRAAx] matEq (matMul H n' π π τ) (matMul (perpBorderForm J P c π ρ) n' π π τ) π τ := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left n' π π τ hHsplit)
      (matMul_add_left J (matMul (matMul J X π π (σ + ρ)) Y π (σ + ρ) π) n' π π τ)
    have p2 : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul J X π π (σ + ρ)) Y π (σ + ρ) π) n' π π τ)
        (matMul (matMul J X π π (σ + ρ)) (matMul Y n' (σ + ρ) π τ) π (σ + ρ) τ) π τ :=
      matMul_assoc (matMul J X π π (σ + ρ)) Y n' π (σ + ρ) π τ
    have p3 : Γ ⊢[PRAAx] matEq (matMul (matMul J X π π (σ + ρ)) (matMul Y n' (σ + ρ) π τ) π (σ + ρ) τ)
        (matMul (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
            (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ)
          (vcatMat (zeroMat σ τ) (matMul PtJ n' ρ π τ) σ ρ τ) π (σ + ρ) τ) π τ :=
      matEq_trans (matMul_congr_left (matMul Y n' (σ + ρ) π τ) π (σ + ρ) τ hJX)
        (matMul_congr_right (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
          (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ) π (σ + ρ) τ hYn)
    have p4 : Γ ⊢[PRAAx] matEq (matMul (hcatMat (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
            (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) π σ ρ)
          (vcatMat (zeroMat σ τ) (matMul PtJ n' ρ π τ) σ ρ τ) π (σ + ρ) τ)
        (matMul (scaleMat (reciprocal c) (matMul (matMul J P π π ρ) PtJ π ρ π) π π) n' π π τ) π τ := by
      have k1 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat
        (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ)
        (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) (zeroMat σ τ) (matMul PtJ n' ρ π τ) π σ ρ τ
      have k2 : Γ ⊢[PRAAx] _ := matEq_trans (matAdd_congr_matEq
          (matMul_zero_right π σ τ (matSub (transpose P_row σ π) (matMul J Q π π σ) π σ))
          (matEq_refl (matMul (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) (matMul PtJ n' ρ π τ) π ρ τ) π τ))
        (matAdd_zero_left (matMul (scaleMat (reciprocal c) (matMul J P π π ρ) π ρ) (matMul PtJ n' ρ π τ) π ρ τ) π τ)
      have k3 : Γ ⊢[PRAAx] _ := matEq_trans (scaleMat_mul_right (reciprocal c) (matMul J P π π ρ)
          (matMul PtJ n' ρ π τ) π ρ τ)
        (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (reciprocal c))
            (matEq_symm (matMul_assoc (matMul J P π π ρ) PtJ n' π ρ π τ)))
          (matEq_symm (scaleMat_mul_right (reciprocal c) (matMul (matMul J P π π ρ) PtJ π ρ π) n' π π τ)))
      exact matEq_trans k1 (matEq_trans k2 k3)
    have pAdd := matEq_trans p1 (matAdd_congr_matEq (matEq_refl (matMul J n' π π τ) π τ)
      (matEq_trans p2 (matEq_trans p3 p4)))
    exact matEq_trans pAdd (matEq_symm (matMul_add_left J
      (scaleMat (reciprocal c) (matMul (matMul J P π π ρ) PtJ π ρ π) π π) n' π π τ))
  have hnHn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose n' π τ) H τ π π) n' τ π τ)
      (perpMat J P n' c π τ ρ) τ τ :=
    matEq_trans (matMul_assoc (transpose n' π τ) H n' τ π π τ)
      (matEq_trans (matMul_congr_right (transpose n' π τ) τ π τ hHn)
        (matEq_symm (matMul_assoc (transpose n' π τ) (perpBorderForm J P c π ρ) n' τ π π τ)))
  let U12 := matMul (matMul (transpose Q π σ) H σ π π) n' σ π τ
  have hTri : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose B π π) H π π π) B π π π)
      (blockUpperTri (identityMat σ) U12 (perpMat J P n' c π τ ρ) σ τ) π π := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left B π π π
      (matEq_trans (matMul_congr_left H π π π (transpose_hcatMat Q n' π σ τ))
        (matMul_vcat_left (transpose Q π σ) (transpose n' π τ) H σ τ π π))
    have p2 : Γ ⊢[PRAAx] _ := matMul_vcat_hcat_blocks (matMul (transpose Q π σ) H σ π π)
      (matMul (transpose n' π τ) H τ π π) Q n' σ τ π σ τ
    exact matEq_trans p1 (matEq_trans p2 (matEq_blocks hQHQ (matEq_refl U12 σ τ) hnHQ hnHn))
  have hDetTri : Γ ⊢[PRAAx] rationalEq
      (determinant (blockUpperTri (identityMat σ) U12 (perpMat J P n' c π τ ρ) σ τ) π)
      (determinant (perpMat J P n' c π τ ρ) τ) :=
    rationalEq_trans (determinant_blockUpperTri (identityMat σ) U12 (perpMat J P n' c π τ ρ) σ τ)
      (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat σ)
          (rationalEq_refl (determinant (perpMat J P n' c π τ ρ) τ)))
        (rationalEq_trans (rationalEq_of_eq ((multiply_commutative scalarOne (determinant (perpMat J P n' c π τ ρ) τ)).eqTrans
            (multiply_one_right (determinant (perpMat J P n' c π τ ρ) τ))))
          (rationalEq_recode (determinant (perpMat J P n' c π τ ρ) τ))))
  exact rationalEq_trans (determinant_congr_matEq _ _ π hTri) hDetTri

/-- **Complementary-lattice Jacobi discriminant identity (`LatticeCovolumes.Filling.jacobi_perp_discriminant`)**:
under `J` unimodular symmetric over `ℤ_(p)`, `F` full column rank (`π × σ`), `n'` `p`-primitive (`π × τ`)
with `π = σ + τ` and `Fᵀ J n' = 0`, and `nonzero c`:
`det(borderedGram J F P c)` is nonzero iff `det(perpMat J P n' c)` is nonzero, and when nonzero:
`val_p(det(perpMat J P n' c)) + (2 * colSatVal p F π σ + ρ * val_p(c)) = val_p(det(borderedGram J F P c))`. -/
theorem jacobi_perp_discriminant (p J Jinv F n' l P c σ τ ρ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J (σ + τ) (σ + τ)) J (σ + τ) (σ + τ))
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (σ + τ))
    (hrank : Γ ⊢[PRAAx] hasFullColRank p F (σ + τ) σ)
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (σ + τ) τ)
    (hFn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose F (σ + τ) σ) J σ (σ + τ) (σ + τ))
      n' σ (σ + τ) τ) (zeroMat σ τ) σ τ)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    let π := σ + τ
    Γ ⊢[PRAAx]
      (nonzero (determinant (borderedGram J F P c π σ ρ) (σ + ρ)) ⟶
        nonzero (determinant (perpMat J P n' c π τ ρ) τ) ⋏
          ZT.eq (value p (determinant (perpMat J P n' c π τ ρ) τ) +
              (ZT.ofNat two * colSatVal p F π σ + ZT.ofNat ρ * value p c))
            (value p (determinant (borderedGram J F P c π σ ρ) (σ + ρ)))) ⋏
      (nonzero (determinant (perpMat J P n' c π τ ρ) τ) ⟶
        nonzero (determinant (borderedGram J F P c π σ ρ) (σ + ρ)) ⋏
          ZT.eq (value p (determinant (perpMat J P n' c π τ ρ) τ) +
              (ZT.ofNat two * colSatVal p F π σ + ZT.ofNat ρ * value p c))
            (value p (determinant (borderedGram J F P c π σ ρ) (σ + ρ)))) := by
  intro π
  have hσπ : Γ ⊢[PRAAx] le σ π := ipra_le_add_right σ τ
  let a := colSatInv p F π σ
  let r := colSatLeftInv p F π σ
  let Fprim := colSatPrim p F π σ
  let Q := matMul Jinv (transpose r σ π) π π σ
  let B := orthBasisMat p Jinv F n' σ τ
  let B' := orthBasisInv p J Jinv F l σ τ
  let P_row := matMul (transpose (matMul F a π σ σ) π σ) J σ π π
  let PtJ := matMul (transpose P π ρ) J ρ π π
  let X := hcatMat (matSub (matMul Jinv (transpose P_row σ π) π π σ) Q π σ)
    (scaleMat (reciprocal c) P π ρ) π σ ρ
  let Y := vcatMat P_row (matMul PtJ (matSub (identityMat π) (matMul Q P_row π σ π) π π) ρ π π) σ ρ π
  let C := matNeg (matMul (matMul PtJ Q ρ π σ) (transpose a σ σ) ρ σ σ) ρ σ
  let H := matMul J (matAdd (identityMat π) (matMul X Y π (σ + ρ) π) π π) π π π
  have hJJinv := hJ.andE₂.andE₂.andE₁
  have hJinvJ := hJ.andE₂.andE₂.andE₂
  have hPrim := colSat_prim_isPrimitive p F π σ hp hσπ
  have hPQ : Γ ⊢[PRAAx] matEq (matMul P_row Q σ π σ) (identityMat σ) σ σ := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_congr_left Q σ π σ
      (matMul_congr_left J σ π π (transpose_congr_matEq (colSat_inv_prim p F π σ hp hσπ hrank)))
    have p2 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose Fprim π σ) J Q σ π π σ
    have p3 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc J Jinv (transpose r σ π) π π π σ)
    have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left (transpose r σ π) π π σ hJJinv)
      (matMul_id_left (transpose r σ π) π σ)
    have p5 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (transpose_matMul r Fprim σ π σ))
      (matEq_trans (transpose_congr_matEq hPrim.andE₂.andE₂) (transpose_identityMat σ))
    exact matEq_trans p1 (matEq_trans p2
      (matEq_trans (matMul_congr_right (transpose Fprim π σ) σ π σ (matEq_trans p3 p4)) p5))
  have hPn : Γ ⊢[PRAAx] matEq (matMul P_row n' σ π τ) (zeroMat σ τ) σ τ := by
    have q1 : Γ ⊢[PRAAx] _ := matMul_congr_left n' σ π τ
      (matMul_congr_left J σ π π (transpose_matMul F a π σ σ))
    have q2 : Γ ⊢[PRAAx] _ := matMul_congr_left n' σ π τ (matMul_assoc (transpose a σ σ) (transpose F π σ) J σ σ π π)
    have q3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose a σ σ) (matMul (transpose F π σ) J σ π π) n' σ σ π τ
    exact matEq_trans q1 (matEq_trans q2 (matEq_trans q3
      (matEq_trans (matMul_congr_right (transpose a σ σ) σ σ τ hFn) (matMul_zero_right σ σ τ (transpose a σ σ)))))
  have hUnimB := orthBasis_unimodular p J Jinv F n' l σ τ hp hJ hrank hn hFn
  have hBunit := unimodular_det_unit p B B' π hp hUnimB
  have hJunit := unimodular_det_unit p J Jinv π hp hJ
  have hAdet := colSatInv_det_val p F π σ hp hσπ hrank
  have hCinv := val_determinant_scaleMat_id p (reciprocal c) ρ hp (reciprocal_nonzero c hc)
  have hCval := value_reciprocal p c hp hc
  let dB := determinant B π
  let dH := determinant H π
  let dJ := determinant J π
  let da := determinant a σ
  let dG := determinant (borderedGram J F P c π σ ρ) (σ + ρ)
  let dc := determinant (scaleMat (reciprocal c) (identityMat ρ) ρ ρ) ρ
  let dP := determinant (perpMat J P n' c π τ ρ) τ
  have hPerpEq : Γ ⊢[PRAAx] rationalEq dP (multiply (multiply dB dH) dB) := by
    have hTriDet := jacobi_basis_tri_eq J Jinv F a r n' P c σ τ ρ hJJinv hPQ hPn
    have hMul := rationalEq_trans (determinant_matMul (Γ := Γ) (matMul (transpose B π π) H π π π) B π)
      (rationalEq_multiply_congr (determinant_matMul (Γ := Γ) (transpose B π π) H π) (rationalEq_refl dB))
    have hT : Γ ⊢[PRAAx] _ := rationalEq_multiply_congr (rationalEq_multiply_congr (determinant_transpose B π)
      (rationalEq_refl dH)) (rationalEq_refl dB)
    exact rationalEq_trans (rationalEq_symm hTriDet) (rationalEq_trans hMul hT)
  have hHEq : Γ ⊢[PRAAx] rationalEq dH (multiply dJ (multiply (multiply da dG) (multiply da dc))) := by
    have hJDet := determinant_matMul (Γ := Γ) J (matAdd (identityMat π) (matMul X Y π (σ + ρ) π) π π) π
    have hSyl := rationalEq_symm (sylvester (Γ := Γ) Y X (σ + ρ) π)
    have hSwap := one_add_fromRows_mul_fromCols_eq J Jinv F a Q P c π σ ρ hJsym hJinvJ hPQ hc
    have hSwapDet := rationalEq_trans (determinant_congr_matEq _ _ (σ + ρ) hSwap)
      (rationalEq_trans (determinant_matMul (Γ := Γ)
          (matMul (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ)
            (borderedGram J F P c π σ ρ) (σ + ρ) (σ + ρ) (σ + ρ))
          (blockDiagMat a (scaleMat (reciprocal c) (identityMat ρ) ρ ρ) σ ρ) (σ + ρ))
        (rationalEq_multiply_congr
          (determinant_matMul (Γ := Γ) (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ)
            (borderedGram J F P c π σ ρ) (σ + ρ))
          (determinant_blockDiag a (scaleMat (reciprocal c) (identityMat ρ) ρ ρ) σ ρ)))
    have hBL : Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ) (σ + ρ)) da :=
      rationalEq_trans (determinant_blockLowerTri (transpose a σ σ) C (identityMat ρ) σ ρ)
        (rationalEq_trans (rationalEq_multiply_congr (determinant_transpose a σ) (determinant_identityMat ρ))
          (rationalEq_trans (rationalEq_of_eq (multiply_one_right da)) (rationalEq_recode da)))
    exact rationalEq_trans hJDet (rationalEq_multiply_congr (rationalEq_refl dJ)
      (rationalEq_trans hSyl (rationalEq_trans hSwapDet
        (rationalEq_multiply_congr (rationalEq_multiply_congr hBL (rationalEq_refl dG))
          (rationalEq_refl (multiply da dc))))))
  have hFromG : Γ ⊢[PRAAx] nonzero dG ⟶
      nonzero dP ⋏ ZT.eq (value p dP + (ZT.ofNat two * colSatVal p F π σ + ZT.ofNat ρ * value p c)) (value p dG) := by
    refine .impI ?_
    let Δ := nonzero dG :: Γ
    have hp' : Δ ⊢[PRAAx] prime p := hp.wk
    have vB : Δ ⊢[PRAAx] nonzero dB ⋏ ZT.eq (value p dB) (ZT.ofNat zero) := hBunit.wk
    have vJ : Δ ⊢[PRAAx] nonzero dJ ⋏ ZT.eq (value p dJ) (ZT.ofNat zero) := hJunit.wk
    have va : Δ ⊢[PRAAx] nonzero da ⋏ ZT.eq (value p da) (-colSatVal p F π σ) := hAdet.wk
    have vdc : Δ ⊢[PRAAx] nonzero dc ⋏ ZT.eq (value p dc) (ZT.ofNat ρ * value p (reciprocal c)) := hCinv.wk
    have vcInv : Δ ⊢[PRAAx] nonzero (reciprocal c) ⋏ ZT.eq (value p (reciprocal c)) (-value p c) := hCval.wk
    have v_da_dG := value_multiply p da dG hp' va.andE₁ Prf.hyp0
    have v_da_dc := value_multiply p da dc hp' va.andE₁ vdc.andE₁
    have v_mid := value_multiply p (multiply da dG) (multiply da dc) hp' v_da_dG.andE₁ v_da_dc.andE₁
    have v_rhsH := value_multiply p dJ (multiply (multiply da dG) (multiply da dc)) hp' vJ.andE₁ v_mid.andE₁
    have vH := congr_value p dH (multiply dJ (multiply (multiply da dG) (multiply da dc))) hp'
      v_rhsH.andE₁ hHEq.wk
    have v_dB_dH := value_multiply p dB dH hp' vB.andE₁ vH.andE₁
    have v_rhsP := value_multiply p (multiply dB dH) dB hp' v_dB_dH.andE₁ vB.andE₁
    have vP := congr_value p dP (multiply (multiply dB dH) dB) hp' v_rhsP.andE₁ hPerpEq.wk
    refine .andI vP.andE₁ (ZT.derive ?_)
    have eP := ZT.toZ_eq vP.andE₂
    have eRP := ZT.toZ_eq v_rhsP.andE₂
    have eBH := ZT.toZ_eq v_dB_dH.andE₂
    have eH := ZT.toZ_eq vH.andE₂
    have eRH := ZT.toZ_eq v_rhsH.andE₂
    have eMid := ZT.toZ_eq v_mid.andE₂
    have e1 := ZT.toZ_eq v_da_dG.andE₂
    have e2 := ZT.toZ_eq v_da_dc.andE₂
    have eB := ZT.toZ_eq vB.andE₂
    have eJ := ZT.toZ_eq vJ.andE₂
    have ea := ZT.toZ_eq va.andE₂
    have edc := ZT.toZ_eq vdc.andE₂
    have ec := ZT.toZ_eq vcInv.andE₂
    have eTwo : Groth.ι (LeanProofs.IPRA.Q.mk (nonzero dG :: Γ) two) = 2 := by
      simp only [two, one, LeanProofs.IPRA.Q.mk_succ, LeanProofs.IPRA.Q.mk_zero,
        map_add, map_one, map_zero]
      ring
    dsimp only [Δ] at eP eRP eBH eH eRH eMid e1 e2 eB eJ ea edc ec ⊢
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat,
      LeanProofs.IPRA.Q.mk_zero, map_zero] at eP eRP eBH eH eRH eMid e1 e2 eB eJ ea edc ec ⊢
    rw [eP, eRP, eBH, eH, eRH, eMid, e1, e2, eB, eJ, ea, edc, ec, eTwo]
    ring
  have hToG : Γ ⊢[PRAAx] nonzero dP ⟶
      nonzero dG ⋏ ZT.eq (value p dP + (ZT.ofNat two * colSatVal p F π σ + ZT.ofNat ρ * value p c)) (value p dG) := by
    refine .impI ?_
    let Δ := nonzero dP :: Γ
    have hPprod : Δ ⊢[PRAAx] nonzero (multiply (multiply dB dH) dB) :=
      nonzero_of_rationalEq Prf.hyp0 (rationalEq_symm hPerpEq.wk)
    have hBdH : Δ ⊢[PRAAx] nonzero (multiply dB dH) :=
      ((nonzero_multiply_iff (multiply dB dH) dB).iffMp hPprod).andE₁
    have hHnz : Δ ⊢[PRAAx] nonzero dH :=
      ((nonzero_multiply_iff dB dH).iffMp hBdH).andE₂
    have hHprod : Δ ⊢[PRAAx] nonzero (multiply dJ (multiply (multiply da dG) (multiply da dc))) :=
      nonzero_of_rationalEq hHnz (rationalEq_symm hHEq.wk)
    have hMidnz : Δ ⊢[PRAAx] nonzero (multiply (multiply da dG) (multiply da dc)) :=
      ((nonzero_multiply_iff dJ (multiply (multiply da dG) (multiply da dc))).iffMp hHprod).andE₂
    have hdadG : Δ ⊢[PRAAx] nonzero (multiply da dG) :=
      ((nonzero_multiply_iff (multiply da dG) (multiply da dc)).iffMp hMidnz).andE₁
    have hGnz : Δ ⊢[PRAAx] nonzero dG := ((nonzero_multiply_iff da dG).iffMp hdadG).andE₂
    exact .andI hGnz (hFromG.wk.impE hGnz).andE₂
  exact .andI hFromG hToG

/-- Nonzero-bordered-Gram specialization of `jacobi_perp_discriminant`, deriving
`hasFullColRank p F π σ` automatically via `hasFullColRank_of_bordered_gram_nz`. -/
theorem jacobi_perp_discriminant_of_det_nz (p J Jinv F n' l P c σ τ ρ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J (σ + τ) (σ + τ)) J (σ + τ) (σ + τ))
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (σ + τ))
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (σ + τ) τ)
    (hFn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose F (σ + τ) σ) J σ (σ + τ) (σ + τ))
      n' σ (σ + τ) τ) (zeroMat σ τ) σ τ)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (hN : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F P c (σ + τ) σ ρ) (σ + ρ))) :
    let π := σ + τ
    Γ ⊢[PRAAx] hasFullColRank p F π σ ⋏
      nonzero (determinant (perpMat J P n' c π τ ρ) τ) ⋏
      ZT.eq (value p (determinant (perpMat J P n' c π τ ρ) τ) +
          (ZT.ofNat two * colSatVal p F π σ + ZT.ofNat ρ * value p c))
        (value p (determinant (borderedGram J F P c π σ ρ) (σ + ρ))) := by
  intro π
  have hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ :=
    hasFullColRank_of_bordered_gram_nz p J F P c π σ ρ hp (ipra_le_add_right σ τ) hN
  have hJPD := (jacobi_perp_discriminant p J Jinv F n' l P c σ τ ρ hp hJsym hJ hrank hn hFn hc).andE₁.impE hN
  exact .andI hrank hJPD

/-! ## Section 2: Isotropic Retraction and Stabilized Jacobi Identity -/

/-- Symmetry of orthogonality under `Jᵀ = J`: `Xᵀ J Y = 0 ⇒ Yᵀ J X = 0`. -/
theorem orthogonal_symm (J X Y π a b : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (h : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X π a) J a π π) Y a π b) (zeroMat a b) a b) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Y π b) J b π π) X b π a) (zeroMat b a) b a := by
  have t1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_congr_matEq h) (transpose_zeroMat a b)
  have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (matMul (transpose X π a) J a π π) Y a π b)
    (matMul_congr_right (transpose Y π b) b π a
      (matEq_trans (transpose_matMul (transpose X π a) J a π π)
        (matEq_trans (matMul_congr_left (transpose (transpose X π a) a π) π π a hJsym)
          (matMul_congr_right J π π a (transpose_transpose X π a)))))
  have t3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose Y π b) J X b π π a
  exact matEq_trans t3 (matEq_trans (matEq_symm t2) t1)

/-- Constructive `p`-integral dual isotropic partner `D := J⁻¹ * L_Uᵀ` (`π × r`) of a primitive matrix `U`. -/
def dualRetractionCols (Jinv L_U π r : PTm n) : PTm n :=
  matMul Jinv (transpose L_U r π) π π r

@[simp] theorem subst_dualRetractionCols {m : ℕ} (τ : Fin n → PTm m) (Jinv L_U π r : PTm n) :
    Syn.subst τ (dualRetractionCols Jinv L_U π r) =
      dualRetractionCols (Syn.subst τ Jinv) (Syn.subst τ L_U) (Syn.subst τ π) (Syn.subst τ r) := by
  simp only [dualRetractionCols, subst_matMul, subst_transpose]

/-- `LatticeCovolumes.exists_integral_dual_retraction`: for a `p`-unimodular symmetric matrix `J`
and `p`-primitive matrix `U` (`L_U * U = I_r`), `D := dualRetractionCols Jinv L_U π r` is `p`-integral
and satisfies `Uᵀ J D = I_r`. -/
theorem exists_integral_dual_retraction (p J Jinv U L_U π r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv π)
    (hU : Γ ⊢[PRAAx] isPrimitiveCols p U L_U π r) :
    Γ ⊢[PRAAx] integralRect p (dualRetractionCols Jinv L_U π r) π r ⋏
      matEq (matMul (matMul (transpose U π r) J r π π) (dualRetractionCols Jinv L_U π r) r π r)
        (identityMat r) r r := by
  have hDInt : Γ ⊢[PRAAx] integralRect p (dualRetractionCols Jinv L_U π r) π r :=
    integralRect_matMul p Jinv (transpose L_U r π) π π r hp hU_unim_inv
      (integralRect_transpose p L_U r π hU.andE₂.andE₁)
  have hUD : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose U π r) J r π π) (dualRetractionCols Jinv L_U π r) r π r)
      (identityMat r) r r := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose U π r) J (matMul Jinv (transpose L_U r π) π π r) r π π r
    have p2 : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc J Jinv (transpose L_U r π) π π π r)
    have p3 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left (transpose L_U r π) π π r hJ.andE₂.andE₂.andE₁)
      (matMul_id_left (transpose L_U r π) π r)
    have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (transpose_matMul L_U U r π r))
      (matEq_trans (transpose_congr_matEq hU.andE₂.andE₂) (transpose_identityMat r))
    exact matEq_trans p1 (matEq_trans (matMul_congr_right (transpose U π r) r π r (matEq_trans p2 p3)) p4)
  exact .andI hDInt hUD
where
  hU_unim_inv : Γ ⊢[PRAAx] integralRect p Jinv π π := hJ.andE₂.andE₁

/-- Isotropic retraction projector `I_π - U * Dᵀ * J` on `π × π`. -/
def retractProj (J U D π r : PTm n) : PTm n :=
  matSub (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) π π

/-- Retracted columns `retractProj J U D π r * F` on `π × k`. -/
def retractCols (J U D F π r k : PTm n) : PTm n :=
  matMul (retractProj J U D π r) F π π k

@[simp] theorem subst_retractProj {m : ℕ} (τ : Fin n → PTm m) (J U D π r : PTm n) :
    Syn.subst τ (retractProj J U D π r) =
      retractProj (Syn.subst τ J) (Syn.subst τ U) (Syn.subst τ D) (Syn.subst τ π) (Syn.subst τ r) := by
  simp only [retractProj, subst_matSub, subst_identityMat, subst_matMul, subst_transpose]

@[simp] theorem subst_retractCols {m : ℕ} (τ : Fin n → PTm m) (J U D F π r k : PTm n) :
    Syn.subst τ (retractCols J U D F π r k) =
      retractCols (Syn.subst τ J) (Syn.subst τ U) (Syn.subst τ D) (Syn.subst τ F)
        (Syn.subst τ π) (Syn.subst τ r) (Syn.subst τ k) := by
  simp only [retractCols, subst_matMul, subst_retractProj]

theorem retractProj_integral (p J U D π r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hJInt : Γ ⊢[PRAAx] integralRect p J π π)
    (hUInt : Γ ⊢[PRAAx] integralRect p U π r)
    (hDInt : Γ ⊢[PRAAx] integralRect p D π r) :
    Γ ⊢[PRAAx] integralRect p (retractProj J U D π r) π π :=
  integralRect_matSub p (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) π π hp
    (integralRect_identityMat p π hp)
    (integralRect_matMul p (matMul U (transpose D π r) π r π) J π π π hp
      (integralRect_matMul p U (transpose D π r) π r π hp hUInt (integralRect_transpose p D π r hDInt))
      hJInt)

theorem retractCols_integral (p J U D F π r k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hJInt : Γ ⊢[PRAAx] integralRect p J π π)
    (hUInt : Γ ⊢[PRAAx] integralRect p U π r)
    (hDInt : Γ ⊢[PRAAx] integralRect p D π r)
    (hFInt : Γ ⊢[PRAAx] integralRect p F π k) :
    Γ ⊢[PRAAx] integralRect p (retractCols J U D F π r k) π k :=
  integralRect_matMul p (retractProj J U D π r) F π π k hp
    (retractProj_integral p J U D π r hp hJInt hUInt hDInt) hFInt

theorem retractProj_mul_U_eq_zero (J U D π r : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) D r π r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (retractProj J U D π r) U π π r) (zeroMat π r) π r := by
  have hDU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose D π r) J r π π) U r π r) (identityMat r) r r := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_congr_matEq hUD) (transpose_identityMat r)
    have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (matMul (transpose U π r) J r π π) D r π r)
      (matMul_congr_right (transpose D π r) r π r
        (matEq_trans (transpose_matMul (transpose U π r) J r π π)
          (matEq_trans (matMul_congr_left (transpose (transpose U π r) r π) π π r hJsym)
            (matMul_congr_right J π π r (transpose_transpose U π r)))))
    have t3 : Γ ⊢[PRAAx] _ := matMul_assoc (transpose D π r) J U r π π r
    exact matEq_trans t3 (matEq_trans (matEq_symm t2) t1)
  have p1 : Γ ⊢[PRAAx] _ := matMul_sub_left (identityMat π)
    (matMul (matMul U (transpose D π r) π r π) J π π π) U π π r
  have p2 : Γ ⊢[PRAAx] _ := matMul_assoc U (transpose D π r) J π r π π
  have p3 : Γ ⊢[PRAAx] _ := matMul_assoc U (matMul (transpose D π r) J r π π) U π r π r
  have p4 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left U π π r p2)
    (matEq_trans p3 (matEq_trans (matMul_congr_right U π r r hDU) (matMul_id_right U π r)))
  exact matEq_trans p1 (matEq_trans (matSub_congr_matEq (matMul_id_left U π r) p4) (matSub_self U π r))

theorem mul_retract_of_mul_zero (J U D X π r b : PTm n)
    (hDX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose D π r) J r π π) X r π b) (zeroMat r b) r b) :
    Γ ⊢[PRAAx] matEq (matMul (retractProj J U D π r) X π π b) X π b := by
  have p1 : Γ ⊢[PRAAx] _ := matMul_sub_left (identityMat π)
    (matMul (matMul U (transpose D π r) π r π) J π π π) X π π b
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_left X π π b (matMul_assoc U (transpose D π r) J π r π π))
    (matEq_trans (matMul_assoc U (matMul (transpose D π r) J r π π) X π r π b)
      (matEq_trans (matMul_congr_right U π r b hDX) (matMul_zero_right π r b U)))
  exact matEq_trans p1 (matEq_trans (matSub_congr_matEq (matMul_id_left X π b) p2) (matSub_zero_right X π b))

theorem retractCols_orth_U (J U D F π r k : PTm n)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) U r π r) (zeroMat r r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) F r π k) (zeroMat r k) r k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) (retractCols J U D F π r k) r π k)
      (zeroMat r k) r k := by
  let UtJ := matMul (transpose U π r) J r π π
  have hRe : Γ ⊢[PRAAx] matEq (retractCols J U D F π r k)
      (matSub F (matMul U (matMul (matMul (transpose D π r) J r π π) F r π k) π r k) π k) π k :=
    matEq_trans (matMul_sub_left (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) F π π k)
      (matSub_congr_matEq (matMul_id_left F π k)
        (matEq_trans (matMul_congr_left F π π k (matMul_assoc U (transpose D π r) J π r π π))
          (matMul_assoc U (matMul (transpose D π r) J r π π) F π r π k)))
  have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right UtJ r π k hRe)
    (matMul_sub_right UtJ F (matMul U (matMul (matMul (transpose D π r) J r π π) F r π k) π r k) r π k)
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans
    (matEq_symm (matMul_assoc UtJ U (matMul (matMul (transpose D π r) J r π π) F r π k) r π r k))
    (matEq_trans (matMul_congr_left (matMul (matMul (transpose D π r) J r π π) F r π k) r r k hUU)
      (matMul_zero_left r r k (matMul (matMul (transpose D π r) J r π π) F r π k)))
  exact matEq_trans p1 (matEq_trans (matSub_congr_matEq hUF p2) (matSub_zero_right (zeroMat r k) r k))

theorem retractCols_orth_D (J U D F π r k : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) D r π r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose D π r) J r π π) (retractCols J U D F π r k) r π k)
      (zeroMat r k) r k := by
  let DtJ := matMul (transpose D π r) J r π π
  have hDU : Γ ⊢[PRAAx] matEq (matMul DtJ U r π r) (identityMat r) r r := by
    have t1 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_congr_matEq hUD) (transpose_identityMat r)
    have t2 : Γ ⊢[PRAAx] _ := matEq_trans (transpose_matMul (matMul (transpose U π r) J r π π) D r π r)
      (matMul_congr_right (transpose D π r) r π r
        (matEq_trans (transpose_matMul (transpose U π r) J r π π)
          (matEq_trans (matMul_congr_left (transpose (transpose U π r) r π) π π r hJsym)
            (matMul_congr_right J π π r (transpose_transpose U π r)))))
    exact matEq_trans (matMul_assoc (transpose D π r) J U r π π r) (matEq_trans (matEq_symm t2) t1)
  have hRe : Γ ⊢[PRAAx] matEq (retractCols J U D F π r k)
      (matSub F (matMul U (matMul DtJ F r π k) π r k) π k) π k :=
    matEq_trans (matMul_sub_left (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) F π π k)
      (matSub_congr_matEq (matMul_id_left F π k)
        (matEq_trans (matMul_congr_left F π π k (matMul_assoc U (transpose D π r) J π r π π))
          (matMul_assoc U DtJ F π r π k)))
  have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right DtJ r π k hRe)
    (matMul_sub_right DtJ F (matMul U (matMul DtJ F r π k) π r k) r π k)
  have p2 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (matMul_assoc DtJ U (matMul DtJ F r π k) r π r k))
    (matEq_trans (matMul_congr_left (matMul DtJ F r π k) r r k hDU) (matMul_id_left (matMul DtJ F r π k) r k))
  exact matEq_trans p1 (matEq_trans (matSub_congr_matEq (matEq_refl (matMul DtJ F r π k) r k) p2)
    (matSub_self (matMul DtJ F r π k) r k))

/-- Retracting against `U` preserves `J`-pairings `(retract X)ᵀ J (retract Y) = Xᵀ J Y` and
`(retract X)ᵀ J Y = Xᵀ J Y` whenever `Jᵀ = J`, `Uᵀ J U = 0`, `Uᵀ J X = 0`, `Uᵀ J Y = 0`. -/
theorem gram_retract (J U D X Y π r k m : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) U r π r) (zeroMat r r) r r)
    (hUX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) X r π k) (zeroMat r k) r k)
    (hUY : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) Y r π m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx]
      matEq (matMul (matMul (transpose (retractCols J U D X π r k) π k) J k π π)
          (retractCols J U D Y π r m) k π m)
        (matMul (matMul (transpose X π k) J k π π) Y k π m) k m ⋏
      matEq (matMul (matMul (transpose (retractCols J U D X π r k) π k) J k π π) Y k π m)
        (matMul (matMul (transpose X π k) J k π π) Y k π m) k m := by
  have hLeftOrth (Z : PTm n) (p_cols : PTm n) (hUZ : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose U π r) J r π π) Z r π p_cols) (zeroMat r p_cols) r p_cols) :
      Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (retractCols J U D X π r k) π k) J k π π) Z k π p_cols)
        (matMul (matMul (transpose X π k) J k π π) Z k π p_cols) k p_cols := by
    let DtJX := matMul (matMul (transpose D π r) J r π π) X r π k
    have hXRe : Γ ⊢[PRAAx] matEq (retractCols J U D X π r k) (matSub X (matMul U DtJX π r k) π k) π k :=
      matEq_trans (matMul_sub_left (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) X π π k)
        (matSub_congr_matEq (matMul_id_left X π k)
          (matEq_trans (matMul_congr_left X π π k (matMul_assoc U (transpose D π r) J π r π π))
            (matMul_assoc U (matMul (transpose D π r) J r π π) X π r π k)))
    have hXT : Γ ⊢[PRAAx] matEq (transpose (retractCols J U D X π r k) π k)
        (matSub (transpose X π k) (matMul (transpose DtJX r k) (transpose U π r) k r π) k π) k π :=
      matEq_trans (transpose_congr_matEq hXRe)
        (matEq_trans (transpose_matSub X (matMul U DtJX π r k) π k)
          (matSub_congr_matEq (matEq_refl (transpose X π k) k π) (transpose_matMul U DtJX π r k)))
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans
      (matMul_congr_left Z k π p_cols (matMul_congr_left J k π π hXT))
      (matEq_trans (matMul_congr_left Z k π p_cols
          (matMul_sub_left (transpose X π k) (matMul (transpose DtJX r k) (transpose U π r) k r π) J k π π))
        (matMul_sub_left (matMul (transpose X π k) J k π π)
          (matMul (matMul (transpose DtJX r k) (transpose U π r) k r π) J k π π) Z k π p_cols))
    have p2 : Γ ⊢[PRAAx] _ := matEq_trans
      (matMul_congr_left Z k π p_cols (matMul_assoc (transpose DtJX r k) (transpose U π r) J k r π π))
      (matEq_trans (matMul_assoc (transpose DtJX r k) (matMul (transpose U π r) J r π π) Z k r π p_cols)
        (matEq_trans (matMul_congr_right (transpose DtJX r k) k r p_cols hUZ)
          (matMul_zero_right k r p_cols (transpose DtJX r k))))
    exact matEq_trans p1 (matEq_trans (matSub_congr_matEq
      (matEq_refl (matMul (matMul (transpose X π k) J k π π) Z k π p_cols) k p_cols) p2)
      (matSub_zero_right (matMul (matMul (transpose X π k) J k π π) Z k π p_cols) k p_cols))
  have hSecond := hLeftOrth Y m hUY
  have hYretU := retractCols_orth_U J U D Y π r m hUU hUY
  have hStep1 := hLeftOrth (retractCols J U D Y π r m) m hYretU
  have hStep2 : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose X π k) J k π π) (retractCols J U D Y π r m) k π m)
      (matMul (matMul (transpose X π k) J k π π) Y k π m) k m := by
    let DtJY := matMul (matMul (transpose D π r) J r π π) Y r π m
    have hYRe : Γ ⊢[PRAAx] matEq (retractCols J U D Y π r m) (matSub Y (matMul U DtJY π r m) π m) π m :=
      matEq_trans (matMul_sub_left (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) Y π π m)
        (matSub_congr_matEq (matMul_id_left Y π m)
          (matEq_trans (matMul_congr_left Y π π m (matMul_assoc U (transpose D π r) J π r π π))
            (matMul_assoc U (matMul (transpose D π r) J r π π) Y π r π m)))
    have q1 : Γ ⊢[PRAAx] _ := matEq_trans
      (matMul_congr_right (matMul (transpose X π k) J k π π) k π m hYRe)
      (matMul_sub_right (matMul (transpose X π k) J k π π) Y (matMul U DtJY π r m) k π m)
    have hXTJU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X π k) J k π π) U k π r) (zeroMat k r) k r :=
      orthogonal_symm J U X π r k hJsym hUX
    have q2 : Γ ⊢[PRAAx] _ := matEq_trans
      (matEq_symm (matMul_assoc (matMul (transpose X π k) J k π π) U DtJY k π r m))
      (matEq_trans (matMul_congr_left DtJY k r m hXTJU) (matMul_zero_left k r m DtJY))
    exact matEq_trans q1 (matEq_trans (matSub_congr_matEq
      (matEq_refl (matMul (matMul (transpose X π k) J k π π) Y k π m) k m) q2)
      (matSub_zero_right (matMul (matMul (transpose X π k) J k π π) Y k π m) k m))
  exact .andI (matEq_trans hStep1 hStep2) hSecond

/-- Retracting `F` leaves the bordered Gram matrix unchanged when `Uᵀ J F = 0` and `Uᵀ J P = 0`. -/
theorem gram_retract_border (J U D F P c π r k ρ : PTm n)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J π π) J π π)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) U r π r) (zeroMat r r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) F r π k) (zeroMat r k) r k)
    (hUP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) P r π ρ) (zeroMat r ρ) r ρ) :
    Γ ⊢[PRAAx] matEq (borderedGram J (retractCols J U D F π r k) P c π k ρ)
      (borderedGram J F P c π k ρ) (k + ρ) (k + ρ) := by
  let F_ret := retractCols J U D F π r k
  have hGr := gram_retract J U D F F π r k k hJsym hUU hUF hUF
  have hGrFP := gram_retract J U D F P π r k ρ hJsym hUU hUF hUP
  have hPF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose P π ρ) J ρ π π) F_ret ρ π k)
      (matMul (matMul (transpose P π ρ) J ρ π π) F ρ π k) ρ k := by
    have t1 : Γ ⊢[PRAAx] _ := transpose_congr_matEq hGrFP.andE₂
    have t2 (A : PTm n) : Γ ⊢[PRAAx] matEq
        (transpose (matMul (matMul (transpose A π k) J k π π) P k π ρ) k ρ)
        (matMul (matMul (transpose P π ρ) J ρ π π) A ρ π k) ρ k :=
      matEq_trans (transpose_matMul (matMul (transpose A π k) J k π π) P k π ρ)
        (matEq_trans (matMul_congr_right (transpose P π ρ) ρ π k
          (matEq_trans (transpose_matMul (transpose A π k) J k π π)
            (matEq_trans (matMul_congr_left (transpose (transpose A π k) k π) π π k hJsym)
              (matMul_congr_right J π π k (transpose_transpose A π k)))))
          (matEq_symm (matMul_assoc (transpose P π ρ) J A ρ π π k)))
    exact matEq_trans (matEq_symm (t2 F_ret)) (matEq_trans t1 (t2 F))
  have hExp (X : PTm n) : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (hcatMat X P π k ρ) π (k + ρ)) J (k + ρ) π π)
        (hcatMat X P π k ρ) (k + ρ) π (k + ρ))
      (blocks (matMul (matMul (transpose X π k) J k π π) X k π k)
        (matMul (matMul (transpose X π k) J k π π) P k π ρ)
        (matMul (matMul (transpose P π ρ) J ρ π π) X ρ π k)
        (matMul (matMul (transpose P π ρ) J ρ π π) P ρ π ρ) k ρ k ρ) (k + ρ) (k + ρ) :=
    matEq_trans (matMul_congr_left (hcatMat X P π k ρ) (k + ρ) π (k + ρ)
        (matEq_trans (matMul_congr_left J (k + ρ) π π (transpose_hcatMat X P π k ρ))
          (matMul_vcat_left (transpose X π k) (transpose P π ρ) J k ρ π π)))
      (matMul_vcat_hcat_blocks (matMul (transpose X π k) J k π π) (matMul (transpose P π ρ) J ρ π π)
        X P k ρ π k ρ)
  have hQuadEq := matEq_trans (hExp F_ret) (matEq_trans (matEq_blocks hGr.andE₁ hGrFP.andE₂ hPF
      (matEq_refl (matMul (matMul (transpose P π ρ) J ρ π π) P ρ π ρ) ρ ρ))
    (matEq_symm (hExp F)))
  exact matAdd_congr_matEq hQuadEq
    (matEq_refl (blockDiagMat (zeroMat k k) (scaleMat c (identityMat ρ) ρ ρ) k ρ) (k + ρ) (k + ρ))

/-- Valuation monotonicity under isotropic retraction:
`colSatVal p (retractCols J U D F) ≤ colSatVal p ([U | D | F])`. -/
theorem colSatVal_retracted_le_stabilized (p J U D F π r k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hUInt : Γ ⊢[PRAAx] integralRect p U π r)
    (hDInt : Γ ⊢[PRAAx] integralRect p D π r)
    (hNπ : Γ ⊢[PRAAx] le ((r + r) + k) π)
    (hrankW : Γ ⊢[PRAAx] hasFullColRank p (hcatMat (hcatMat U D π r r) F π (r + r) k) π ((r + r) + k))
    (hrankRet : Γ ⊢[PRAAx] hasFullColRank p (retractCols J U D F π r k) π k) :
    let W := hcatMat (hcatMat U D π r r) F π (r + r) k
    let F_ret := retractCols J U D F π r k
    Γ ⊢[PRAAx] zle (colSatVal p F_ret π k) (colSatVal p W π ((r + r) + k)) := by
  intro W F_ret
  let N_W := (r + r) + k
  have hkπ : Γ ⊢[PRAAx] le k π := le_trans (ipra_le_add_left k (r + r)) hNπ
  let a_ret := colSatInv p F_ret π k
  let DtJF := matMul (matMul (transpose D π r) J r π π) F r π k
  let S_top := vcatMat (matNeg DtJF r k) (zeroMat r k) r r k
  let T_lift := blockUpperTri (identityMat (r + r)) (matMul S_top a_ret (r + r) k k) a_ret (r + r) k
  have hUD_Stop : Γ ⊢[PRAAx] matEq (matMul (hcatMat U D π r r) S_top π (r + r) k)
      (matNeg (matMul U DtJF π r k) π k) π k :=
    matEq_trans (matMul_hcat_vcat U D (matNeg DtJF r k) (zeroMat r k) π r r k)
      (matEq_trans (matAdd_congr_matEq (matMul_neg_right U DtJF π r k) (matMul_zero_right π r k D))
        (matAdd_zero_right (matNeg (matMul U DtJF π r k) π k) π k))
  have hRetSum : Γ ⊢[PRAAx] matEq (matAdd (matMul (matMul (hcatMat U D π r r) S_top π (r + r) k) a_ret π k k)
      (matMul F a_ret π k k) π k) (colSatPrim p F_ret π k) π k := by
    have hFretDef : Γ ⊢[PRAAx] matEq F_ret (matSub F (matMul U DtJF π r k) π k) π k :=
      matEq_trans (matMul_sub_left (identityMat π) (matMul (matMul U (transpose D π r) π r π) J π π π) F π π k)
        (matSub_congr_matEq (matMul_id_left F π k)
          (matEq_trans (matMul_congr_left F π π k (matMul_assoc U (transpose D π r) J π r π π))
            (matMul_assoc U (matMul (transpose D π r) J r π π) F π r π k)))
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans
      (matAdd_congr_matEq
        (matEq_trans (matMul_congr_left a_ret π k k hUD_Stop) (matMul_neg_left (matMul U DtJF π r k) a_ret π k k))
        (matEq_refl (matMul F a_ret π k k) π k))
      (matAdd_comm (matNeg (matMul (matMul U DtJF π r k) a_ret π k k) π k) (matMul F a_ret π k k) π k)
    have p2 : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (matMul_sub_left F (matMul U DtJF π r k) a_ret π k k))
      (matEq_trans (matMul_congr_left a_ret π k k (matEq_symm hFretDef)) (colSat_inv_prim p F_ret π k hp hkπ hrankRet))
    exact matEq_trans p1 p2
  have hWT_eq : Γ ⊢[PRAAx] matEq (matMul W T_lift π N_W N_W)
      (hcatMat (hcatMat U D π r r) (colSatPrim p F_ret π k) π (r + r) k) π N_W := by
    have hProdRow : Γ ⊢[PRAAx] _ := RationalBlockPartitions.product_row
      (hcatMat U D π r r) F (identityMat (r + r)) (matMul S_top a_ret (r + r) k k)
      (zeroMat k (r + r)) a_ret π (r + r) k (r + r) k
    have hL : Γ ⊢[PRAAx] matEq
        (RationalBlockPartitions.dot (hcatMat U D π r r) F (identityMat (r + r)) (zeroMat k (r + r)) π (r + r) k (r + r))
        (hcatMat U D π r r) π (r + r) :=
      matEq_trans (matAdd_congr_matEq (matMul_id_right (hcatMat U D π r r) π (r + r))
        (matMul_zero_right π k (r + r) F)) (matAdd_zero_right (hcatMat U D π r r) π (r + r))
    have hR : Γ ⊢[PRAAx] matEq
        (RationalBlockPartitions.dot (hcatMat U D π r r) F (matMul S_top a_ret (r + r) k k) a_ret π (r + r) k k)
        (colSatPrim p F_ret π k) π k :=
      matEq_trans (matAdd_congr_matEq (matEq_symm (matMul_assoc (hcatMat U D π r r) S_top a_ret π (r + r) k k))
        (matEq_refl (matMul F a_ret π k k) π k)) hRetSum
    exact matEq_trans hProdRow (matEq_hcatMat hL hR)
  have hRHSInt : Γ ⊢[PRAAx] integralRect p
      (hcatMat (hcatMat U D π r r) (colSatPrim p F_ret π k) π (r + r) k) π N_W :=
    integralRect_hcatMat p (hcatMat U D π r r) (colSatPrim p F_ret π k) π (r + r) k
      (integralRect_hcatMat p U D π r r hUInt hDInt) (colSatPrim_integral p F_ret π k hp hkπ)
  have hWTInt : Γ ⊢[PRAAx] integralRect p (matMul W T_lift π N_W N_W) π N_W :=
    RationalMatrixAlgebra.integralRect_congr_matEq p (matMul W T_lift π N_W N_W)
      (hcatMat (hcatMat U D π r r) (colSatPrim p F_ret π k) π (r + r) k) π N_W hp
      (RationalMatrixAlgebra.wellFormedRect_matMul W T_lift π N_W N_W) hWT_eq hRHSInt
  have hFacInt : Γ ⊢[PRAAx] integralRect p (matMul (colSatFactor p W π N_W) T_lift N_W N_W N_W) N_W N_W :=
    (colSat_preimage_iff p W T_lift π N_W N_W hp hNπ).iffMp hWTInt
  have hNonneg := integral_nonnegative p (matMul (colSatFactor p W π N_W) T_lift N_W N_W N_W) N_W hp
    (integralMatrix_of_integralRect hFacInt)
  have hDetT : Γ ⊢[PRAAx] rationalEq (determinant T_lift N_W) (determinant a_ret k) :=
    rationalEq_trans (determinant_blockUpperTri (identityMat (r + r)) (matMul S_top a_ret (r + r) k k) a_ret (r + r) k)
      (rationalEq_trans (rationalEq_multiply_congr (determinant_identityMat (r + r)) (rationalEq_refl (determinant a_ret k)))
        (rationalEq_trans (rationalEq_of_eq ((multiply_commutative scalarOne (determinant a_ret k)).eqTrans
            (multiply_one_right (determinant a_ret k))))
          (rationalEq_recode (determinant a_ret k))))
  have hWdet := colSatFactor_det_val p W π N_W hp hNπ hrankW
  have haRet := colSatInv_det_val p F_ret π k hp hkπ hrankRet
  have hTdet := congr_value p (determinant T_lift N_W) (determinant a_ret k) hp haRet.andE₁ hDetT
  have hProd := det_val_mul_right hp hWdet.andE₁ hTdet.andE₁
  have hValDiff : Γ ⊢[PRAAx] ZT.eq (value p (determinant (matMul (colSatFactor p W π N_W) T_lift N_W N_W N_W) N_W))
      (colSatVal p W π N_W + (-colSatVal p F_ret π k)) := by
    refine ZT.derive ?_
    have e1 := ZT.toZ_eq hProd.andE₂
    have e2 := ZT.toZ_eq hWdet.andE₂
    have e3 := ZT.toZ_eq hTdet.andE₂
    have e4 := ZT.toZ_eq haRet.andE₂
    dsimp only [a_ret] at e1 e3 e4 ⊢
    simp only [ZT.toZ_add] at e1 ⊢
    rw [e1, e2, e3, e4]
  have hAddF := zle_add (zle_congr (zt_eq_refl (ZT.ofNat zero)) hValDiff hNonneg)
    (zle_refl (colSatVal p F_ret π k))
  have hL : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero + colSatVal p F_ret π k) (colSatVal p F_ret π k) := by
    refine ZT.derive ?_
    simp only [ZT.toZ_add, ZT.toZ_ofNat, LeanProofs.IPRA.Q.mk_zero, map_zero, _root_.zero_add]
  have hR : Γ ⊢[PRAAx] ZT.eq ((colSatVal p W π N_W + (-colSatVal p F_ret π k)) + colSatVal p F_ret π k)
      (colSatVal p W π N_W) := by
    refine ZT.derive ?_
    simp only [ZT.toZ_add, ZT.toZ_neg]
    ring
  exact zle_congr hL hR hAddF

/-- Orthogonal span preservation under isotropic retraction (`LatticeCovolumes.Filling.span_retracted_of_span_wide`):
if `X` is orthogonal to `U`, `D`, and `n'`, then `retractCols J U D F π r k * v_F = X` where `v_F`
is the lower `k` rows of the canonical preimage coordinate `v := colSatInv W * colSatLeftInv W * X`. -/
theorem span_retracted_of_span_wide (p J Jinv U D F n' l X r k τ b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J (((r + r) + k) + τ) (((r + r) + k) + τ))
      J (((r + r) + k) + τ) (((r + r) + k) + τ))
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (((r + r) + k) + τ))
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) U r (((r + r) + k) + τ) r) (zeroMat r r) r r)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) D r (((r + r) + k) + τ) r) (identityMat r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) F r (((r + r) + k) + τ) k) (zeroMat r k) r k)
    (hrankW : Γ ⊢[PRAAx] hasFullColRank p (hcatMat (hcatMat U D (((r + r) + k) + τ) r r) F
      (((r + r) + k) + τ) (r + r) k) (((r + r) + k) + τ) ((r + r) + k))
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (((r + r) + k) + τ) τ)
    (hWn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (hcatMat (hcatMat U D (((r + r) + k) + τ) r r) F
      (((r + r) + k) + τ) (r + r) k) (((r + r) + k) + τ) ((r + r) + k))
      J ((r + r) + k) (((r + r) + k) + τ) (((r + r) + k) + τ)) n' ((r + r) + k) (((r + r) + k) + τ) τ)
      (zeroMat ((r + r) + k) τ) ((r + r) + k) τ)
    (hUX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) X r (((r + r) + k) + τ) b) (zeroMat r b) r b)
    (hDX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose D (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) X r (((r + r) + k) + τ) b) (zeroMat r b) r b)
    (hnX : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose n' (((r + r) + k) + τ) τ)
      J τ (((r + r) + k) + τ) (((r + r) + k) + τ)) X τ (((r + r) + k) + τ) b) (zeroMat τ b) τ b) :
    let N_W := (r + r) + k
    let π := N_W + τ
    let W := hcatMat (hcatMat U D π r r) F π (r + r) k
    let v := matMul (colSatInv p W π N_W) (matMul (colSatLeftInv p W π N_W) X N_W π b) N_W N_W b
    let v_F := subMat v (r + r) zero k b
    Γ ⊢[PRAAx] matEq (matMul (retractCols J U D F π r k) v_F π k b) X π b := by
  intro N_W π W v v_F
  let v_UD := subMat v zero zero (r + r) b
  let v_U := subMat v_UD zero zero r b
  let v_D := subMat v_UD r zero r b
  have hWv : Γ ⊢[PRAAx] matEq (matMul W v π N_W b) X π b :=
    (exists_mulVec_eq_of_orthogonal p J Jinv W n' l X N_W τ b hp hJsym hJ hrankW hn hWn hnX).andE₂
  have hv_split : Γ ⊢[PRAAx] matEq v (vcatMat (vcatMat v_U v_D r r b) v_F (r + r) k b) N_W b :=
    matEq_trans (matEq_vcat_subMat (Γ := Γ) v (r + r) k b)
      (matEq_vcatMat (matEq_vcat_subMat (Γ := Γ) v_UD r r b) (matEq_refl v_F k b))
  have hWv_exp : Γ ⊢[PRAAx] matEq (matMul W v π N_W b)
      (matAdd (matAdd (matMul U v_U π r b) (matMul D v_D π r b) π b) (matMul F v_F π k b) π b) π b := by
    have p1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right W π N_W b hv_split)
      (matMul_hcat_vcat (hcatMat U D π r r) F (vcatMat v_U v_D r r b) v_F π (r + r) k b)
    have p2 : Γ ⊢[PRAAx] _ := matMul_hcat_vcat U D v_U v_D π r r b
    exact matEq_trans p1 (matAdd_congr_matEq p2 (matEq_refl (matMul F v_F π k b) π b))
  have hv_D : Γ ⊢[PRAAx] matEq v_D (zeroMat r b) r b := by
    let UtJ := matMul (transpose U π r) J r π π
    have qX : Γ ⊢[PRAAx] matEq (matMul UtJ (matMul W v π N_W b) r π b) (zeroMat r b) r b :=
      matEq_trans (matMul_congr_right UtJ r π b hWv) hUX
    have qW : Γ ⊢[PRAAx] matEq (matMul UtJ (matMul W v π N_W b) r π b) v_D r b := by
      have k1 : Γ ⊢[PRAAx] _ := matEq_trans (matMul_congr_right UtJ r π b hWv_exp)
        (matMul_add_right UtJ (matAdd (matMul U v_U π r b) (matMul D v_D π r b) π b) (matMul F v_F π k b) r π b)
      have k2 : Γ ⊢[PRAAx] _ := matMul_add_right UtJ (matMul U v_U π r b) (matMul D v_D π r b) r π b
      have ku : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (matMul_assoc UtJ U v_U r π r b))
        (matEq_trans (matMul_congr_left v_U r r b hUU) (matMul_zero_left r r b v_U))
      have kd : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (matMul_assoc UtJ D v_D r π r b))
        (matEq_trans (matMul_congr_left v_D r r b hUD) (matMul_id_left v_D r b))
      have kf : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (matMul_assoc UtJ F v_F r π k b))
        (matEq_trans (matMul_congr_left v_F r k b hUF) (matMul_zero_left r k b v_F))
      exact matEq_trans k1 (matEq_trans (matAdd_congr_matEq (matEq_trans k2
        (matEq_trans (matAdd_congr_matEq ku kd) (matAdd_zero_left v_D r b))) kf) (matAdd_zero_right v_D r b))
    exact matEq_trans (matEq_symm qW) qX
  have hX_UF : Γ ⊢[PRAAx] matEq X (matAdd (matMul U v_U π r b) (matMul F v_F π k b) π b) π b :=
    matEq_trans (matEq_symm hWv) (matEq_trans hWv_exp (matAdd_congr_matEq
      (matEq_trans (matAdd_congr_matEq (matEq_refl (matMul U v_U π r b) π b)
        (matEq_trans (matMul_congr_right D π r b hv_D) (matMul_zero_right π r b D)))
        (matAdd_zero_right (matMul U v_U π r b) π b))
      (matEq_refl (matMul F v_F π k b) π b)))
  have hProjX : Γ ⊢[PRAAx] matEq (matMul (retractProj J U D π r) X π π b) X π b :=
    mul_retract_of_mul_zero J U D X π r b hDX
  have hProjUF : Γ ⊢[PRAAx] matEq
      (matMul (retractProj J U D π r) (matAdd (matMul U v_U π r b) (matMul F v_F π k b) π b) π π b)
      (matMul (retractCols J U D F π r k) v_F π k b) π b := by
    have p1 : Γ ⊢[PRAAx] _ := matMul_add_right (retractProj J U D π r) (matMul U v_U π r b) (matMul F v_F π k b) π π b
    have pU : Γ ⊢[PRAAx] _ := matEq_trans (matEq_symm (matMul_assoc (retractProj J U D π r) U v_U π π r b))
      (matEq_trans (matMul_congr_left v_U π r b (retractProj_mul_U_eq_zero J U D π r hJsym hUD))
        (matMul_zero_left π r b v_U))
    have pF : Γ ⊢[PRAAx] _ := matEq_symm (matMul_assoc (retractProj J U D π r) F v_F π π k b)
    exact matEq_trans p1 (matEq_trans (matAdd_congr_matEq pU pF) (matAdd_zero_left (matMul (retractCols J U D F π r k) v_F π k b) π b))
  exact matEq_trans (matEq_symm hProjUF)
    (matEq_trans (matMul_congr_right (retractProj J U D π r) π π b (matEq_symm hX_UF)) hProjX)

/-- **Stabilized retracted Jacobi identity (`LatticeCovolumes.Filling.jacobi_retracted`)**:
under isotropic stabilization by dual pair `(U, D)` (`Uᵀ J U = 0`, `Uᵀ J D = I_r`, `Uᵀ J F = 0`,
`Uᵀ J P = 0`), with `W := [U | D | F]` (`π × ((r + r) + k)`), `π = ((r + r) + k) + τ`,
`n'` `p`-primitive (`π × τ`) orthogonal to `W`, `c ≠ 0`, and `det(borderedGram J F P c) ≠ 0`:
`W` has full column rank, `perpMat J P n' c` is nonsingular, and
`val_p(det(perpMat J P n' c)) + (2 * colSatVal p W π ((r + r) + k) + ρ * val_p(c)) = val_p(det(borderedGram J F P c))`. -/
theorem jacobi_retracted (p J Jinv U D F n' l P c r k τ ρ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J (((r + r) + k) + τ) (((r + r) + k) + τ))
      J (((r + r) + k) + τ) (((r + r) + k) + τ))
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (((r + r) + k) + τ))
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) U r (((r + r) + k) + τ) r) (zeroMat r r) r r)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) D r (((r + r) + k) + τ) r) (identityMat r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) F r (((r + r) + k) + τ) k) (zeroMat r k) r k)
    (hUP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) P r (((r + r) + k) + τ) ρ) (zeroMat r ρ) r ρ)
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (((r + r) + k) + τ) τ)
    (hWn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (hcatMat (hcatMat U D (((r + r) + k) + τ) r r) F
      (((r + r) + k) + τ) (r + r) k) (((r + r) + k) + τ) ((r + r) + k))
      J ((r + r) + k) (((r + r) + k) + τ) (((r + r) + k) + τ)) n' ((r + r) + k) (((r + r) + k) + τ) τ)
      (zeroMat ((r + r) + k) τ) ((r + r) + k) τ)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (hG : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F P c (((r + r) + k) + τ) k ρ) (k + ρ))) :
    let N_W := (r + r) + k
    let π := N_W + τ
    let W := hcatMat (hcatMat U D π r r) F π (r + r) k
    Γ ⊢[PRAAx] hasFullColRank p W π N_W ⋏
      nonzero (determinant (perpMat J P n' c π τ ρ) τ) ⋏
      ZT.eq (value p (determinant (perpMat J P n' c π τ ρ) τ) +
          (ZT.ofNat two * colSatVal p W π N_W + ZT.ofNat ρ * value p c))
        (value p (determinant (borderedGram J F P c π k ρ) (k + ρ))) := by
  intro N_W π W
  have hWide := det_wide_gram_border_val p J U D F P c π r k ρ hp hJsym hUU hUD hUF hUP hG
  have hJPD := jacobi_perp_discriminant_of_det_nz p J Jinv W n' l P c N_W τ ρ hp hJsym hJ hn hWn hc hWide.andE₁
  exact .andI hJPD.andE₁ (.andI hJPD.andE₂.andE₁
    (zt_eq_trans hJPD.andE₂.andE₂ hWide.andE₂))

/-- Integral retracted upper bound combining `jacobi_retracted`, `gram_retract_border`,
and `colSatVal_retracted_le_stabilized`: under `p`-integrality of `U`, `D`,
`retractCols J U D F` has full column rank and
`val_p(det(perpMat J P n' c)) + (2 * colSatVal p (retractCols J U D F) π k + ρ * val_p(c)) ≤ val_p(det(borderedGram J F P c))`. -/
theorem jacobi_retracted_val_upper (p J Jinv U D F n' l P c r k τ ρ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hJsym : Γ ⊢[PRAAx] matEq (transpose J (((r + r) + k) + τ) (((r + r) + k) + τ))
      J (((r + r) + k) + τ) (((r + r) + k) + τ))
    (hJ : Γ ⊢[PRAAx] unimodular p J Jinv (((r + r) + k) + τ))
    (hUInt : Γ ⊢[PRAAx] integralRect p U (((r + r) + k) + τ) r)
    (hDInt : Γ ⊢[PRAAx] integralRect p D (((r + r) + k) + τ) r)
    (hUU : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) U r (((r + r) + k) + τ) r) (zeroMat r r) r r)
    (hUD : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) D r (((r + r) + k) + τ) r) (identityMat r) r r)
    (hUF : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) F r (((r + r) + k) + τ) k) (zeroMat r k) r k)
    (hUP : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U (((r + r) + k) + τ) r)
      J r (((r + r) + k) + τ) (((r + r) + k) + τ)) P r (((r + r) + k) + τ) ρ) (zeroMat r ρ) r ρ)
    (hn : Γ ⊢[PRAAx] isPrimitiveCols p n' l (((r + r) + k) + τ) τ)
    (hWn : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose (hcatMat (hcatMat U D (((r + r) + k) + τ) r r) F
      (((r + r) + k) + τ) (r + r) k) (((r + r) + k) + τ) ((r + r) + k))
      J ((r + r) + k) (((r + r) + k) + τ) (((r + r) + k) + τ)) n' ((r + r) + k) (((r + r) + k) + τ) τ)
      (zeroMat ((r + r) + k) τ) ((r + r) + k) τ)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (hG : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F P c (((r + r) + k) + τ) k ρ) (k + ρ))) :
    let N_W := (r + r) + k
    let π := N_W + τ
    let F_ret := retractCols J U D F π r k
    Γ ⊢[PRAAx] hasFullColRank p F_ret π k ⋏
      zle (value p (determinant (perpMat J P n' c π τ ρ) τ) +
          (ZT.ofNat two * colSatVal p F_ret π k + ZT.ofNat ρ * value p c))
        (value p (determinant (borderedGram J F P c π k ρ) (k + ρ))) := by
  intro N_W π F_ret
  let W := hcatMat (hcatMat U D π r r) F π (r + r) k
  have hJac := jacobi_retracted p J Jinv U D F n' l P c r k τ ρ hp hJsym hJ hUU hUD hUF hUP hn hWn hc hG
  have hGrEq := gram_retract_border J U D F P c π r k ρ hJsym hUU hUF hUP
  have hGrNz : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F_ret P c π k ρ) (k + ρ)) :=
    nonzero_of_rationalEq hG (determinant_congr_matEq _ _ (k + ρ) hGrEq)
  have hkπ : Γ ⊢[PRAAx] le k π := le_trans (ipra_le_add_left k (r + r)) (ipra_le_add_right N_W τ)
  have hrankRet : Γ ⊢[PRAAx] hasFullColRank p F_ret π k :=
    hasFullColRank_of_bordered_gram_nz p J F_ret P c π k ρ hp hkπ hGrNz
  have hLeVal := colSatVal_retracted_le_stabilized p J U D F π r k hp hUInt hDInt
    (ipra_le_add_right N_W τ) hJac.andE₁ hrankRet
  have hTwo : Γ ⊢[PRAAx] zle (ZT.ofNat two * colSatVal p F_ret π k) (ZT.ofNat two * colSatVal p W π N_W) :=
    zle_congr (zt_eq_symm (zt_two_mul_add (colSatVal p F_ret π k)))
      (zt_eq_symm (zt_two_mul_add (colSatVal p W π N_W))) (zle_add hLeVal hLeVal)
  have hSum : Γ ⊢[PRAAx] zle
      (value p (determinant (perpMat J P n' c π τ ρ) τ) +
        (ZT.ofNat two * colSatVal p F_ret π k + ZT.ofNat ρ * value p c))
      (value p (determinant (perpMat J P n' c π τ ρ) τ) +
        (ZT.ofNat two * colSatVal p W π N_W + ZT.ofNat ρ * value p c)) :=
    zle_add (zle_refl (value p (determinant (perpMat J P n' c π τ ρ) τ)))
      (zle_add hTwo (zle_refl (ZT.ofNat ρ * value p c)))
  exact .andI hrankRet (zle_congr (zt_eq_refl _) hJac.andE₂.andE₂ hSum)

end LeanProofs.IPRA.Analysis.RationalLocalJacobiRetraction
