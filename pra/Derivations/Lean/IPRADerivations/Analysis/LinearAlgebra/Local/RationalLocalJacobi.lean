import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAssociativity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvester
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantValuation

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
open LeanProofs.IPRA (zero_add add_assoc le_add_right eq_add_of_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalScalarPowerGaussianEmbedding (power)
open RationalDivision
  (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_multiply_congr)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero value congr_value value_eq_of_unit_mul value_power)
open RationalPrimeValuationOrder (value_one zle_congr nonzero_of_rationalEq)
open RationalMatrixAlgebra
  (matMul_inverse_pair_right identityMat subst_identityMat unimodular
   unimodular_det_unit integralRect integralRect_matMul integralMatrix_of_integralRect
   subst_integralRect matEq matEq_refl matEq_symm matEq_trans subst_matEq matMul matMul_congr_left
   matMul_congr_right matMul_assoc matMul_id_left subst_matMul determinant_congr
   determinant_congr_matEq determinant_identityMat)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalBlockMatrices
  (subMat hcatMat subst_hcatMat vcatMat subst_vcatMat blockDiagMat subst_blockDiagMat shiftPermMat
   shiftPermInvMat shiftPerm_inv)
open RationalBlockTriangular
  (zeroMat subst_zeroMat matAdd subst_matAdd matAdd_congr_matEq matEq_hcatMat matEq_vcatMat
   matEq_blockDiagMat matMul_vcat_left matMul_hcat_vcat matMul_blockDiag_vcat blockLowerTri
   blockUpperTri determinant_blockLowerTri_id_left determinant_blockUpperTri determinant_transpose
   transpose_zeroMat transpose_identityMat transpose_vcatMat transpose_hcatMat
   shiftPermMat_unimodular)
open RationalBlockPartitions
  (blocks subst_blocks interchange unimodular_blockDiag first_cols_mul_blockDiag)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalLocalInversion
  (scaleMat subst_scaleMat determinant_scaleMat ratSmithL ratSmithLinv ratSmithInv subst_ratSmithInv
   ratSmithInv_mul_right ratSmithInv_mul_left rat_local_smith_unimodular_left)
open RationalLocalClearing (rowClearMat rowClearMat_det_val rowClearMat_clears)
open RationalLocalLattice
  (matMul_hcat_right rowBasisCoord subst_rowBasisCoord rowBasisSpan subst_rowBasisSpan rowBasis
   subst_rowBasis rowLatticeVal subst_rowLatticeVal hasFullColRank rowBasisCoord_integral
   rowBasisSpan_integral rowBasis_span_eq rowBasis_det_val fullColRank_of_witness
   rowLatticeVal_antitone)
open RationalLocalOptimalCarry (transpose_congr_matEq ratSmithInv_det_val)
open RationalLocalDefect
  (matEq_subMat matMul_subMat_rows matEq_subMat_vcat_top matEq_subMat_vcat_bot matEq_shiftPerm_vcat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Arithmetic and submatrix lemmas -/

theorem subMat_congr {A A' r0 r0' c0 c0' M M' N N' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr0 : Γ ⊢[PRAAx] r0 ≐ r0') (hc0 : Γ ⊢[PRAAx] c0 ≐ c0')
    (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N') :
    Γ ⊢[PRAAx] subMat A r0 c0 M N ≐ subMat A' r0' c0' M' N' :=
  RationalLocalDefect.subMat_congr_args hA hr0 hc0 hM hN

theorem matEq_of_eq {A B M N : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] matEq A B M N :=
  RationalMatrixAlgebra.matEq_of_eq h

theorem subMat_subMat (A r0 c0 M N r1 c1 m k : PTm n)
    (hm : Γ ⊢[PRAAx] le (r1 + m) M) (hn : Γ ⊢[PRAAx] le (c1 + k) N) :
    Γ ⊢[PRAAx] matEq (subMat (subMat A r0 c0 M N) r1 c1 m k)
      (subMat A (r0 + r1) (c0 + c1) m k) m k :=
  RationalLocalDefect.matEq_nested_subMat A r0 c0 M N r1 c1 m k hm hn

export RationalLocalLattice (matEq_subMat_identityMat)

theorem det_val_mul_right {p A B m : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul A B m m m) m) ⋏
      ZT.eq (value p (determinant (matMul A B m m m) m))
        (value p (determinant A m) + value p (determinant B m)) :=
  RationalDeterminantValuation.det_val_mul_right hp hA hB

theorem det_val_split_mul {p A B C m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (heq : Γ ⊢[PRAAx] matEq A (matMul B C m m m) m m)
    (hA : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] (nonzero (determinant B m) ⋏ nonzero (determinant C m)) ⋏
      ZT.eq (value p (determinant A m)) (value p (determinant B m) + value p (determinant C m)) := by
  have split := RationalDeterminantValuation.det_val_split_mul hp heq hA
  exact .andI (.andI split.andE₁ split.andE₂.andE₁) split.andE₂.andE₂

/-! ## Section 0: Block Matrix Algebra, Jacobi Complementary Minors, and Hyperbolic Border Swap -/

/-- Square matrix left/right inverse commutativity (`A * B = I_m ⇒ B * A = I_m` and
both factors are nonsingular). -/
theorem matMul_eq_one_comm (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hAB : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ nonzero (determinant B m) ⋏
      matEq (matMul B A m m m) (identityMat m) m m := by
  have hId := nonzero_of_rationalEq (value_one p hp).andE₁ (determinant_identityMat m)
  have h := (det_val_split_mul hp (matEq_symm hAB) hId).andE₁
  exact .andI h.andE₁ (.andI h.andE₂ (RationalLocalDefect.matMul_left_inv_right p A B m hp h.andE₂ hAB))

export RationalBlockPartitions (matEq_dim_congr integralRect_dim_congr hcatMat_assoc vcatMat_assoc
  hcatMat_zeroMat vcatMat_zeroMat blockDiagMat_zeroMat blockDiagMat_assoc)

export RationalBlockPartitions (matEq_blocks matEq_blocks_subMat matEq_dot blocks_mul_blocks matAdd_hcatMat
  matAdd_vcatMat blocks_add_blocks matMul_vcat_hcat_blocks transpose_blocks)

/-- Valuation and nonzeroness of the determinant of `scaleMat s (identityMat m) m m`. -/
theorem val_determinant_scaleMat_id (p s m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzero s) :
    Γ ⊢[PRAAx] nonzero (determinant (scaleMat s (identityMat m) m m) m) ⋏
      ZT.eq (value p (determinant (scaleMat s (identityMat m) m m) m)) (ZT.ofNat m * value p s) := by
  have hDet : Γ ⊢[PRAAx] rationalEq (determinant (scaleMat s (identityMat m) m m) m) (power s m) :=
    ipra_chain rationalEq_trans [determinant_scaleMat s (identityMat m) m,
      rationalEq_multiply_congr (rationalEq_refl (power s m)) (determinant_identityMat m),
      RationalDivision.rationalEq_multiply_one_right _]
  have hPow := value_power p s m hp hs
  have hc := congr_value p (determinant (scaleMat s (identityMat m) m m) m) (power s m) hp
    hPow.andE₁ hDet
  exact .andI hc.andE₁ (ZT.eq_trans hc.andE₂ hPow.andE₂)

/-- Restrict a matrix product to any consecutive rows, using the given
representatives for those rows on the left and on the right. -/
private theorem mul_rows {X A Y R S i m N : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul X A N N N) Y N N)
    (hm : Γ ⊢[PRAAx] le (i + m) N)
    (hX : Γ ⊢[PRAAx] matEq (subMat X i zero m N) R m N)
    (hY : Γ ⊢[PRAAx] matEq (subMat Y i zero m N) S m N) :
    Γ ⊢[PRAAx] matEq (matMul R A m N N) S m N := by
  refine matEq_trans (matMul_congr_left A m N N (matEq_symm hX)) ?_
  refine matEq_trans (matMul_subMat_rows X A i m N N N hm) ?_
  exact matEq_trans (matEq_subMat hm (le_congr (zero_add N).eqSymm (.eqRefl N) (le_refl N)) h) hY

private theorem identity_rows (a b : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat (identityMat (a + b)) zero zero a (a + b))
        (hcatMat (identityMat a) (zeroMat a b) a a b) a (a + b) ⋏
      matEq (subMat (identityMat (a + b)) a zero b (a + b))
        (hcatMat (zeroMat b a) (identityMat b) b a b) b (a + b) := by
  have h := RationalBlockPartitions.identity_blocks (Γ := Γ) a b
  have ha : Γ ⊢[PRAAx] le (zero + a) (a + b) :=
    le_congr (zero_add a).eqSymm (.eqRefl _) (le_add_right a b)
  have hn : Γ ⊢[PRAAx] le (zero + (a + b)) (a + b) :=
    le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)
  exact .andI (matEq_trans (matEq_subMat ha hn h) (matEq_subMat_vcat_top _ _ _ _ _))
    (matEq_trans (matEq_subMat (le_refl _) hn h) (matEq_subMat_vcat_bot _ _ _ _ _))

private theorem determinant_blockUpperTri_id_right (A B a b : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockUpperTri A B (identityMat b) a b) (a + b))
      (determinant A a) :=
  ipra_chain rationalEq_trans [determinant_blockUpperTri A B (identityMat b) a b,
    rationalEq_multiply_congr (rationalEq_refl _) (determinant_identityMat b),
    RationalDivision.rationalEq_multiply_one_right _]

private theorem determinant_of_product {U A L N u l : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul U A N N N) L N N)
    (hu : Γ ⊢[PRAAx] rationalEq (determinant U N) u)
    (hl : Γ ⊢[PRAAx] rationalEq (determinant L N) l) :
    Γ ⊢[PRAAx] rationalEq (multiply u (determinant A N)) l :=
  rationalEq_trans (rationalEq_symm
    (RationalMatrixAlgebra.determinant_of_factorization h hu (rationalEq_refl _))) hl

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
    have idRows := identity_rows (Γ := Γ) a b
    have ha : Γ ⊢[PRAAx] le (zero + a) (a + b) :=
      le_congr (zero_add a).eqSymm (.eqRefl _) (le_add_right a b)
    have hTop := mul_rows hinv ha (RationalLocalDefect.matEq_subMat_hcat Ainv zero zero a a b (zero_add a)) idRows.andE₁
    have hBot := mul_rows (matMul_id_left A (a + b) (a + b)) (le_refl _)
      idRows.andE₂ (RationalLocalDefect.matEq_subMat_hcat A a zero b a b (zero_add a))
    exact matEq_trans (matMul_vcat_left _ _ A a b (a + b) (a + b)) (matEq_vcatMat hTop hBot)
  exact determinant_of_product hU_mul_A
    (determinant_blockUpperTri_id_right Ainv11 Ainv12 a b)
    (determinant_blockLowerTri_id_left A21 A22 a b)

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
    have idRows := identity_rows (Γ := Γ) a b
    have ha : Γ ⊢[PRAAx] le (zero + a) (a + b) :=
      le_congr (zero_add a).eqSymm (.eqRefl _) (le_add_right a b)
    have hTop := mul_rows (matMul_id_left A (a + b) (a + b)) ha
      idRows.andE₁ (RationalLocalDefect.matEq_subMat_hcat A zero zero a a b (zero_add a))
    have hBot := mul_rows hinv (le_refl _) (RationalLocalDefect.matEq_subMat_hcat Ainv a zero b a b (zero_add a)) idRows.andE₂
    exact matEq_trans (matMul_vcat_left _ _ A a b (a + b) (a + b)) (matEq_vcatMat hTop hBot)
  exact determinant_of_product hL_mul_A
    (determinant_blockLowerTri_id_left Ainv21 Ainv22 a b)
    (determinant_blockUpperTri_id_right A11 A12 a b)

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
  have dim : Γ ⊢[PRAAx] N' ≐ N := add_assoc r r k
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
    ipra_rw [dim] using [subst_matEq, subst_vcatMat]
    exact matEq_trans hM1 (matEq_symm (matEq_dim_congr dim (.eqRefl N) (vcatMat_assoc R0 R1 R2 r r k N)))
  let P := blockDiagMat (shiftPermMat r r) (identityMat k) (r + r) k
  have hP_mul_M : Γ ⊢[PRAAx] matEq (matMul P M N' N' N')
      (blockUpperTri (identityMat r) (hcatMat H Y r r k) (blockLowerTri (identityMat r) Z G r k) r (r + k))
      N N := by
    have product := matEq_trans (matMul_congr_right P N' N' N' hM_rows)
      (matMul_blockDiag_vcat (shiftPermMat r r) (identityMat k) (vcatMat R0 R1 r r N) R2 (r + r) k N')
    refine matEq_trans (matEq_dim_congr dim dim product) ?_
    ipra_rw [dim] using [subst_matEq, subst_vcatMat, subst_matMul]
    have swap := matEq_vcatMat (matEq_shiftPerm_vcat (Γ := Γ) R0 R1 r r N) (matMul_id_left R2 k N)
    refine matEq_trans (matEq_dim_congr dim (.eqRefl N)
      (matEq_trans swap (vcatMat_assoc R1 R0 R2 r r k N))) ?_
    have hLow : Γ ⊢[PRAAx] matEq (vcatMat R0 R2 r k N)
        (hcatMat (zeroMat (r + k) r) (blockLowerTri (identityMat r) Z G r k) (r + k) r (r + k))
        (r + k) N := by
      have hi : Γ ⊢[PRAAx] _ := matEq_symm (interchange (zeroMat r r) (hcatMat (identityMat r) (zeroMat r k) r r k)
        (zeroMat k r) (hcatMat Z G k r k) r k r (r + k))
      dsimp only [blockLowerTri, blocks]
      exact matEq_trans hi (matEq_hcatMat (vcatMat_zeroMat (Γ := Γ) r k r)
        (matEq_refl (vcatMat (hcatMat (identityMat r) (zeroMat r k) r r k) (hcatMat Z G k r k) r k (r + k))
          (r + k) (r + k)))
    exact matEq_vcatMat (matEq_refl R1 r N) hLow
  have hDetP : Γ ⊢[PRAAx] rationalEq (determinant P N') (determinant (shiftPermMat r r) (r + r)) :=
    RationalBlockMatrices.determinant_blockDiag_id_right _ _ _
  have hDetRHS : Γ ⊢[PRAAx] rationalEq
      (determinant (blockUpperTri (identityMat r) (hcatMat H Y r r k)
        (blockLowerTri (identityMat r) Z G r k) r (r + k)) N)
      (determinant G k) :=
    ipra_chain rationalEq_trans [determinant_blockUpperTri (identityMat r) (hcatMat H Y r r k)
      (blockLowerTri (identityMat r) Z G r k) r (r + k),
      rationalEq_multiply_congr (determinant_identityMat r) (determinant_blockLowerTri_id_left Z G r k),
      RationalDivision.rationalEq_multiply_one_left _]
  have hDetMul : Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (shiftPermMat r r) (r + r)) (determinant M N))
      (determinant G k) := by
    have hTri := rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl _) dim)) hDetRHS
    refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
      (rationalEq_of_eq (determinant_congr (.eqRefl M) dim.eqSymm))) ?_
    exact determinant_of_product (matEq_dim_congr dim.eqSymm dim.eqSymm hP_mul_M) hDetP hTri
  have hDetInvEq : Γ ⊢[PRAAx] rationalEq (determinant (shiftPermInvMat r r) (r + r))
      (determinant (shiftPermMat r r) (r + r)) :=
    rationalEq_trans (rationalEq_symm (determinant_congr_matEq _ _ (r + r)
        (RationalBlockTriangular.transpose_shiftPermMat r r)))
      (determinant_transpose (shiftPermMat r r) (r + r))
  refine .andI hDetMul ?_
  exact rationalEq_trans (rationalEq_symm (RationalMatrixAlgebra.determinant_of_factorization
    (shiftPerm_inv r r) (rationalEq_refl _) hDetInvEq)) (determinant_identityMat (r+r))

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
  exact value_eq_of_unit_mul hp hSunit hSw.andE₁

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

open RationalBorderMetric (bordered bordered_blocks)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

private theorem pad_border (C a b c : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (zeroMat (a + b) (a + b)) C (a + b) c)
      (blockDiagMat (zeroMat a a) (blockDiagMat (zeroMat b b) C b c) a (b + c))
      ((a + b) + c) ((a + b) + c) :=
  matEq_trans (matEq_blockDiagMat (matEq_symm (blockDiagMat_zeroMat a b)) (matEq_refl C c c))
    (blockDiagMat_assoc _ _ C a b c)

private theorem gram_reindex (J : PTm n) {X Y C D π m k : PTm n}
    (hd : Γ ⊢[PRAAx] m ≐ k) (hX : Γ ⊢[PRAAx] matEq X Y π k) (hC : Γ ⊢[PRAAx] matEq C D k k) :
    Γ ⊢[PRAAx] matEq (matAdd (metricGram J X π m) C m m)
      (matAdd (metricGram J Y π k) D k k) k k := by
  ipra_rw [hd] using [subst_matEq, subst_matAdd, subst_metricGram]
  exact matAdd_congr_matEq (RationalGramPullback.metricGram_congr_matEq (matEq_refl J π π) hX) hC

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
    (add_assoc (r + r) k ρ).eqTrans (add_assoc r r (k + ρ))
  have hColReassoc : Γ ⊢[PRAAx] matEq (hcatMat W P π ((r + r) + k) ρ)
      (hcatMat U (hcatMat D Z π r (k + ρ)) π r (r + (k + ρ))) π M_dim := by
    have p1 : Γ ⊢[PRAAx] _ := hcatMat_assoc (hcatMat U D π r r) F P π (r + r) k ρ
    have p2 : Γ ⊢[PRAAx] _ := hcatMat_assoc U D Z π r r (k + ρ)
    exact matEq_trans (matEq_dim_congr (.eqRefl π) hDim p1)
      (matEq_dim_congr (.eqRefl π) (add_assoc r r (k + ρ)) p2)
  have hUZ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) Z r π (k + ρ))
      (zeroMat r (k + ρ)) r (k + ρ) :=
    ipra_chain matEq_trans [matMul_hcat_right (matMul (transpose U π r) J r π π) F P r π k ρ,
      matEq_hcatMat hUF hUP, hcatMat_zeroMat r k ρ]
  let Q := hcatMat D Z π r (k + ρ)
  let C' := blockDiagMat (zeroMat k k) C k ρ
  let E := blockDiagMat (zeroMat r r) C' r (k + ρ)
  have hDiagC := matEq_trans (matEq_dim_congr hDim hDim (pad_border C (r + r) k ρ))
    (matEq_dim_congr (add_assoc r r (k + ρ)) (add_assoc r r (k + ρ)) (pad_border C' r r (k + ρ)))
  have hUQ : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose U π r) J r π π) Q r π (r + (k + ρ)))
      (hcatMat (identityMat r) (zeroMat r (k + ρ)) r r (k + ρ)) r (r + (k + ρ)) :=
    matEq_trans (matMul_hcat_right _ D Z r π r (k + ρ)) (matEq_hcatMat hUD hUZ)
  have hQU : Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose Q π (r + (k + ρ))) J (r + (k + ρ)) π π) U (r + (k + ρ)) π r)
      (vcatMat (identityMat r) (zeroMat (k + ρ) r) r (k + ρ) r) (r + (k + ρ)) r := by
    refine matEq_trans ?_ (matEq_trans (transpose_congr_matEq hUQ) ?_)
    · ipra_mat_expr [hJsym]
    · exact matEq_trans (transpose_hcatMat _ _ r r (k + ρ))
        (matEq_vcatMat (transpose_identityMat r) (transpose_zeroMat r (k + ρ)))
  have hGramPattern : Γ ⊢[PRAAx] matEq (bordered J C W P π ((r + r) + k) ρ)
      (hypBorderMat H Y Z' G r (k + ρ)) M_dim M_dim :=
    ipra_chain matEq_trans [gram_reindex J hDim hColReassoc hDiagC,
      bordered_blocks J U Q E π r (r + (k + ρ)),
      matEq_blocks hUU hUQ hQU (bordered_blocks J D Z C' π r (k + ρ))]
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
  exact (value_eq_of_unit_mul hp hSunit hDetEq).andE₁.impE hG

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
    le_congr (zero_add σ).eqSymm (.eqRefl π) hσπ
  refine .andI hPrim (.andI hLeft ?_)
  exact ipra_chain matEq_trans [
    matEq_symm (RationalLocalDefect.subMat_matMul (ratSmithL p F π σ) (ratSmithLinv p F π σ)
      zero zero σ σ π π π h0σ h0σ),
    matEq_subMat h0σ h0σ hLLinv, matEq_subMat_identityMat σ π hσπ]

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
  ipra_mat_mul [colSat_factorization p F π σ hp hσπ, colSatInv_mul_right p F π σ hp hσπ hrank]

/-- Universal preimage characterization (`preimageLattice = colSatFactor⁻¹(ℤ_(p)^σ)`):
`F * Y` is `p`-integral iff `colSatFactor p F π σ * Y` is `p`-integral. -/
theorem colSat_preimage_iff (p F Y π σ m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p (matMul F Y π σ m) π m)
      (integralRect p (matMul (colSatFactor p F π σ) Y σ σ m) σ m) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp, hσπ]
    ipra_mat_integral [colSatLeftInv_integral p F π σ hp hσπ] using
      (matMul_assoc (colSatLeftInv p F π σ) F Y σ π σ m)
  · ipra_enter [h] with [hp, hσπ]
    ipra_mat_integral [colSatPrim_integral p F π σ hp hσπ] using
      (matEq_symm (RationalMatrixAlgebra.matMul_replace_left Y m
        (matEq_symm (colSat_factorization p F π σ hp hσπ))))

/-- When `F` is `p`-integral of full column rank, `0 ≤ colSatVal p F π σ`. -/
theorem colSatVal_nonneg_of_integral (p F π σ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π) (hF : Γ ⊢[PRAAx] integralRect p F π σ)
    (hrank : Γ ⊢[PRAAx] hasFullColRank p F π σ) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (colSatVal p F π σ) := by
  have hDet := colSatFactor_det_val p F π σ hp hσπ hrank
  have hNonneg := integral_nonnegative p (colSatFactor p F π σ) σ hp
    (integralMatrix_of_integralRect (colSatFactor_integral p F π σ hp hσπ hF))
  exact zle_congr (ZT.eq_refl _) hDet.andE₂ hNonneg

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
    dsimp only [L', D, Xprim]
    ipra_mat_mul [matEq_symm (colSat_factorization p X π σ hp hσπ), hLX]
  have hDL' := (matMul_eq_one_comm p L' D σ hp hL'D).andE₂.andE₂
  have hDim : Γ ⊢[PRAAx] σ + d ≐ π := (eq_add_of_le hσπ).eqSymm
  have hD : Γ ⊢[PRAAx] unimodular p D L' σ := .andI hDInt (.andI hL'Int (.andI hDL' hL'D))
  have hBlock := unimodular_blockDiag hp hD (RationalMatrixAlgebra.unimodular_identity p d hp)
  have hBlock := RationalLocalDefect.unimodular_congr_size hDim hBlock
  have hSm := RationalMatrixAlgebra.unimodular_symm p Lmat Linv π (rat_local_smith_unimodular_left p X π σ hp)
  refine .andI (RationalMatrixAlgebra.unimodular_comp p _ _ _ _ π hp hSm hBlock) ?_
  exact matEq_trans (first_cols_mul_blockDiag Linv D (identityMat d) π σ d hDim)
    (matEq_symm (colSat_factorization p X π σ hp hσπ))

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
    matMul_inverse_pair_right K σ hLF
  have hKLF_det : Γ ⊢[PRAAx] nonzero (determinant (matMul KL F σ π σ) σ) :=
    nonzero_of_rationalEq hKdet.andE₁ (determinant_congr_matEq _ K σ hKLF_eq)
  exact fullColRank_of_witness p F KL π σ hp hσπ hKL_int hKLF_det

/-- Invertibility of `borderedGram J F P c π σ ρ` (with `σ ≤ π`) implies `hasFullColRank p F π σ`. -/
theorem hasFullColRank_of_bordered_gram_nz (p J F P c π σ ρ : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hσπ : Γ ⊢[PRAAx] le σ π)
    (hN : Γ ⊢[PRAAx] nonzero (determinant (borderedGram J F P c π σ ρ) (σ + ρ))) :
    Γ ⊢[PRAAx] hasFullColRank p F π σ := by
  exact hasFullColRank_of_leftInv p F _ π σ hp hσπ
    (RationalBorderMetric.border_reader (J := J) (C := scaleMat c (identityMat ρ) ρ ρ)
      (W := F) (P := P) (b := π) (p := σ) (q := ρ) hN)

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
    dsimp only [L2]
    ipra_mat_expr [hPQ]
  have hL2n : Γ ⊢[PRAAx] matEq (matMul L2 n' τ π τ) (identityMat τ) τ τ := by
    dsimp only [L2]
    ipra_mat_expr [hPn, hln]
  have hProd : Γ ⊢[PRAAx] matEq (matMul B' B (σ + τ) π (σ + τ))
      (blocks (identityMat σ) (zeroMat σ τ) (zeroMat τ σ) (identityMat τ) σ τ σ τ)
      (σ + τ) (σ + τ) :=
    matEq_trans (matMul_vcat_hcat_blocks P L2 Q n' σ τ π σ τ)
      (matEq_blocks hPQ hPn hL2Q hL2n)
  exact matEq_trans hProd (matEq_symm (RationalBlockPartitions.identity_blocks σ τ))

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
  let P := matMul (transpose Fprim π σ) J σ π π
  let Q := matMul Jinv (transpose r σ π) π π σ
  let B := orthBasisMat p Jinv F n' σ τ
  let B' := orthBasisInv p J Jinv F l σ τ
  have hσπ : Γ ⊢[PRAAx] le σ π := le_add_right σ τ
  have hJInt := hJ.andE₁
  have hJinvInt := hJ.andE₂.andE₁
  have hJJinv := hJ.andE₂.andE₂.andE₁
  have hPrim := colSat_prim_isPrimitive p F π σ hp hσπ
  have hBInt : Γ ⊢[PRAAx] integralRect p B π π := by
    dsimp only [B, orthBasisMat]
    ipra_mat_integral [hPrim.andE₂.andE₁, hn.andE₁]
  have hB'Int : Γ ⊢[PRAAx] integralRect p B' π π := by
    dsimp only [B', orthBasisInv]
    ipra_mat_integral [hPrim.andE₁, hPrim.andE₂.andE₁, hn.andE₂.andE₁]
  have hPQ : Γ ⊢[PRAAx] matEq (matMul P Q σ π σ) (identityMat σ) σ σ := by
    dsimp only [P, Q, Fprim, r]
    ipra_mat_expr [hJJinv, transpose_congr_matEq hPrim.andE₂.andE₂]
  have hPn : Γ ⊢[PRAAx] matEq (matMul P n' σ π τ) (zeroMat σ τ) σ τ := by
    dsimp only [P, Fprim]
    ipra_mat_expr [transpose_congr_matEq (matEq_symm (colSat_inv_prim p F π σ hp hσπ hrank)), hFn]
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
  have hσπ : Γ ⊢[PRAAx] le σ π := le_add_right σ τ
  have hUnim := orthBasis_unimodular p J Jinv F n' l σ τ hp hJ hrank hn hFn
  have hBB' := hUnim.andE₂.andE₂.andE₁
  have hJinvJ : Γ ⊢[PRAAx] matEq (matMul Jinv J π π π) (identityMat π) π π := hJ.andE₂.andE₂.andE₂
  let Z := vcatMat (matMul r X σ π b) (zeroMat τ b) σ τ b
  have hBTJX : Γ ⊢[PRAAx] matEq (matMul (transpose B π π) (matMul J X π π b) π π b) Z π b := by
    refine matEq_trans (matMul_congr_left (matMul J X π π b) π π b (transpose_hcatMat Q n' π σ τ))
      (matEq_trans (matMul_vcat_left _ _ _ σ τ π b) (matEq_vcatMat ?_ ?_))
    · dsimp only [Q]
      ipra_mat_expr [matEq_symm hJsym, transpose_congr_matEq hJ.andE₂.andE₂.andE₁]
    · ipra_mat_mul [hnX]
  have read : Γ ⊢[PRAAx] matEq (matMul (transpose B' π π) Z π π b)
      (matMul (transpose P σ π) (matMul r X σ π b) π σ b) π b :=
    matEq_trans (matMul_congr_left Z π π b (transpose_vcatMat P L2 σ τ π))
      (matEq_trans (matMul_hcat_vcat _ _ _ (zeroMat τ b) π σ τ b) (by ipra_mat_expr))
  have hFirst : Γ ⊢[PRAAx] matEq (matMul Fprim (matMul r X σ π b) π σ b) X π b := by
    refine matEq_trans ?_ (matEq_trans (matMul_congr_right Jinv π π b (matEq_symm read)) ?_)
    · dsimp only [P]
      ipra_mat_expr [hJsym, hJinvJ]
    · ipra_mat_expr [matEq_symm hBTJX, transpose_congr_matEq hBB', hJinvJ]
  have hSecond : Γ ⊢[PRAAx] matEq (matMul F (matMul a (matMul r X σ π b) σ σ b) π σ b) X π b := by
    dsimp only [a]
    dsimp only [Fprim] at hFirst
    ipra_mat_mul [colSat_inv_prim p F π σ hp hσπ hrank, hFirst]
  exact .andI hFirst hSecond

end LeanProofs.IPRA.Analysis.RationalLocalJacobi


