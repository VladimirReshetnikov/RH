import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGramDefect

/-! # Bounding a filtered defect by lifting auxiliary rows

Take p-integral combinations of the original rows. Suppose the resulting
rows kill the first block and have integral, nonsingular image on the
last block. The valuation of this image bounds the filtered defect.
To see this, put the rows under a basis for the first image. The
difference is the valuation of an integral change of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero value congr_value)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDivision (rationalEq_symm)
open RationalMatrixAlgebra
open RationalBlockMatrices (vcatMat hcatMat integralRect_vcatMat)
open RationalBlockTriangular (zeroMat blockUpperTri matMul_vcat_left matEq_hcatMat
  matEq_vcatMat determinant_blockUpperTri_val)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalLocalLattice
open RationalLocalDefect (filteredKernelMat filtered_stack_defect_eq)
open private det_val_mul_right from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_left_bound (p A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (rows : Γ ⊢[PRAAx] integralRect p A m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (matMul A B m m m) m)) :
    Γ ⊢[PRAAx] zle (value p (determinant B m))
      (value p (determinant (matMul A B m m m) m)) := by
  have factors := (nonzero_multiply_iff _ _).iffMp
    (nonzero_of_rationalEq nz (rationalEq_symm (determinant_matMul A B m)))
  have split := (det_val_mul_right hp factors.andE₁ factors.andE₂).andE₂
  have pos := integral_nonnegative p A m hp (integralMatrix_of_integralRect rows)
  ipra_zle zsl pos with ZT.toZ_eq split

theorem lift_triangular (R F Y Z u c : PTm n)
    (kill : Γ ⊢[PRAAx] matEq (matMul F (matMul R Y (u+c) (u+c) u) c (u+c) u)
      (zeroMat c u) c u) :
    let N := u+c
    let A := matMul R Y N N u
    let D := matMul R Z N N c
    ∀ P : PTm n, Γ ⊢[PRAAx] matEq
      (matMul (vcatMat P F u c N) (matMul R (hcatMat Y Z N u c) N N N) N N N)
      (blockUpperTri (matMul P A u N u) (matMul P D u N c) (matMul F D c N c) u c) N N := by
  intro N A D P
  refine matEq_trans (matMul_congr_right _ N N N (matMul_hcat_right R Y Z N N u c)) ?_
  refine matEq_trans (matMul_vcat_left P F _ u c N N) (matEq_vcatMat ?_ ?_)
  · exact matMul_hcat_right P A D u N u c
  · exact matEq_trans (matMul_hcat_right F A D c N u c)
      (matEq_hcatMat kill (matEq_refl _ c c))

theorem lift_bound (p R F Y Z u c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (rows : Γ ⊢[PRAAx] integralRect p F c (u+c))
    (kill : Γ ⊢[PRAAx] matEq (matMul F (matMul R Y (u+c) (u+c) u) c (u+c) u)
      (zeroMat c u) c u)
    (rank : Γ ⊢[PRAAx] hasFullColRank p (matMul R Y (u+c) (u+c) u) (u+c) u)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (matMul F (matMul R Z (u+c) (u+c) c) c (u+c) c) c)) :
    let N := u+c
    let B := hcatMat Y Z N u c
    Γ ⊢[PRAAx] zle
      (value p (determinant (matMul R B N N N) N) - rowLatticeVal p (matMul R Y N N u) N u)
      (value p (determinant (matMul F (matMul R Z N N c) c N c) c)) := by
  intro N B
  let A := matMul R Y N N u
  let D := matMul R Z N N c
  let P := rowBasisCoord p A N u
  let E := vcatMat P F u c N
  let J := matMul R B N N N
  have small : Γ ⊢[PRAAx] le u N := le_add_right u c
  have top := rowBasis_det_val p A N u hp small rank
  have tri := determinant_blockUpperTri_val p (rowBasis p A N u) (matMul P D u N c)
    (matMul F D c N c) u c hp top.andE₁ nz
  have eq := congr_value p (determinant (matMul E J N N N) N) _ hp tri.andE₁
    (determinant_congr_matEq _ _ N (lift_triangular R F Y Z u c kill P))
  have integral := integralRect_vcatMat p P F u c N (rowBasisCoord_integral p A N u hp small) rows
  have bound := integral_left_bound p E J N hp integral eq.andE₁
  ipra_zle zsl bound with -ZT.toZ_eq eq.andE₂ - ZT.toZ_eq tri.andE₂ - ZT.toZ_eq top.andE₂

theorem filtered_kernel_lift (p T C Y Z M u c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (u+c) M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M (u+c))
    (basis : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u+c) u c) (u+c)))
    (rows : Γ ⊢[PRAAx] integralRect p C c M)
    (kill : Γ ⊢[PRAAx] matEq (matMul (matMul C T c M (u+c)) Y c (u+c) u) (zeroMat c u) c u)
    (clear : Γ ⊢[PRAAx] integralRect p (matMul (matMul C T c M (u+c)) Z c (u+c) c) c c)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (matMul (matMul C T c M (u+c)) Z c (u+c) c) c)) :
    let N := u+c
    Γ ⊢[PRAAx] zle (value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c))
      (value p (determinant (matMul (matMul C T c M N) Z c N c) c)) := by
  intro N
  let R := filteredRowBasis p T Z M N c
  let W := matMul C T c M N
  have defect := filtered_stack_defect_eq p T Y Z M u c hp size rank basis
  have rv := filteredRowBasis_det_val p T Z M N c hp size rank
  have prod := det_val_mul_right hp rv.andE₁ basis
  have aux (F : PTm n) (int : Γ ⊢[PRAAx] integralRect p F c N)
      (eq : Γ ⊢[PRAAx] matEq W (matMul F R c N N) c N) :
      Γ ⊢[PRAAx] zle (value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c))
        (value p (determinant (matMul W Z c N c) c)) := by
    have mul (X k : PTm n) : Γ ⊢[PRAAx] matEq (matMul F (matMul R X N N k) c N k)
        (matMul W X c N k) c k :=
      matEq_symm (matEq_trans (matMul_congr_left X c N k eq) (matMul_assoc F R X c N N k))
    have val := congr_value p _ _ hp nz (determinant_congr_matEq _ _ c (mul Z c))
    have bound := lift_bound p R F Y Z u c hp int (matEq_trans (mul Y u) kill) defect.andE₁ val.andE₁
    ipra_zle zsl bound with -ZT.toZ_eq val.andE₂ + ZT.toZ_eq prod.andE₂ +
      ZT.toZ_eq rv.andE₂ + ZT.toZ_eq defect.andE₂.andE₂.andE₂
  have factor := filteredRowBasis_universal_factor p T Z C c M N c hp size rows clear
  exact aux _ factor.andE₁ factor.andE₂

#print axioms integral_left_bound
#print axioms lift_bound
#print axioms filtered_kernel_lift

end LeanProofs.IPRA.Analysis.RationalGramDefect
