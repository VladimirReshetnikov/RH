import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGramDefect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLifting

/-! # An auxiliary lift attaining the filtered defect

Use the lower rows of the left Smith transform on the filtered first
block. Multiplying by the filtered basis coordinates expresses these
rows directly in the original system. This gives a minimizing lift
even when no auxiliary columns are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero value congr_value)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalLocalInversion (ratSmithL rat_local_smith_unimodular_left)
open RationalLocalLattice
open RationalLocalDefect (filteredKernelMat filtered_stack_defect_eq integralRect_subMat
  ratSmithL_mul_bot_zero matMul_subMat_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftCoefficients (p T Y Z M u c : PTm n) :=
  let N := u+c
  let R := filteredRowBasis p T Z M N c
  let L := ratSmithL p (matMul R Y N N u) N u
  matMul (subMat L u zero c N) (filteredRowBasisCoord p T Z M N c) c N M

def liftTest (p T C Y Z M u c : PTm n) : Fm PTm n :=
  let N := u+c
  let W := matMul C T c M N
  integralRect p C c M ⋏ matEq (matMul W Y c N u) (zeroMat c u) c u ⋏
    integralRect p (matMul W Z c N c) c c ⋏ nonzero (determinant (matMul W Z c N c) c)

def liftCost (p T C Z M u c : PTm n) :=
  value p (determinant (matMul (matMul C T c M (u+c)) Z c (u+c) c) c)

theorem optimal_kernel_lift (p T Y Z M u c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (u+c) M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M (u+c))
    (basis : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u+c) u c) (u+c))) :
    let N := u+c
    let C := liftCoefficients p T Y Z M u c
    Γ ⊢[PRAAx] liftTest p T C Y Z M u c ⋏
      ZT.eq (liftCost p T C Z M u c)
        (value p (determinant (matMul (filteredKernelMat p T Y Z M u c) Z c N c) c)) := by
  intro N C
  let R := filteredRowBasis p T Z M N c
  let A := matMul R Y N N u
  let L := ratSmithL p A N u
  let D := subMat L u zero c N
  let K := filteredKernelMat p T Y Z M u c
  let W := matMul C T c M N
  have int := integralRect_subMat p L u zero c N N N (le_refl N)
    (le_congr (zero_add N).eqSymm (.eqRefl N) (le_refl N))
    (rat_local_smith_unimodular_left p A N u hp).andE₁
  have eq : Γ ⊢[PRAAx] matEq W K c N :=
    matEq_trans (matMul_assoc D (filteredRowBasisCoord p T Z M N c) T c N M N)
      (matMul_congr_right D c N N (matEq_symm (filteredRowBasis_eq_coord_T p T Z M N c)))
  have kill : Γ ⊢[PRAAx] matEq (matMul W Y c N u) (zeroMat c u) c u :=
    matEq_trans (matMul_congr_left Y c N u eq) (matEq_trans (matMul_assoc D R Y c N N u)
      (matEq_trans (matMul_subMat_rows L A u c N N u (le_refl N)) (ratSmithL_mul_bot_zero p A u c hp)))
  have aux := matMul_congr_left Z c N c eq
  have nz := (filtered_stack_defect_eq p T Y Z M u c hp size rank basis).andE₂.andE₁
  have val := congr_value p _ _ hp nz (determinant_congr_matEq _ _ c aux)
  have clear := integralRect_matMul p D (matMul R Z N N c) c N c hp int
    (filteredRowBasis_clears_aux p T Z M N c hp)
  refine .andI (.andI (integralRect_matMul p D _ c N M hp int
    (filteredRowBasisCoord_integral p T Z M N c hp size)) (.andI kill (.andI ?_ val.andE₁))) val.andE₂
  exact integralRect_congr_matEq p _ _ c c hp (wellFormedRect_matMul W Z c N c)
    (matEq_trans aux (matMul_assoc D R Z c N N c)) clear

theorem kernel_lift_minimum (p T C Y Z M u c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (u+c) M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M (u+c))
    (basis : Γ ⊢[PRAAx] nonzero (determinant (hcatMat Y Z (u+c) u c) (u+c)))
    (test : Γ ⊢[PRAAx] liftTest p T C Y Z M u c) :
    Γ ⊢[PRAAx] zle (liftCost p T (liftCoefficients p T Y Z M u c) Z M u c)
      (liftCost p T C Z M u c) := by
  have best := optimal_kernel_lift p T Y Z M u c hp size rank basis
  exact PolynomialBisection.zle_congr (ZT.toZ_eq best.andE₂).symm rfl
    (RationalLocalLifting.focused_lifting_defect_le p T Y Z C M u c hp size rank basis
      test.andE₁ test.andE₂.andE₂.andE₁ test.andE₂.andE₁ test.andE₂.andE₂.andE₂)

#print axioms optimal_kernel_lift
#print axioms kernel_lift_minimum

end LeanProofs.IPRA.Analysis.RationalGramDefect
