import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # A common correction for two blocks with constraints on the second

Require D A to land in the image of B and D C to do so on the joint
kernel of S and T, where D = Q − K F. Solve for K on the combined
columns and recover the separate coefficients on S and T. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockMatrices (subMat hcatMat vcatMat)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_congr_matEq matMul_hcat_vcat matEq_hcatMat)
open RationalLocalDefect (matEq_subMat matEq_subMat_hcat_left matEq_subMat_hcat_right matEq_hcat_subMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C Q K D F S T H d j m w b s t e : PTm n}

theorem image_blocks (h : Γ ⊢[PRAAx] inImage B (matMul D (hcatMat A C j m b) d j (m+b)) d w (m+b)) :
    Γ ⊢[PRAAx] inImage B (matMul D A d j m) d w m ⋏ inImage B (matMul D C d j b) d w b := by
  let L := inverse B d w
  have split := matMul_hcat_right (Γ := Γ) D A C d j m b
  have read := matEq_trans (matMul_congr_right L w d (m+b) split) (matMul_hcat_right L _ _ w d m b)
  have eq := matEq_trans (matEq_symm split) (matEq_trans h
    (matEq_trans (matMul_congr_right B d w (m+b) read) (matMul_hcat_right B _ _ d w m b)))
  have rows : Γ ⊢[PRAAx] le (zero+d) d := le_congr (zero_add d).eqSymm (.eqRefl _) (le_refl d)
  have cols : Γ ⊢[PRAAx] le (zero+m) (m+b) := by ipra_le!
  exact .andI
    (matEq_trans (matEq_symm (matEq_subMat_hcat_left _ _ d m b))
      (matEq_trans (matEq_subMat rows cols eq) (matEq_subMat_hcat_left _ _ d m b)))
    (matEq_trans (matEq_symm (matEq_subMat_hcat_right _ _ d m b))
      (matEq_trans (matEq_subMat rows (le_refl (m+b)) eq) (matEq_subMat_hcat_right _ _ d m b)))

theorem solve_stack (h : Γ ⊢[PRAAx] compatible H B (vcatMat S T s e b) d w (s+e) b) :
    let R := vcatMat S T s e b
    let W := coordinates B (matMul H (kernel R (s+e) b) d b b) d w b
    let L := correction H R d (s+e) b
    let X := subMat L zero zero d s
    let Y := subMat L zero s d e
    Γ ⊢[PRAAx] matEq H (matAdd (matAdd (matMul B W d w b) (matMul X S d s b) d b)
      (matMul Y T d e b) d b) d b := by
  intro R W L X Y
  have parts := matEq_trans (matMul_congr_left R d (s+e) b (matEq_hcat_subMat (Γ := Γ) L d s e))
    (matMul_hcat_vcat X Y S T d s e b)
  exact matEq_trans (solve h) (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) parts)
    (matEq_symm (matAdd_assoc _ _ _ _ _)))

def jointColumns (A C R j m b k : PTm n) :=
  hcatMat A (matMul C (kernel R k b) j b b) j m b

def jointTest (Q B F A C R d j w t m b k : PTm n) :=
  let U := jointColumns A C R j m b k
  compatible (matMul Q U d j (m+b)) B (matMul F U t j (m+b)) d w t (m+b)

def jointCorrection (Q F A C R d j t m b k : PTm n) :=
  let U := jointColumns A C R j m b k
  correction (matMul Q U d j (m+b)) (matMul F U t j (m+b)) d t (m+b)

theorem two_blocks {R k : PTm n} (ok : Γ ⊢[PRAAx] jointTest Q B F A C R d j w t m b k) :
    let L := jointCorrection Q F A C R d j t m b k
    let Z := matSub Q (matMul L F d t j) d j
    Γ ⊢[PRAAx] inImage B (matMul Z A d j m) d w m ⋏
      compatible (matMul Z C d j b) B R d w k b := by
  intro L Z
  have eq := image_blocks (corrected ok)
  exact .andI eq.andE₁ (of_factor (matEq_trans (matMul_assoc Z C (kernel R k b) d j b b) eq.andE₂))

theorem necessary_blocks {Z W X Y : PTm n}
    (first : Γ ⊢[PRAAx] matEq (matMul (matSub Q (matMul K F d t j) d j) A d j m)
      (matMul B Z d w m) d m)
    (second : Γ ⊢[PRAAx] matEq (matMul (matSub Q (matMul K F d t j) d j) C d j b)
      (matAdd (matAdd (matMul B W d w b) (matMul X S d s b) d b) (matMul Y T d e b) d b) d b) :
    Γ ⊢[PRAAx] jointTest Q B F A C (vcatMat S T s e b) d j w t m b (s+e) := by
  let R := vcatMat S T s e b
  let P := kernel R (s+e) b
  let U := jointColumns A C R j m b (s+e)
  let D := matSub Q (matMul K F d t j) d j
  have src := necessary (matEq_trans second (matEq_trans (matAdd_assoc _ _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (matMul_hcat_vcat X Y S T d s e b)))))
  let L := coordinates B (matMul (matMul D C d j b) P d b b) d w b
  have right := matEq_trans (matEq_symm (matMul_assoc D C P d j b b)) src
  have pair := matEq_trans (matMul_hcat_right D A _ d j m b)
    (matEq_trans (matEq_hcatMat first right) (matEq_symm (matMul_hcat_right B Z L d w m b)))
  have diff := matEq_trans (matEq_symm (matMul_sub_left Q _ U d j (m+b))) pair
  exact necessary (matEq_trans (matEq_symm (matAdd_sub_cancel _ _ d (m+b)))
    (matAdd_congr_matEq diff (matMul_assoc K F U d t j (m+b))))

#print axioms necessary_blocks
#print axioms two_blocks
#print axioms image_blocks
#print axioms solve_stack

end LeanProofs.IPRA.Analysis.RationalInnerInverse
