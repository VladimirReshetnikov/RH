import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSystem

/-! # Shared columns of two lists with a distinguished final block

The two tails are required to agree without using the last block.
The last block of the first list may use the whole second list.
The three image tests compute all seven coefficient matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (vcatMat subMat)
open RationalBlockPartitions (upper lower split_rows)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_zero_right matAdd_zero_right
  matAdd_congr_matEq)
open RationalBorderedColumns (tailBlock)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B U X d j k h : PTm n}

def front (A d w : PTm n) := subMat A zero zero d w

def tailTest (A B d j k : PTm n) :=
  let w := j+k
  solvable (front A d w) (front B d w) d j k w

def shared (A B d j k h : PTm n) :=
  let w := j+k
  tailTest A B d j k ⋏ tailTest B A d j k ⋏ solvable A B d w h (w+h)

private theorem pad (A X d w h k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (vcatMat X (zeroMat h k) w h k) d (w+h) k)
      (matMul (front A d w) X d w k) d k := by
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_hcat_subMat A d w h)) ?_
  exact matEq_trans (matMul_hcat_vcat _ _ X _ d w h k)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ _ _))

theorem tail_test
    (eq : let w := j+k
          Γ ⊢[PRAAx] matEq (matMul A (vcatMat (tailBlock U j k) (zeroMat h k) w h k) d (w+h) k)
            (matMul B (vcatMat X (zeroMat h k) w h k) d (w+h) k) d k) :
    Γ ⊢[PRAAx] tailTest A B d j k :=
  necessary (matEq_trans (matEq_symm (pad A (tailBlock U j k) d (j+k) h k))
    (matEq_trans eq (pad B X d (j+k) h k)))

theorem solve_tail (h : PTm n) (ok : Γ ⊢[PRAAx] tailTest A B d j k) :
    let w := j+k
    let U := prefixRows (front A d w) (front B d w) d j k w
    let X := coefficients (front A d w) (front B d w) d j k w
    Γ ⊢[PRAAx] matEq (matMul A (vcatMat (tailBlock U j k) (zeroMat h k) w h k) d (w+h) k)
      (matMul B (vcatMat X (zeroMat h k) w h k) d (w+h) k) d k := by
  intro w U X
  exact matEq_trans (pad A (tailBlock U j k) d w h k)
    (matEq_trans (solve ok) (matEq_symm (pad B X d w h k)))

theorem solve_last (ok : Γ ⊢[PRAAx] solvable A B d j h (j+h)) :
    let X := coefficients A B d j h (j+h)
    let U := prefixRows A B d j h (j+h)
    let C := matMul (upper j h) X j (j+h) h
    let D := matMul (lower j h) X h (j+h) h
    Γ ⊢[PRAAx] matEq (matMul A (vcatMat U (identityMat h) j h h) d (j+h) h)
      (matMul B (vcatMat C D j h h) d (j+h) h) d h := by
  intro X U C D
  exact matEq_trans (solve ok) (matMul_congr_right _ _ _ _ (split_rows X j h h))

theorem shared_of_columns {U' X' V Y Z : PTm n}
    (forward : let w := j+k
               Γ ⊢[PRAAx] matEq (matMul A (vcatMat (tailBlock U j k) (zeroMat h k) w h k) d (w+h) k)
                 (matMul B (vcatMat X (zeroMat h k) w h k) d (w+h) k) d k)
    (back : let w := j+k
            Γ ⊢[PRAAx] matEq (matMul B (vcatMat (tailBlock U' j k) (zeroMat h k) w h k) d (w+h) k)
              (matMul A (vcatMat X' (zeroMat h k) w h k) d (w+h) k) d k)
    (last : let w := j+k
            Γ ⊢[PRAAx] matEq (matMul A (vcatMat V (identityMat h) w h h) d (w+h) h)
              (matMul B (vcatMat Y Z w h h) d (w+h) h) d h) :
    Γ ⊢[PRAAx] shared A B d j k h :=
  .andI (tail_test forward) (.andI (tail_test back)
    (necessary (U := V) (X := vcatMat Y Z (j+k) h h) last))

#print axioms shared_of_columns
#print axioms tail_test
#print axioms solve_tail
#print axioms solve_last

end LeanProofs.IPRA.Analysis.RationalTailSystem
