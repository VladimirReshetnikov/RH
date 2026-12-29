import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularPermutation

/-! # The transpose is a right inverse for repeated permutations

Each copy is read by the same inverse permutation. Its transpose
therefore undoes the action on the right as well, including the
case of zero copies. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19100

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra


open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalPermutationSum (copies_permutes permutes)
open RationalPermutationMatrix (mul_inverse transpose_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm 2} {N g w : PTm n}

theorem action_mul_transpose (m : PTm n) (pos : Γ ⊢[PRAAx] le one N)
    (perm : Γ ⊢[PRAAx] permutes p q N (pairT g w)) :
    let U := inst2 (action q) g (data m N w)
    Γ ⊢[PRAAx] matEq (matMul U (transpose U (m*N) (m*N)) (m*N) (m*N) (m*N))
      (identityMat (m*N)) (m*N) (m*N) := by
  have both := copies_permutes m pos perm
  dsimp only
  ipra_rw [eval_action] using [subst_matEq,subst_matMul,subst_transpose]
  have trans := transpose_inverse (p := RationalPermutationSum.copies q)
    (q := RationalPermutationSum.copies p) (N := m*N) (z := pairT N (pairT g w)) (.andI both.andE₂.andE₁
    (.andI both.andE₁ (.andI both.andE₂.andE₂.andE₂ both.andE₂.andE₂.andE₁)))
  exact matEq_trans (matMul_congr_right _ _ _ _ trans)
    (mul_inverse both.andE₂.andE₁ both.andE₂.andE₂.andE₂)

#print axioms action_mul_transpose

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
