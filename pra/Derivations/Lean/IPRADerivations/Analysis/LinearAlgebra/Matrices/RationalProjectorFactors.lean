import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockUpdate

/-! # Changing from a generating family to independent columns

The columns of A and Y span each other. Transfer a retraction of
A to Y and read off the restricted action in the new coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C Y D L B T U m k q : PTm n}

theorem projector_factors
    (fix : Γ ⊢[PRAAx] matEq (matMul (matMul A C m k m) A m m k) A m k)
    (ay : Γ ⊢[PRAAx] matEq (matMul A B m k q) Y m q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L m q k) A m k)
    (inv : Γ ⊢[PRAAx] matEq (matMul D Y q m q) (identityMat q) q q) :
    let P := matMul A C m k m
    let R := matMul L C q k m
    Γ ⊢[PRAAx] matEq (matMul Y R m q m) P m m ⋏
      matEq (matMul R Y q m q) (identityMat q) q q := by
  intro P R
  have yr := matEq_trans (matEq_symm (matMul_assoc Y L C m q k m)) (matMul_congr_left C m k m ya)
  have py := matEq_trans (matMul_congr_right P m m q (matEq_symm ay))
    (matEq_trans (matEq_symm (matMul_assoc P A B m m k q))
      (matEq_trans (matMul_congr_left B m k q fix) ay))
  have dr := matEq_trans (matEq_symm (matMul_assoc D Y R q m q m))
    (matEq_trans (matMul_congr_left R q q m inv) (matMul_id_left R q m))
  refine .andI yr (matEq_trans (matMul_congr_left Y q m q (matEq_symm dr)) ?_)
  exact matEq_trans (matMul_congr_left Y q m q (matMul_congr_right D q m m yr))
    (matEq_trans (matMul_assoc D P Y q m m q) (matEq_trans (matMul_congr_right D q m q py) inv))

theorem image_action
    (ay : Γ ⊢[PRAAx] matEq (matMul A B m k q) Y m q)
    (ya : Γ ⊢[PRAAx] matEq (matMul Y L m q k) A m k)
    (act : Γ ⊢[PRAAx] matEq (matMul T A m m k) (matMul A U m k k) m k) :
    let S := matMul L (matMul U B k k q) q k q
    Γ ⊢[PRAAx] matEq (matMul T Y m m q) (matMul Y S m q q) m q := by
  refine matEq_trans (matMul_congr_right T m m q (matEq_symm ay)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc T A B m m k q)) ?_
  refine matEq_trans (matMul_congr_left B m k q act) (matEq_trans (matMul_assoc A U B m k k q) ?_)
  exact matEq_trans (matMul_congr_left _ m k q (matEq_symm ya)) (matMul_assoc Y L _ m q k q)

#print axioms projector_factors
#print axioms image_action

end LeanProofs.IPRA.Analysis.RationalBlockRank
