import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantGenerators

/-! # A section on the image of a rectangular rational matrix

If A = F W with F injective and W split surjective, composing the
given section of W with the computed left inverse of F gives a map
G with A G A = A. Whenever A G fixes E A, the matrix G E A realizes
the substitution on the columns of A. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalImageSection

open_ipra
open RationalMatrixAlgebra
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse)
open RationalInvariantSubspace (recover_from_generators)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W R A E G b k s : PTm n}

def «section» (F R b k s : PTm n) := matMul R (leftInverse F b k) s k b

ipra_subst «section» [subst_matMul,subst_leftInverse]

theorem cancel_inner (X Y m r : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul W R k s k) (identityMat k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul X W m k s) (matMul R Y s k r) m s r)
      (matMul X Y m k r) m r := by
  have e := recover_from_generators inv (matEq_refl (matMul X W m k s) m s)
  exact matEq_trans (matEq_symm (matMul_assoc _ R Y m s k r))
    (matMul_congr_left Y m k r (matEq_symm e))

theorem section_law (hf : Γ ⊢[PRAAx] fullColumns F b k)
    (hw : Γ ⊢[PRAAx] matEq (matMul W R k s k) (identityMat k) k k) :
    let A := matMul F W b k s
    Γ ⊢[PRAAx] matEq (matMul (matMul A («section» F R b k s) b s b) A b b s) A b s :=
  matEq_trans (matMul_congr_left _ b b s (cancel_inner F (leftInverse F b k) b b hw))
    (cancel_inner F W b s (left_inverse F b k hf))

theorem substitution_of_fixed
    (h : Γ ⊢[PRAAx] matEq (matMul (matMul A G b s b) (matMul E A b b s) b b s)
      (matMul E A b b s) b s) :
    Γ ⊢[PRAAx] matEq (matMul E A b b s) (matMul A (matMul G (matMul E A b b s) s b s) b s s) b s :=
  matEq_trans (matEq_symm h) (matMul_assoc A G _ b s b s)

#print axioms section_law
#print axioms substitution_of_fixed

end LeanProofs.IPRA.Analysis.RationalImageSection
