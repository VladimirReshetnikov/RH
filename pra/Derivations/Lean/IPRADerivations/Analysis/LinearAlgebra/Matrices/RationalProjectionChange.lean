import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Changing coordinates before or after projection

A rectangular intertwiner also intertwines the two inverse operators.
When the maps selecting the two axes intertwine the corresponding
changes of coordinates, both changes pass to the projected matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectionChange

open_ipra
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B U V P Q X Y r s b c : PTm n}

theorem inverse_intertwine (ha : Γ ⊢[PRAAx] fullColumns A r r)
    (hu : Γ ⊢[PRAAx] fullColumns U b b)
    (h : Γ ⊢[PRAAx] matEq (matMul A Q r r b) (matMul Q U r b b) r b) :
    Γ ⊢[PRAAx] matEq (matMul (leftInverse A r r) Q r r b)
      (matMul Q (leftInverse U b b) r b b) r b := by
  let L := leftInverse A r r
  let K := leftInverse U b b
  have hk := right_of_equal_width (.eqRefl _) (left_inverse U b b hu)
  have eq := matEq_trans (matEq_symm (matMul_assoc L A Q r r r b))
    (matEq_trans (matMul_congr_left Q r r b (left_inverse A r r ha)) (matMul_id_left Q r b))
  have swap := matEq_trans (matMul_assoc L Q U r r b b)
    (matEq_trans (matMul_congr_right L r r b (matEq_symm h)) eq)
  exact matEq_trans (matEq_symm (matMul_id_right (matMul L Q r r b) r b))
    (matEq_trans (matMul_congr_right _ r b b (matEq_symm hk))
      (matEq_trans (matEq_symm (matMul_assoc _ U K r b b b)) (matMul_congr_left K r b b swap)))

/-- The selected rows and columns may change when the two operators
move through the selectors. -/
theorem project_between {P' Q' : PTm n}
    (ha : Γ ⊢[PRAAx] matEq (matMul P A b r r) (matMul U P' b b r) b r)
    (hb : Γ ⊢[PRAAx] matEq (matMul B Q s s c) (matMul Q' V s c c) s c)
    (hx : Γ ⊢[PRAAx] matEq (matMul (matMul P' X b r s) Q' b s c) Y b c) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul P (matMul (matMul A X r r s) B r s s) b r s) Q b s c)
      (matMul (matMul U Y b b c) V b c c) b c := by
  let Z := matMul A X r r s
  let W := matMul P Z b r s
  have move := matEq_trans (matEq_symm (matMul_assoc P A X b r r s))
    (matEq_trans (matMul_congr_left X b r s ha) (matMul_assoc U P' X b b r s))
  have first := matEq_trans (matMul_congr_left Q' b s c move)
    (matEq_trans (matMul_assoc U _ Q' b b s c) (matMul_congr_right U b b c hx))
  exact matEq_trans (matMul_congr_left Q b s c (matEq_symm (matMul_assoc P Z B b r s s)))
    (matEq_trans (matMul_assoc W B Q b s s c)
      (matEq_trans (matMul_congr_right W b s c hb)
        (matEq_trans (matEq_symm (matMul_assoc W Q' V b s c c)) (matMul_congr_left V b c c first))))

theorem project_change
    (ha : Γ ⊢[PRAAx] matEq (matMul P A b r r) (matMul U P b b r) b r)
    (hb : Γ ⊢[PRAAx] matEq (matMul B Q s s c) (matMul Q V s c c) s c)
    (hx : Γ ⊢[PRAAx] matEq (matMul (matMul P X b r s) Q b s c) Y b c) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul P (matMul (matMul A X r r s) B r s s) b r s) Q b s c)
      (matMul (matMul U Y b b c) V b c c) b c :=
  project_between ha hb hx

#print axioms inverse_intertwine
#print axioms project_change

end LeanProofs.IPRA.Analysis.RationalProjectionChange
