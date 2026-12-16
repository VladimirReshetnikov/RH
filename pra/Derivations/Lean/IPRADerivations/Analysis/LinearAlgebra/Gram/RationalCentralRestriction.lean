import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralTransport

/-! # Restricting a central shear to a family of linear combinations -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matEq_vcatMat matMul_vcat_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {C M R S B P V X Y A J p b r t : PTm n}

theorem restrict_stack (hr : Γ ⊢[PRAAx] matEq (matMul R V p r t) X p t)
    (hb : Γ ⊢[PRAAx] matEq (matMul B V b r t) A b t)
    (hp : Γ ⊢[PRAAx] matEq (matMul P V p r t) J p t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (stack R B P p b r) V q r t) (stack X A J p b t) q t :=
  matEq_trans (matMul_vcat_left R _ V p (b+p) r t)
    (matEq_vcatMat hr (matEq_trans (matMul_vcat_left B P V b p r t) (matEq_vcatMat hb hp)))

theorem restrict_carries (moved : Γ ⊢[PRAAx] carries C M R S B P p b r)
    (hr : Γ ⊢[PRAAx] matEq (matMul R V p r t) X p t)
    (hs : Γ ⊢[PRAAx] matEq (matMul S V p r t) Y p t)
    (hb : Γ ⊢[PRAAx] matEq (matMul B V b r t) A b t)
    (hp : Γ ⊢[PRAAx] matEq (matMul P V p r t) J p t) :
    Γ ⊢[PRAAx] carries C M X Y A J p b t := by
  let q := p+(b+p)
  refine matEq_trans (matMul_congr_right (centre C M p b) q q t (matEq_symm (restrict_stack hr hb hp))) ?_
  refine matEq_trans (matEq_symm (matMul_assoc _ _ V q q r t)) ?_
  exact matEq_trans (matMul_congr_left V q r t moved) (restrict_stack hs hb hp)

#print axioms restrict_carries

end LeanProofs.IPRA.Analysis.RationalSplitColumn
