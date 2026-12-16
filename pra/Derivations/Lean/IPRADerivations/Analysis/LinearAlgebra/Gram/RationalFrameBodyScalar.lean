import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarCompose
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameRows

/-! # Scalar compatibility of the middle block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B E F J K p b h : PTm n}

theorem respects_middle (lin : Γ ⊢[PRAAx] respects E F B (p+(b+p)) h)
    (inc : Γ ⊢[PRAAx] matEq (matMul (bodyIn p b) K (p+(b+p)) b (b*h))
      (extend F (bodyIn p b) (p+(b+p)) (p+(b+p)) b h) (p+(b+p)) (b*h))
    (proj : Γ ⊢[PRAAx] matEq (matMul (midOut p b) E b (p+(b+p)) ((p+(b+p))*h))
      (extend J (midOut p b) b b (p+(b+p)) h) b ((p+(b+p))*h)) :
    Γ ⊢[PRAAx] respects J K (midBlock B p b) b h := by
  let q := p+(b+p)
  let X := matMul B (bodyIn p b) q q b
  have inner := matEq_trans (matMul_assoc B (bodyIn p b) K q q b (b*h))
    (matEq_trans (matMul_congr_right B q q (b*h) inc) (extend_intertwine (bodyIn p b) b lin))
  exact matEq_trans (matMul_assoc (midOut p b) X K b q b (b*h))
    (matEq_trans (matMul_congr_right (midOut p b) b q (b*h) inner) (extend_intertwine X b proj))

#print axioms respects_middle

end LeanProofs.IPRA.Analysis.RationalSplitColumn
