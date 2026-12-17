import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftLimit

/-! # Reduce a lift bound to the original index

A positive product in the discriminant bound certifies that its
second factor can be replaced by one. The first factor may be
given in a different presentation of the same lattice. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {R L H V d q b I J z cap : PTm n}

theorem lift_index_of_product (eq : Γ ⊢[PRAAx] I ≐ J)
    (bound : Γ ⊢[PRAAx] liftBound R L H V d q b (I*z) cap) :
    Γ ⊢[PRAAx] liftBound R L H V d q b (J*one) cap := by
  dsimp only [liftBound] at bound
  ipra_rcases bound as ⟨iv,ker,inv,pos,nz,limit⟩
  have hi := le_congr (.eqRefl _) (eq.eqTrans (Common.mul_one_right J).eqSymm)
    (OrderTactics.one_le_of_mul_left pos)
  have shrink := le_congr (congrMul eq (.eqRefl one)) (.eqRefl _)
    (mul_le_mul_left I (OrderTactics.one_le_of_mul_right pos))
  exact .andI iv (.andI ker (.andI inv (.andI hi (.andI nz
    (le_trans (mul_le_mul_right _ (pw_le_pw two shrink)) limit)))))

#print axioms lift_index_of_product

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
