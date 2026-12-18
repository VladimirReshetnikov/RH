import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockDual
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankelBasis

/-! # The block dual reverses products and preserves invertibility -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t A B : PTm n}

theorem blockDual_lt (N m t A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (blockDual p N m t A) (size p N N) := conjugate_lt _ _ _ _ hp

theorem blockDual_eq (p N m t : PTm n) (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] blockDual p N m t A ≐ blockDual p N m t B :=
  mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) (transpose_eq _ _ _ e)) (.eqRefl _)

theorem blockDual_product (A B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] blockDual p N m t (mul p N N N A B) ≐
      mul p N N N (blockDual p N m t B) (blockDual p N m t A) :=
  (mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) (transpose_mul _ _ _ _ _
    (le_trans Common.one_le_two hp))) (.eqRefl _)).eqTrans
      (conjugate_product _ _ hp (blockSwap_basis hp hn))

theorem blockDual_frame (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one) :
    Γ ⊢[PRAAx] frameTest p N N (blockDual p N m t A) ≐ one :=
  conjugate_frame hp (blockSwap_basis hp hn) (transpose_lt _ _ _ (le_trans Common.one_le_two hp))
    (frameTest_transpose hp ha g)

#print axioms blockDual_product
#print axioms blockDual_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
