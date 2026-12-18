import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorSelect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeScalarAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRetraction

/-! # A scalar projector cuts out an invariant modular summand

A single coefficient column specifies the projector in the given
integral action table. Its image is automatically preserved by every
matrix commuting with that action modulo the level. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalIntegralBlocks (integerRect integer_mul integer_kron integer_identity subst_integerRect)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalSplitColumn (tensor_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P J X W p a d h : PTm n}

def coefficient (a h W : PTm n) := matKron (identityMat a) W a a h one

def scalarSummand (J B P W p a d h : PTm n) :=
  retraction B P p a d ⋏ integerRect W h one ⋏
    rectKey (matMul B P a d a) a a p ≐ rectKey (matMul J (coefficient a h W) a (a*h) a) a a p

ipra_subst coefficient [subst_matKron,subst_identityMat]
ipra_subst scalarSummand [subst_retraction,subst_integerRect,subst_rectKey,subst_matMul,subst_coefficient]

theorem coefficient_integer (a : PTm n) (w : Γ ⊢[PRAAx] integerRect W h one) :
    Γ ⊢[PRAAx] integerRect (coefficient a h W) (a*h) a := by
  have k := integer_kron (integer_identity a) w
  ipra_rw [Common.mul_one_right a] at k using [subst_integerRect]
  exact k

theorem commutes_coefficient (hp : Γ ⊢[PRAAx] le one p)
    (j : Γ ⊢[PRAAx] integerRect J a (a*h)) (x : Γ ⊢[PRAAx] integerRect X a a)
    (w : Γ ⊢[PRAAx] integerRect W h one) (s : Γ ⊢[PRAAx] preservesAction J X p a h) :
    Γ ⊢[PRAAx] commutes X (matMul J (coefficient a h W) a (a*h) a) p a := by
  have z := coefficient_integer a w
  have k := integer_kron x (integer_identity h)
  have e := rectKey_congr hp (integer_mul k z) (integer_mul z x) (tensor_product X a a h W)
  exact (rectKey_assoc hp x j z).eqSymm.eqTrans
    ((rectKey_mul_right hp (integer_mul x j) (integer_mul j k) z s).eqTrans
      ((rectKey_assoc hp j k z).eqTrans
        ((rectKey_mul_left hp j (integer_mul k z) (integer_mul z x) e).eqTrans (rectKey_assoc hp j z x).eqSymm)))

theorem commutes_summand (hp : Γ ⊢[PRAAx] le one p)
    (j : Γ ⊢[PRAAx] integerRect J a (a*h)) (x : Γ ⊢[PRAAx] integerRect X a a)
    (w : Γ ⊢[PRAAx] scalarSummand J B P W p a d h)
    (s : Γ ⊢[PRAAx] preservesAction J X p a h) :
    Γ ⊢[PRAAx] commutes X (matMul B P a d a) p a := by
  have e := integer_mul w.andE₁.andE₁ w.andE₁.andE₂.andE₁
  have u := integer_mul j (coefficient_integer a w.andE₂.andE₁)
  exact (rectKey_mul_left hp x e u w.andE₂.andE₂).eqTrans
    ((commutes_coefficient hp j x w.andE₂.andE₁ s).eqTrans
      (rectKey_mul_right hp e u x w.andE₂.andE₂).eqSymm)

#print axioms commutes_summand

end LeanProofs.IPRA.Analysis.RationalLatticeBox
