import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceImaginaryAction

/-! # Extend an imaginary unit along the first tensor factor -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open RationalBlockTriangular (matNeg_congr_matEq)
open RationalCoupled (imaginary imaginary_action imaginary_of_action)
open RationalKroneckerProduct (matKron matMul_matKron matKron_id matKron_congr_matEq
  matKron_neg_left)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep isStarAlg isRatAlg isRatAlg_leftUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F C D a b w h k i : PTm n}

theorem tensor_imaginary (pos : Γ ⊢[PRAAx] le one (h*k))
    (s : Γ ⊢[PRAAx] isStarAlg E a C h)
    (t : Γ ⊢[PRAAx] isRatAlg F b k)
    (star : Γ ⊢[PRAAx] isStarAlg (tensorBasis E F h k) w (matKron C D h h k k) (h*k))
    (unit : Γ ⊢[PRAAx] imaginary E a C h i) :
    Γ ⊢[PRAAx] imaginary (tensorBasis E F h k) w (matKron C D h h k k) (h*k)
      (simpleTensor i b h k) := by
  let A := regRep E h i
  let I := identityMat k
  have act := matEq_trans (tensor_action E F i b pos)
    (matKron_congr_matEq (matEq_refl A h h) (isRatAlg_leftUnit t))
  have rule := imaginary_action s unit
  refine imaginary_of_action star act ?_ ?_
  · exact matEq_trans (matMul_matKron A I A I h h h k k k)
      (matEq_trans (matKron_congr_matEq rule.andE₁ (matMul_id_left I k k))
        (matEq_trans (matKron_neg_left _ _ h h k k) (matNeg_congr_matEq (matKron_id h k))))
  · have swap := matEq_trans (matMul_id_right (Γ := Γ) D k k) (matEq_symm (matMul_id_left D k k))
    exact matEq_trans (matMul_matKron C D A I h h h k k k)
      (matEq_trans (matKron_congr_matEq rule.andE₂ swap)
        (matEq_trans (matKron_neg_left _ _ h h k k)
          (matNeg_congr_matEq (matEq_symm (matMul_matKron A I C D h h h k k k)))))

theorem tensor_bounded {X Y p q N M : PTm n}
    (s : Γ ⊢[PRAAx] boundedOrder E a C h X p N)
    (t : Γ ⊢[PRAAx] boundedOrder F b D k Y q M) :
    Γ ⊢[PRAAx] boundedOrder (tensorBasis E F h k) (simpleTensor a b h k)
      (matKron C D h h k k) (h*k) (matKron X Y p h q k) (p*q) (N*M) := by
  have pos := Common.one_le_mul h k s.andE₁ t.andE₁
  exact tensor_order s t (tensor_commutative s.andE₂.andE₁.andE₁ t.andE₂.andE₁.andE₁ pos)

theorem tensor_order_with_unit {X Y p q N M : PTm n}
    (s : Γ ⊢[PRAAx] boundedOrder E a C h X p N ⋏ imaginary E a C h i)
    (t : Γ ⊢[PRAAx] boundedOrder F b D k Y q M) :
    let T := tensorBasis E F h k
    let w := simpleTensor a b h k
    let B := matKron C D h h k k
    Γ ⊢[PRAAx] boundedOrder T w B (h*k) (matKron X Y p h q k) (p*q) (N*M) ⋏
      imaginary T w B (h*k) (simpleTensor i b h k) := by
  intro T w B
  have product := tensor_bounded s.andE₁ t
  have left := s.andE₁.andE₂.andE₁
  have right := t.andE₂.andE₁.andE₁.andE₁
  exact .andI product (tensor_imaginary product.andE₁ left right product.andE₂.andE₁ s.andE₂)

#print axioms tensor_bounded
#print axioms tensor_order_with_unit
#print axioms tensor_imaginary

end LeanProofs.IPRA.Analysis.RationalMetricGraph
