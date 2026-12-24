import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct

/-! # Integral units in a commutative algebra

Store both the multiplier and its inverse as columns. Multiplying two
pairs componentwise preserves integrality and the inverse equation. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans matMul_congr_right)
open RationalSelectedTests (algMul_assoc algMul_left_comm)
open RationalStarAlgebraTraceForm (algMul subst_algMul algCoords_regRep isCommRatAlg regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d u w V W : PTm n}

def inversePair (E e d u v : PTm n) :=
  integerRect u d one ⋏ integerRect v d one ⋏ matEq (algMul E d u v) e d one

ipra_subst inversePair [subst_integerRect,subst_matEq,subst_algMul]

theorem inverse_identity (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) :
    Γ ⊢[PRAAx] inversePair E e d e e :=
  .andI ie (.andI ie (algCoords_regRep E e d e alg.andE₁))

theorem inverse_symm (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] inversePair E e d u w) :
    Γ ⊢[PRAAx] inversePair E e d w u :=
  .andI h.andE₂.andE₁ (.andI h.andE₁ (matEq_trans (algMul_comm alg w u) h.andE₂.andE₂))

theorem inverse_mul (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (hV : Γ ⊢[PRAAx] inversePair E e d V W) (hU : Γ ⊢[PRAAx] inversePair E e d u w) :
    Γ ⊢[PRAAx] inversePair E e d (algMul E d V u) (algMul E d W w) := by
  refine .andI (integer_product base hV.andE₁ hU.andE₁)
    (.andI (integer_product base hV.andE₂.andE₁ hU.andE₂.andE₁) ?_)
  have inner := ipra_chain matEq_trans [
    algMul_left_comm alg u W w,
    matMul_congr_right (regRep E d W) d d one hU.andE₂.andE₂,
    algCoords_regRep E e d W alg.andE₁]
  exact ipra_chain matEq_trans [
    algMul_assoc alg.andE₁ V u (algMul E d W w),
    matMul_congr_right (regRep E d V) d d one inner,
    hV.andE₂.andE₂]

#print axioms subst_inversePair
#print axioms inverse_identity
#print axioms inverse_symm
#print axioms inverse_mul

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
