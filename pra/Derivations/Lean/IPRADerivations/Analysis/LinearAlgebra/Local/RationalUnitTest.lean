import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn

/-! # The absolute norm test for integral units

If the absolute norm is one, apply the signed adjugate to
the identity column to obtain an integral right inverse.
Thus the norm test also gives an explicit inverse term. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg regRep)
open RationalDivision (rationalEq_of_eq)
open RationalGaugeMinimum (image_adjugate)
open RationalIntegralAdjugate (adj integral subst_adj)
open RationalIntegralBlocks (integer_regular integer_mul)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra (matMul subst_matMul matEq_trans matEq_refl)
open RationalSignedInteger (natCode_congr)
open RationalStarAlgebraTraceForm (subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y V W k H D C : PTm n}

def unitInverse (E e d V : PTm n) := matMul (adj (regRep E d V) d) e d d one

ipra_subst unitInverse [subst_matMul,subst_adj,subst_regRep]

theorem inverse_of_norm (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (h : Γ ⊢[PRAAx] norm E d V ≐ one) :
    Γ ⊢[PRAAx] inversePair E e d V (unitInverse E e d V) := by
  have ir := integer_regular base iv
  have nz := le_congr (.eqRefl _) h.eqSymm (le_refl one)
  refine .andI iv (.andI (integer_mul (integral ir nz) ie) ?_)
  exact ipra_chain matEq_trans [image_adjugate e ir nz,
    scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr h)) (matEq_refl e d one),
    scaleMat_one e d one]

theorem unit_test (alg : Γ ⊢[PRAAx] isRatAlg E e d) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iv : Γ ⊢[PRAAx] integerRect V d one) :
    Γ ⊢[PRAAx] (norm E d V ≐ one ⟶ inversePair E e d V (unitInverse E e d V)) ⋏
      (inversePair E e d V (unitInverse E e d V) ⟶ norm E d V ≐ one) :=
  .andI (.impI (inverse_of_norm base.wk ie.wk iv.wk Prf.hyp0))
    (.impI (norm_of_inverse alg.wk base.wk ie.wk Prf.hyp0))

#print axioms subst_unitInverse
#print axioms inverse_of_norm
#print axioms unit_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
