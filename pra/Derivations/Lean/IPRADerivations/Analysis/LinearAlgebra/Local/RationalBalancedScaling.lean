import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale

/-! # Positive dilation preserves and reflects balance

The two sides of the balance test acquire the common factor q^d.
The comparison also works with an integral representative of the
scaled column, in particular after multiplication by a fixed column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height height_congr height_scale)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matMul_congr_left)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep regRep_scale regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d X Y q V : PTm n}

theorem norm_dilation (q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] norm E d (scaleMat (natCode q) X d one) ≐ pw q d * norm E d X :=
  norm_scale base ix (matEq_refl (scaleMat (natCode q) X d one) d one)

theorem product_dilation (E V : PTm n)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode q) X d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d Y V) (scaleMat (natCode q) (algMul E d X V) d one) d one :=
  matEq_trans (matMul_congr_left V d d one
    (matEq_trans (regRep_congr_matEq (E := E) eq) (regRep_scale _ _ _ _)))
    (scaleMat_mul_right (natCode q) (regRep E d X) V d d one)

theorem balanced_dilation_iff (C : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode q) X d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (balanced E d C Y) (balanced E d C X) := by
  have h := (height_congr iy (integer_scale q ix) eq).eqTrans (height_scale q ix)
  have lhs : Γ ⊢[PRAAx] pw (height Y d) d ≐ pw q d * pw (height X d) d :=
    (congrAp2 powF (.eqRefl d) h).eqTrans (pw_mul_bases _ _ _)
  have rhs : Γ ⊢[PRAAx] pw C d * norm E d Y ≐ pw q d * (pw C d * norm E d X) :=
    (congrMul (.eqRefl _) (norm_scale base ix eq)).eqTrans
      (show Γ ⊢[PRAAx] pw C d * (pw q d * norm E d X) ≐ pw q d * (pw C d * norm E d X) by ipra_ring)
  exact Prf.iffI
    (.impI (Common.mul_cancel_le (pw_one_le hq.wk d) (le_congr lhs.wk rhs.wk Prf.hyp0)))
    (.impI (le_congr lhs.eqSymm.wk rhs.eqSymm.wk (mul_le_mul_left _ Prf.hyp0)))

theorem balanced_scale_iff (C : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.iff (balanced E d C (scaleMat (natCode q) X d one)) (balanced E d C X) :=
  balanced_dilation_iff C base ix (integer_scale q ix) hq (matEq_refl _ d one)

theorem balanced_product_scale_iff (C : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.iff (balanced E d C (algMul E d (scaleMat (natCode q) X d one) V))
      (balanced E d C (algMul E d X V)) :=
  balanced_dilation_iff C base (integer_product base ix iv)
    (integer_product base (integer_scale q ix) iv) hq (product_dilation E V (matEq_refl _ d one))

#print axioms norm_dilation
#print axioms product_dilation
#print axioms balanced_dilation_iff
#print axioms balanced_scale_iff
#print axioms balanced_product_scale_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
