import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale

/-! # Transferring a height bound across an adjugate step

If XV = qY, multiplying X and Y by a common factor A gives
(XA)V = q(YA). Taking V = adj(L(X)) Y makes q the absolute norm of X.
Only the two carried columns and X, Y need to be integral. -/

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height height_scale height_congr)
open RationalCoupled (algMul_comm)
open RationalDeterminantFamily (boundedEntries)
open RationalDivision (rationalEq_refl)
open RationalGaugeMinimum (image_adjugate)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (adj integral)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_mul)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul matMul_congr_left matMul_congr_right)
open RationalSelectedTests (algMul_assoc)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep regRep_congr_matEq isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y A B B' V q J : PTm n}

theorem transfer_scaled (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (step : Γ ⊢[PRAAx] matEq (algMul E d X V) (scaleMat (natCode q) Y d one) d one)
    (old : Γ ⊢[PRAAx] matEq B (algMul E d X A) d one)
    (next : Γ ⊢[PRAAx] matEq B' (algMul E d Y A) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d B V) (scaleMat (natCode q) B' d one) d one := by
  have source := matEq_trans old (algMul_comm alg X A)
  have target := matEq_trans (algMul_comm alg A Y) (matEq_symm next)
  exact ipra_chain matEq_trans [
    matMul_congr_left V d d one (regRep_congr_matEq (E := E) source),
    algMul_assoc alg.andE₁ A X V,
    matMul_congr_right (regRep E d A) d d one step,
    scaleMat_mul_left (natCode q) (regRep E d A) Y d d one,
    scaleMat_congr_matEq (rationalEq_refl _) target]

theorem scaled_height_product (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ib : Γ ⊢[PRAAx] integerRect B d one) (ib' : Γ ⊢[PRAAx] integerRect B' d one)
    (iv : Γ ⊢[PRAAx] integerRect V d one) (bound : Γ ⊢[PRAAx] le (height V d) J)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d B V) (scaleMat (natCode q) B' d one) d one) :
    Γ ⊢[PRAAx] le (q * height B' d) (factor d D * J * height B d) := by
  have h := height_congr (integer_product base ib iv) (integer_scale q ib') eq
  exact le_trans (le_congr (h.eqTrans (height_scale q ib')) (.eqRefl _)
    (height_product alg base cap ib iv))
    (mul_le_mul_right _ (mul_le_mul_left _ bound))

theorem height_transfer (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (ib : Γ ⊢[PRAAx] integerRect B d one) (ib' : Γ ⊢[PRAAx] integerRect B' d one)
    (nz : Γ ⊢[PRAAx] le one (norm E d X))
    (bound : Γ ⊢[PRAAx] le (height (matMul (adj (regRep E d X) d) Y d d one) d) J)
    (old : Γ ⊢[PRAAx] matEq B (algMul E d X A) d one)
    (next : Γ ⊢[PRAAx] matEq B' (algMul E d Y A) d one) :
    Γ ⊢[PRAAx] le (height B' d) (factor d D * J * height B d) := by
  have m := integer_regular base ix
  have iv := integer_mul (integral m nz) iy
  have eq := transfer_scaled (q := norm E d X) alg (image_adjugate Y m nz) old next
  exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ nz))
    (scaled_height_product alg base cap ib ib' iv bound eq)

#print axioms transfer_scaled
#print axioms scaled_height_product
#print axioms height_transfer

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
