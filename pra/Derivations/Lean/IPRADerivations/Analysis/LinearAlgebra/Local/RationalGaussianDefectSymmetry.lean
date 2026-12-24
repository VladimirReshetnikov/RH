import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed

/-! # Symmetry of the Gaussian error on integral columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open RationalColumnComparison (coord_eq)
open RationalIntegralBlocks (integer_mul)
open RationalIntegralRepresentation (integer_product)
open RationalMatrixAlgebra (matEq matMul_congr_right)
open RationalStarAlgebraTraceForm (isCommRatAlg)
open RationalCoupled (algMul_comm)
open ComplexLogarithmRemainder (re im)
open RationalIntegralBlocks (integerBasis integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d U V X Y : PTm n}

theorem value_congr (iu : Γ ⊢[PRAAx] integerRect U one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    ZT.toZ Γ (value U d X) = ZT.toZ Γ (value U d Y) :=
  ZT.toZ_eq (coord_eq (integer_mul iu ix) (integer_mul iu iy) (matMul_congr_right U one d one eq)
    (i := zero) (le_refl one))

theorem re_symmetric (Q V : PTm n) {e : PTm n}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] ZT.eq (re (defect E d Q U V X Y)) (re (defect E d Q U V Y X)) := by
  have eq := value_congr iu (integer_product base ix iy) (integer_product base iy ix)
    (algMul_comm comm X Y)
  apply ZT.derive
  rw [re_defect,re_defect,eq]
  ring

theorem im_symmetric (Q U : PTm n) {e : PTm n}
    (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iv : Γ ⊢[PRAAx] integerRect V one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] ZT.eq (im (defect E d Q U V X Y)) (im (defect E d Q U V Y X)) := by
  have eq := value_congr iv (integer_product base ix iy) (integer_product base iy ix)
    (algMul_comm comm X Y)
  apply ZT.derive
  rw [im_defect,im_defect,eq]
  ring

#print axioms value_congr
#print axioms re_symmetric
#print axioms im_symmetric

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
