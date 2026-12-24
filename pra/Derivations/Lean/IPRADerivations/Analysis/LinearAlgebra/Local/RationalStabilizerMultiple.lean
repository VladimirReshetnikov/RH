import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDenominator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Testing a multiplier at a multiple of the unit

If T carries A into mA and Ce belongs to A, the witness for Ce
writes CT as m times an integral member of A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X j C : PTm n}

theorem stabilizer_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] stabilizes E A d T m)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one)) :
    let Y := kernelValue E A d T m (scaleMat (natCode C) e d one)
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem A d Y ⋏
      matEq (scaleMat (natCode C) T d one) (scaleMat (natCode m) Y d one) d one := by
  have ie := integer_scale C ord.andE₂.andE₂.andE₁
  ipra_rcases stabilizer_image ord a it hm h ie unit as ⟨iy,my,eq⟩
  refine ipra_and [iy,my,matEq_trans ?_ eq]
  have c := ord.andE₁.andE₁
  ipra_alg_expr c

#print axioms stabilizer_multiple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
