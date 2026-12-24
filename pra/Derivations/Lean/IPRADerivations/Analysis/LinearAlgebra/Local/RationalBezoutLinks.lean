import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPencil

/-! # Two complementary solutions from the four Bézout coefficients

Write U = mH + TI and V = SJ + RL. The first column of one
solution is U, and the second column of the other solution is
V = e − U. Both use the same multiplier S. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerBasis integerRect integer_add integer_neg)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalMatrixScaling (scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalDivision (rationalEq_refl)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m H I J L : PTm n}

theorem bezout_links (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    let U := pencil E d T m H I
    Γ ⊢[PRAAx] kernelLink E d S m U (blend E d S R H I) ⋏
      kernelLink E d S m (pencil E d T m J L) (matSub e U d one) := by
  intro U
  unfold kernelPair bezoutFour at pair
  ipra_rcases pair as ⟨it,is',ir,_,st,ih,ii,ij,il,sum⟩
  have h := pencil_link c base it is' ir st ih ii
  have k := pencil_link c base it is' ir st ij il
  have eq : Γ ⊢[PRAAx] matEq (blend E d S R J L) (matSub e U d one) d one := by
    change Γ ⊢[PRAAx] matEq (matAdd U (blend E d S R J L) d one) e d one at sum
    ipra_alg_expr c with [sum]
    linear_combination sum
  exact .andI h (ipra_and [k.andE₁,integer_add ie (integer_neg h.andE₁),
    matEq_trans k.andE₂.andE₂ (scaleMat_congr_matEq (rationalEq_refl (natCode m)) eq)])

#print axioms bezout_links

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
