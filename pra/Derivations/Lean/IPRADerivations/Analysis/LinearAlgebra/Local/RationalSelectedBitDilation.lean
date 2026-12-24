import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionDilation
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-! # Selection bits under positive dilation and re-encoding

The equivalence of the two selection predicates determines equality
of the corresponding bits, including when the input is unbalanced. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (bits_equal)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalLocalInversion (scaleMat scaleMat_one)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y q : PTm n}

theorem selectedBit_dilation (D C : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode q) X d one) d one) :
    Γ ⊢[PRAAx] selectedBit E e d D C Y ≐ selectedBit E e d D C X :=
  bits_equal _ _ (selectedBit_cases E e d D C Y) (selectedBit_cases E e d D C X)
    (((selectedBit_iff E e d D C Y).iffTrans
      (selected_dilation_iff D C alg base ie ix iy hq eq)).iffTrans
        (selectedBit_iff E e d D C X).iffSymm)

theorem selectedBit_congr (D C : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] selectedBit E e d D C X ≐ selectedBit E e d D C Y :=
  selectedBit_dilation D C alg base ie iy ix (le_refl one)
    (matEq_trans eq (matEq_symm (scaleMat_one Y d one)))

#print axioms selectedBit_dilation
#print axioms selectedBit_congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
