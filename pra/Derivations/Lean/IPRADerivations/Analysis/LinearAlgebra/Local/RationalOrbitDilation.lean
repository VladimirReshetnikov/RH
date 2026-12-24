import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitCutoff
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedBitDilation
import IPRADerivations.Foundations.PositiveScaleComparison

/-! # Dilating a selected column and its norm cutoff together

A positive dilation scales both cutoff comparisons by the same
positive factor. Equality of the bits allows direct substitution
inside finite sums, including on rejected inputs. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.NaturalMinimum (choose choose_scale)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isRatAlg)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n} {R H t q : PTm n}

theorem orbitBit_congr (D C t : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] orbitBit E e d D C t X ≐ orbitBit E e d D C t Y := by
  have m := norm_congr E eq
  exact congrMul (selectedBit_congr D C alg base ie ix iy eq)
    (congrMul (Common.congrEqb (congrMonus m (.eqRefl t)) (.eqRefl zero))
      (congrMonus (.eqRefl one) (Common.congrEqb (congrMonus m (.eqRefl zero)) (.eqRefl zero))))

theorem orbitBit_dilation (D C t : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode q) X d one) d one) :
    Γ ⊢[PRAAx] orbitBit E e d D C (pw q d * t) Y ≐ orbitBit E e d D C t X := by
  have m := norm_scale base ix eq
  have pos := pw_one_le hq d
  have upper : Γ ⊢[PRAAx] choose (norm E d Y) (pw q d * t) ≐ choose (norm E d X) t :=
    (Common.congrEqb (congrMonus m (.eqRefl _)) (.eqRefl _)).eqTrans (choose_scale _ t pos)
  have lower : Γ ⊢[PRAAx] choose (norm E d Y) zero ≐ choose (norm E d X) zero :=
    (Common.congrEqb (congrMonus m (mul_zero (pw q d)).eqSymm) (.eqRefl _)).eqTrans
      (choose_scale _ zero pos)
  exact congrMul (selectedBit_dilation D C alg base ie ix iy hq eq)
    (congrMul upper (congrMonus (.eqRefl _) lower))

#print axioms orbitBit_congr
#print axioms orbitBit_dilation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
