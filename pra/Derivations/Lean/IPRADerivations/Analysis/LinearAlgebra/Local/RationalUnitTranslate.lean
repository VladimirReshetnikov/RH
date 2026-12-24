import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightTriangle

/-! # Translating a box along the algebra unit

Shift each column of height at most m by (d²D + 3)m times
the unit. The height of every translate stays linear in m. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalColumnHeight (height height_add height_scale subst_height)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_add)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y U : PTm n}

def unitTranslate (e d D m X : PTm n) :=
  matAdd X (scaleMat (natCode ((factor d D + num 3) * m)) e d one) d one

def translateFactor (e d D : PTm n) := (factor d D + num 3) * height e d + one

ipra_subst unitTranslate [subst_matAdd,subst_scaleMat,subst_natCode,subst_factor]
ipra_subst translateFactor [subst_factor,subst_height]

theorem translate_integer (D m : PTm n) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integerRect (unitTranslate e d D m X) d one :=
  integer_add ix (integer_scale _ ie)

theorem translate_height (D : PTm n) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hx : Γ ⊢[PRAAx] le (height X d) m) :
    Γ ⊢[PRAAx] le (height (unitTranslate e d D m X) d) (translateFactor e d D * m) := by
  let q := (factor d D + num 3) * m
  refine le_trans (height_add ix (integer_scale q ie)) ?_
  refine le_congr (congrAdd (.eqRefl _) (height_scale q ie).eqSymm) ?_
    (add_le_add₂ hx (le_refl (q * height e d)))
  unfold translateFactor q
  ipra_ring

#print axioms translate_integer
#print axioms translate_height

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
