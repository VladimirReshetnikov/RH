import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianDefectRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianEvaluation

/-! # Linear rows for the two coordinates of the multiplication error -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open RationalArithmetic (represents)
open RationalRepresentations (scalar_congr)
open ComplexLogarithmRemainder (re im)
open RationalIntegralBlocks (integerBasis integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d U V X Y : PTm n}

theorem represents_re_defect (Q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] represents (dot (defectRow U U V E d Q X (-value U d X) (value V d X)) d Y)
      (re (defect E d Q U V X Y)) one := by
  refine scalar_congr (.eqRefl _) (ZT.derive ?_) (.eqRefl _)
    (represents_defectRow Q (-value U d X) (value V d X) base iu iu iv ix iy)
  simp only [re_defect,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg]
  ring

theorem represents_im_defect (Q : PTm n) (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] represents (dot (defectRow V U V E d Q X (-value V d X) (-value U d X)) d Y)
      (im (defect E d Q U V X Y)) one := by
  refine scalar_congr (.eqRefl _) (ZT.derive ?_) (.eqRefl _)
    (represents_defectRow Q (-value V d X) (-value U d X) base iv iu iv ix iy)
  simp only [im_defect,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg]
  ring

#print axioms represents_re_defect
#print axioms represents_im_defect

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
