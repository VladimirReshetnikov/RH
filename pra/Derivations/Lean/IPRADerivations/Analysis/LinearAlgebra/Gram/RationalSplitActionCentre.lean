import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRectangularActionScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitFinal

/-! # Scalar action on central and Eichler transformations -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {K H I F p b h M D C B : PTm n}

variable {G A E : PTm n}

theorem respects_centre (M : PTm n)
    (act : Γ ⊢[PRAAx] projectedAction K H I F p b h)
    (corner : Γ ⊢[PRAAx] respectsRect H F C p p h) :
    Γ ⊢[PRAAx] respects K K (centre C M p b) (p+(b+p)) h :=
  respects_shear act (respectsRect_scale (natCode M) (respectsRect_zero H I p b h))
    (respectsRect_scale (natCode M) corner)
    (respectsRect_scale (natCode M) (respectsRect_zero I F b p h))

def correctionAction (H I F G A E p b h : PTm n) :=
  respectsRect H I (dual G E b p) p b h ⋏
    respectsRect H F (metricGram A E b p) p p h ⋏ respectsRect I F E b p h

ipra_subst correctionAction [subst_respectsRect,subst_dual,subst_metricGram]

theorem respects_eichler (M : PTm n)
    (act : Γ ⊢[PRAAx] projectedAction K H I F p b h)
    (ok : Γ ⊢[PRAAx] correctionAction H I F G A E p b h) :
    Γ ⊢[PRAAx] respects K K (eichler G A E M p b) (p+(b+p)) h :=
  respects_shear act (respectsRect_scale (natCode M) ok.andE₁)
    (respectsRect_scale (natCode M) (respectsRect_scale (natCode M) ok.andE₂.andE₁))
    (respectsRect_scale (natCode M) ok.andE₂.andE₂)

#print axioms respects_centre
#print axioms respects_eichler

end LeanProofs.IPRA.Analysis.RationalSplitColumn
