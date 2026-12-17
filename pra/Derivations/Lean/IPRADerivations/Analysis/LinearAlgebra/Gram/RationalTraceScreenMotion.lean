import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionCodes

/-! # The action of a selected section is the single-term action -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalIntegralPlane (coordinates lattice positiveAction)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram (MotionPair)

variable {n : ℕ}

theorem action_at_rank (z : MotionPair n) (X A P N E C g f r : PTm n)
    (chart : z.chart = coordinates P N g z.blocks (two*f))
    (metric : z.G = lattice N g z.blocks (two*f))
    (transport : z.transport = positiveAction A N g z.blocks (two*f))
    (size : z.u = g+one+(z.blocks+z.blocks)) :
    let h := two*f
    let V := (z.sourceModel X h).byRank (basisTraceGram E C h) g z.u h r
    (z.integralModel X h zero).sectionAction g z.u h V = action X A P N E C g z.blocks f r := by
  intro h V
  rw [FrameModel.sectionAction_plane (P := P) (N := N) _ _ chart]
  dsimp only [V,h,MotionPair.sourceModel,MotionPair.integralModel,MotionPair.motion]
  rw [chart,metric,transport,size]
  rfl

#print axioms action_at_rank

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
