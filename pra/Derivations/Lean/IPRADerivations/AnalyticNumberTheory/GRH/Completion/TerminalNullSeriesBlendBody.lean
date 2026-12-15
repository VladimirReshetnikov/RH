import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainCovariance

/-! A finite rational weighted sum of the two families evaluated at
the same sample and the same parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def blendBody (W Y : PTm 2) : PTm 2 := multiply W Y

theorem blend_body_at (W Y : PTm 2) (i x : PTm n) :
    inst2 (blendBody W Y) i x = multiply (inst2 W i x) (inst2 Y i x) := by
  simp only [blendBody,inst2,subst_multiply]

#print axioms blend_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
