import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.MultiSums

/-! # Carrying a common multiplier through a family of exponents -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Carry the multiplier alongside the old parameter, leaving seeds unchanged. -/
def scaledSeed (V : PTm 2) : PTm 2 :=
  inst2 V (var 0) (sndT (var 1))

def scaledTable (A : PTm 3) : PTm 3 :=
  fstT (var 2) * inst3 A (var 0) (var 1) (sndT (var 2))

theorem scaledSeed_at (V : PTm 2) (j c z : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaledSeed V) j (pairT c z) ≐ inst2 V j z := by
  ipra_eval! [scaledSeed,subst_inst2]

theorem scaledTable_at (A : PTm 3) (i j c z : PTm n) :
    Γ ⊢[PRAAx] inst3 (scaledTable A) i j (pairT c z) ≐ c * inst3 A i j z := by
  ipra_eval! [scaledTable,subst_inst3]

#print axioms scaledSeed_at
#print axioms scaledTable_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
