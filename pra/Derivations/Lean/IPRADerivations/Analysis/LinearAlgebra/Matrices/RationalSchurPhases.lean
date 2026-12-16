import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurQuadrature
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalPhaseClamp

/-! # Construct a signed quadrature from reciprocal weights and two phase components

Use the common denominator of the two inverse weights for the phase.
The clamp acts as the identity on components in the prescribed range.
The absolute estimate also holds without any assumption at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.SchurSum.Samples

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (CutPair)
open RationalEnergyComparison (phase phase_majorizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R i y : PTm n}

def reciprocal (a l r u v h g w q c d : PTm 2) : Samples :=
  ⟨phase (a*l*r) h g (u*v), CutPair.reciprocal a l r u v,w,q,c,d⟩

theorem reciprocal_admissible (a l r u v h g w : PTm 2) {q c d : PTm 2}
    (pos : Γ ⊢[PRAAx] le one (inst2 q i y))
    (price : Γ ⊢[PRAAx] le (D*(inst2 c i y*inst2 d i y)) (R*pw (inst2 q i y) two)) :
    Γ ⊢[PRAAx] (reciprocal a l r u v h g w q c d).admissible i y D R one one := by
  refine .andI pos (.andI (phase_majorizes (a*l*r) h g (u*v) (inst2 w i y) (pairT i y))
    (.andI (CutPair.cancellation a l r u v (inst2 w i y) (pairT i y))
      ?_))
  dsimp only [reciprocal]
  exact le_congr (by ipra_ring) (by ipra_ring) price

#print axioms reciprocal_admissible

end LeanProofs.IPRA.Analysis.SchurSum.Samples
