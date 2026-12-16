import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualCompatibility

/-! # Integral representatives of the moving tests

Read the same scaled coordinate on the source and target.
The equation for the graph gives the correction through the
constraints before either change of basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerRect subst_integerRect integer_vcat)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalSelectedTests

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H h N U Z W L b e S T R K m r : PTm n}

theorem lifted_rows (s : TracePair n)
    (cols : Γ ⊢[PRAAx] b ≐ s.v*h) (rows : Γ ⊢[PRAAx] e ≐ two*h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (move : Γ ⊢[PRAAx] s.motion H h N U Z W L)
    (graph : Γ ⊢[PRAAx] matEq (matMul U S b b m) (matAdd T (matMul K R b r m) b m) b m) :
    let A := scaleMat (natCode N) L h b
    (Γ ⊢[PRAAx] integerRect (matMul A S h b m) h m) →
    (Γ ⊢[PRAAx] integerRect (matMul A T h b m) h m) →
    (Γ ⊢[PRAAx] integerRect (readRows A S T h b m) e m ⋏
      matEq (matMul (forms H (s.tests h) b e) S e b m)
        (matAdd (readRows A S T h b m) (matMul (readError A K h b r) R e r m) e m) e m) := by
  intro A src tgt
  have tests := s.test_rows cols rows reg.andE₂.andE₂.andE₁ move
  have dim : Γ ⊢[PRAAx] e ≐ h+h := rows.eqTrans (by ipra_ring)
  refine .andI ?_ (stack_lift tests dim graph)
  ipra_rw [dim] using [subst_integerRect]
  exact integer_vcat src tgt

#print axioms lifted_rows

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
