import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearAddition

/-! # Restricting a sheared matrix to an invariant subspace

If the image of the shear increment lies in the subspace, composing
with the shear preserves invariance. The formula gives the induced
action in the original frame, even if its columns are dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b t A P T U X : PTm n}

def shearRestriction (p N a b t U X A P T : PTm n) :=
  add p a a T (through p a b t a U X (mul p t N a (tailOut p b t) (mul p N N a A P)))

ipra_subst shearRestriction [subst_add,subst_through,subst_mul,subst_tailOut]

theorem shear_restrict_action (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hx : Γ ⊢[PRAAx] lt X (size p b t))
    (incl : Γ ⊢[PRAAx] mul p N a b P U ≐ headIn p b t)
    (act : Γ ⊢[PRAAx] mul p N a a P T ≐ mul p N N a A P) :
    Γ ⊢[PRAAx] mul p N a a P (shearRestriction p N a b t U X A P T) ≐
      mul p N N a (mul p N N N (blockShear p N b t X) A) P := by
  have h := le_trans Common.one_le_two hp
  refine (mul_add _ _ _ _ _ _ h).eqTrans ((add_eq _ _ _ act (mul_through _ _ _ _ h incl)).eqTrans ?_)
  exact ((mul_assoc _ _ _ _ _ _ _ h).eqTrans
    (blockShear_mul hp hb hx (mul_lt _ _ _ _ _ h))).eqSymm

#print axioms shear_restrict_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
