import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMatrixBits

/-! # Bounded test for an isomorphism of marked middle lattices -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bounded_reflection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace OrbitMap

ipra_bounded markedIso (G H I N K B L A M b h r) as markedIsoB formula_markedIsoB
  using [formula_levelB, formula_respectsB, formula_inverseB, RationalOrthogonalBasis.formula_matEqB]

def classTest (U V : OrbitMap n) (G H I N K M p b h r X Y A : PTm n) : BFm n :=
  markedIsoB G H I N K (U.middleChange V X Y p b) (V.middleChange U Y X p b)
    (midBlock (U.rightStep V X A p b) p b) M b h r

theorem classTest_spec (U V : OrbitMap n) (G H I N K M p b h r X Y A : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bit (U.classTest V G H I N K M p b h r X Y A) var ≐ one)
      (markedIso G H I N K (U.middleChange V X Y p b) (V.middleChange U Y X p b)
        (midBlock (U.rightStep V X A p b) p b) M b h r) := by
  have spec := bounded_reflection (Γ := Γ) (U.classTest V G H I N K M p b h r X Y A) var
  rw [Fm.subst_id] at spec
  exact spec

#print axioms classTest_spec

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
