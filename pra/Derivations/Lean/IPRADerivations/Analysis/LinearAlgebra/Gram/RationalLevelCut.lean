import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreparedCut
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportLevel

/-! # Constructing an adapted cut with integral level lifts

Only the rank of the stacked first blocks controls the level cost.
Apply the integral change of columns to the adjusted lift too, so
that the lift represents the actual three-block basis. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalGramFactors (disc)
open RationalImageLattice (basis preimage)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (Adapted)
open RationalLevelColumns (lifts level transport_level)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H A B C D X Z L F a b m k τ M f : PTm n}

theorem with_lifts (z : CutData n) (U V G e : PTm n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b)
    (hr : Γ ⊢[PRAAx] le (RationalIntegralProjection.rank (vcatMat A C a b m) (a+b) m) (two*z.rank*f))
    (base : Γ ⊢[PRAAx] le (pw (τ*z.index) two*magnitude (disc H F b b))
      (pw z.minor two*denominatorOf (disc H F b b))) :
    let J := vcatMat A C a b m
    let S := basis J X (a+b) m b M
    let Y := preimage J X (a+b) m b M
    let c := Adapted.choose (matSub U V b b) (matMul F S b b b) b b b
    let d := Adapted.choose G c.first e b c.p
    let x := z.assemble c d (matMul (ratInv S b) L b b b) b
    let R := c.forward d b
    let w := x.width+c.q
    Γ ⊢[PRAAx] x.prepared P H U V G b e c.q τ M f ⋏
      level A B C D (x.basis b c.q) (matMul Y R m b w) (matMul (matMul Z S k b b) R k b w)
        a b m k w M := by
  have h := RationalLevelColumns.construct ix iz hm src hr
  have cut := z.prepare U V G e sp pp inv h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ base
  exact .andI cut.andE₁ (transport_level h iz cut.andE₂.andE₁ cut.andE₂.andE₂)

#print axioms with_lifts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData
