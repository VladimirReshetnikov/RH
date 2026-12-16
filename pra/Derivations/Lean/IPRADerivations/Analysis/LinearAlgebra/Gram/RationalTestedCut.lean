import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalExceptionalCut
/-! # A level cut with an integral minor of the exceptional tests

The test rows are integral modulo the lift equations. Evaluate
them on the initial lift, pass to the restricted lattice, then
take the selected rows on the computed exceptional columns. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd)
open RationalExceptionalImage (certificate exceptional)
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

theorem with_tests (z : CutData n) (U V G e : PTm n) {R K : PTm n}
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b)
    (ir : Γ ⊢[PRAAx] integerRect R e (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul G (hcatMat C D b m k) e b (m+k))
      (matAdd R (matMul K (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k))
    (hr : Γ ⊢[PRAAx] le (RationalIntegralProjection.rank (vcatMat A C a b m) (a+b) m) (two*z.rank*f))
    (base : Γ ⊢[PRAAx] le (pw (τ*z.index) two*magnitude (disc H F b b))
      (pw z.minor two*denominatorOf (disc H F b b))) :
    let J := vcatMat A C a b m
    let S := basis J X (a+b) m b M
    let Y := preimage J X (a+b) m b M
    let c := Adapted.choose (matSub U V b b) (matMul F S b b b) b b b
    let d := Adapted.choose G c.first e b c.p
    let x := z.assemble c d (matMul (ratInv S b) L b b b) b
    let T := matMul R (vcatMat X Z m k b) e (m+k) b
    let values := matMul T S e b b
    let aux := Adapted.extraCoords (matSub U V b b) G b e (matMul F S b b b) b b
    let R := c.forward d b
    let w := x.width+c.q
    Γ ⊢[PRAAx] x.prepared P H U V G b e c.q τ M f ⋏
      certificate (matMul G x.extra e b x.q) (matMul values aux e b x.q) e x.q ⋏
      level A B C D (x.basis b c.q) (matMul Y R m b w) (matMul (matMul Z S k b b) R k b w)
        a b m k w M := by
  have h := RationalLevelColumns.construct ix iz hm src hr
  have init := RationalPairingValues.values src ix iz ir eq
  have val := RationalPairingValues.values_mul init.andE₁ init.andE₂ h.andE₁
  have minor := exceptional (matSub U V b b) b val.andE₁ val.andE₂
  have cut := z.with_lifts U V G e sp pp inv ix iz hm src hr base
  exact .andI cut.andE₁ (.andI minor cut.andE₂)

#print axioms with_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData
