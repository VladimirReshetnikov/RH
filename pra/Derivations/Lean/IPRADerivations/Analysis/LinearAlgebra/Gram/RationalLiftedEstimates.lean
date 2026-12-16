import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestedCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedCut

/-! # The three cut estimates from a single initial lift

Apply the level change and the two integral basis splits just once.
The same columns give the exceptional minor, the integral projection
of the common part and the tail for the pair gain. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd)
open RationalGramFactors (disc)
open RationalImageLattice (basis preimage)
open RationalIndependentColumns (nullity selectedRank)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (Adapted)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSelectedTests (forms testBound)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalLevelColumns (lifts)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H A B C D X Z L F a b m k τ M f : PTm n}
variable {U V E e T N I δ W G Y' O J' L' j t : PTm n}

def Cut.checked (x : Cut n) (P H U V b r δ I τ T M N f : PTm n) :=
  nullity P (matSub U V b b) b b ≐ x.width ⋏
  selectedRank P (matSub U V b b) b b ≐ r ⋏ x.agrees U V b ⋏
  x.estimates H b r δ I τ T M N f one

theorem CutData.estimates (z : CutData n) {R K : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one z.minor) (hi : Γ ⊢[PRAAx] le one z.index)
    (scale : Γ ⊢[PRAAx] T ≐ z.index*z.weight)
    (hn : Γ ⊢[PRAAx] le one N)
    (proj : Γ ⊢[PRAAx] Cut.projection A B C D H J' (forms H E b e) G Y' W O L' a b e m k j t)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b)
    (ir : Γ ⊢[PRAAx] integerRect R e (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul (forms H E b e) (hcatMat C D b m k) e b (m+k))
      (matAdd R (matMul K (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k))
    (hr : Γ ⊢[PRAAx] le (RationalIntegralProjection.rank (vcatMat A C a b m) (a+b) m) (two*z.rank*f))
    (base : Γ ⊢[PRAAx] le (pw (τ*z.index) two*magnitude (disc H F b b))
      (pw z.minor two*denominatorOf (disc H F b b))) :
    let J := vcatMat A C a b m
    let S := basis J X (a+b) m b M
    let Y := preimage J X (a+b) m b M
    let c := Adapted.choose (matSub U V b b) (matMul F S b b b) b b b
    let d := Adapted.choose (forms H E b e) c.first e b c.p
    let x := z.assemble c d (matMul (ratInv S b) L b b b) b
    let Q := c.forward d b
    let w := x.width+c.q
    let Z' := matMul (matMul Z S k b b) Q k b w
    let bound := x.projectedBasis W (matMul Y Q m b w) Z' G Y' m k j t c.q M
    (Γ ⊢[PRAAx] testBound (metricGram H E b e) e x.q N f z.term z.minor) →
    (Γ ⊢[PRAAx] le (δ*denominatorOf (disc J' bound j x.p))
      (pw I two*magnitude (disc J' bound j x.p))) →
    (Γ ⊢[PRAAx] x.checked P H U V b c.q δ I τ T M N f) := by
  intro J S Y c d x Q w Z' bound budget low
  have res := z.with_tests U V (forms H E b e) e sp pp inv ix iz hm src ir eq hr base
  dsimp only at res
  ipra_rcases res as ⟨prep,minor,lv⟩
  have all := x.projected_estimates hb sh ph hd hi scale prep hn budget minor hm lv proj low
  unfold Cut.prepared at prep
  ipra_rcases prep as ⟨_,ker,rk,agree,_,_,_⟩
  exact .andI ker (.andI rk (.andI agree all))

#print axioms CutData.estimates

end LeanProofs.IPRA.Analysis.PairedDiscriminants
