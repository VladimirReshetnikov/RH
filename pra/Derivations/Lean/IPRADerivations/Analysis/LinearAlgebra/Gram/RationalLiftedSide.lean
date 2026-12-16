import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailLevel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedSide
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionMap

/-! # Building a side of the comparison from a lift

The level change and the two kernel splittings determine both the
test entries and the projected columns. The latter agree with a fixed
map on the common block, before any lower bound on its discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd)
open RationalGramFactors (disc)
open RationalImageLattice (basis preimage)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (Adapted)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms testBound)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H A B C D X Z L F a b m k τ M f : PTm n}
variable {U V E e T N W G Y' O J' L' j t : PTm n}

def computeSide (z : CutData n) (H U V A C X Z L F R E W G Y' a b m k M e j : PTm n) : Side n :=
  let J := vcatMat A C a b m
  let S := basis J X (a+b) m b M
  let Y := preimage J X (a+b) m b M
  let tests := forms H E b e
  let c := Adapted.choose (matSub U V b b) (matMul F S b b b) b b b
  let d := Adapted.choose tests c.first e b c.p
  let x := z.assemble c d (matMul (ratInv S b) L b b b) b
  let values := matMul (matMul R (vcatMat X Z m k b) e (m+k) b) S e b b
  let aux := Adapted.extraCoords (matSub U V b b) tests b e (matMul F S b b b) b b
  let Q := c.forward d b
  let w := x.width+c.q
  let Y₁ := matMul Y Q m b w
  let Z₁ := matMul (matMul Z S k b b) Q k b w
  ⟨x, E, matMul values aux e b x.q, x.projectedColumns W Y₁ Z₁ m k j c.q M,
    x.commonPart Y₁ m c.q, G, Y', c.q, m, x.tailLift Y₁ Z₁ m k c.q M⟩

theorem side (z : CutData n) {R K K' L'' : PTm n}
    (hd : Γ ⊢[PRAAx] le one z.minor) (hi : Γ ⊢[PRAAx] le one z.index)
    (scale : Γ ⊢[PRAAx] T ≐ z.index*z.weight)
    (proj : Γ ⊢[PRAAx] Cut.projection A B C D H J' (forms H E b e) G Y' W K' L' a b e m k j t)
    (read : Γ ⊢[PRAAx] matEq W (matAdd (matMul O (hcatMat C D b m k) j b (m+k))
      (matMul L'' (constraints A B C D (forms H E b e) a b e m k) j (a+e) (m+k)) j (m+k)) j (m+k))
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
    let s := z.computeSide H U V A C X Z L F R E W G Y' a b m k M e j
    (Γ ⊢[PRAAx] testBound (metricGram H E b e) e s.cut.q N f z.term z.minor) →
    (Γ ⊢[PRAAx] s.lifted P H U V J' O b j t e τ T M N f
      (hcatMat A B a m k) (hcatMat C D b m k) a (m+k)) := by
  intro s budget
  have res := z.with_tests U V (forms H E b e) e sp pp inv ix iz hm src ir eq hr base
  dsimp only at res
  ipra_rcases res as ⟨prep,minor,lv⟩
  have tw := prep.andE₂.andE₂.andE₂.andE₂.andE₁
  have img := s.cut.image_data tw lv proj
  have val := RationalProjectedLevel.read (s.cut.common_level lv).andE₂.andE₂ tw read
  refine .andI ?_ (s.cut.tail_lift lv)
  exact .andI prep (.andI minor (.andI img (.andI val (.andI hd (.andI hi (.andI scale budget))))))

#print axioms side

end LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData
