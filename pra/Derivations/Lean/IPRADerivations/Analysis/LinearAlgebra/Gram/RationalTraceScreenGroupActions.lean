import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagFiberAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCutoff

/-! # Local actions for the partition used by the cutoff estimate

At each nonzero discarded term and its first failed flag test, the
index programs can use the output, the original index and the motion.
Test the inverse and sign law only inside the corresponding group. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalBlockTriangular (zeroMat)
open RationalIntegralPlane (inclusions)
open RationalMatrixAlgebra (matEq matMul)
open RationalTailSystem (fiberAction selected_of_fiber)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A tag p q : PTm 2} {i M B m g t f y N E a C K z v : PTm n}

def localAction (tag F p q : PTm 2) (B m k z w v X A g t f N E a C : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let L := inclusions (g*h) h (t*h)
  let j := position X g t f
  lt j t ⟶ fiberAction tag F p q B m k z w v E a (signMetric A g t f N E C)
    (matMul X L (u*h) (u*h) (t*h+h)) L u j h

def groupActions (X F A tag p q : PTm 2) (i B m g t f y N E a C z v : PTm n) :=
  let u := source N m g t f E C y
  let w := pairT i u
  let Z := discarded X F
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    neg (matEq (inst2 Z (var 0) (Syn.shift w)) (zeroMat (Syn.shift m) (Syn.shift m))
      (Syn.shift m) (Syn.shift m)) ⟶
    localAction tag Z p q (Syn.shift B) (Syn.shift m) (inst2 tag (var 0) (Syn.shift z))
      (Syn.shift z) (Syn.shift w) (pairT (var 0) (Syn.shift v))
      (inst2 X (var 0) (Syn.shift w)) (inst2 A (Syn.shift i) (Syn.shift u))
      (Syn.shift g) (Syn.shift t) (Syn.shift f) (Syn.shift N) (Syn.shift E) (Syn.shift a)
      (Syn.shift C))

def partitionActions (X F A tag p q : PTm 2) (M B m g t f y N E a C K z v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let l := pairT (var 0) (Syn.shift z)
    covers tag (Syn.shift B) (Syn.shift K) l ⋏
    groupActions X F A tag p q (var 0) (Syn.shift B) (Syn.shift m) (Syn.shift g) (Syn.shift t)
      (Syn.shift f) (Syn.shift y) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C)
      l (pairT (var 0) (Syn.shift v)))

theorem signs_of_actions (h : Γ ⊢[PRAAx] groupActions X F A tag p q i B m g t f y N E a C z v) :
    Γ ⊢[PRAAx] groupSigns X F A tag i B m g t f y N E a C z := by
  refine .allI (.impI (.impI ?_))
  have law := (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  dsimp only [localAction] at law
  simp only [Syn.shift,RationalMatrixFamilies.subst_groups]
  exact selected_of_fiber law

theorem partitions_of_actions
    (h : Γ ⊢[PRAAx] partitionActions X F A tag p q M B m g t f y N E a C K z v) :
    Γ ⊢[PRAAx] partitions X F A tag M B m g t f y N E a C K z := by
  refine .allI (.impI ?_)
  have row := h.allOpen.wk.impE Prf.hyp0
  exact .andI row.andE₁ (signs_of_actions row.andE₂)

#print axioms signs_of_actions
#print axioms partitions_of_actions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
