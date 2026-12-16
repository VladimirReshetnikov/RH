import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitWitness
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoicePair

/-! # Apply representative selection to the two computed products -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily} {Z : Closing} {I : Family}
variable {T N x y a c p d : PTm n}

namespace FrameChoice

open OrbitMap (full normal shared source collision collision_factors change_reference)

variable {D : Data n} {X Y : Lift n} {m k : PTm n}

def comparison (D : Data n) (X Y : Lift n) (Z : Closing) (C : Motion) (W : GramFamily)
    (P : Padding) (F : KernelFamily) (I : Family) (N x y a c m k : PTm n) :=
  shared C F x y ⋏ source C F N x X.matrix D.columns ⋏ source C F N y Y.matrix D.columns ⋏
    tests D X Y (full Z C W P F I N x y a c) (normal C W P F N y a c)
      (inst1 C.metric x) (inst1 C.level x) (inst1 C.referenceTop x) (inst1 C.referenceMiddle x)
      (N*inst1 F.degree x) (inst1 C.dimension x) (inst1 C.referenceWidth x) N (inst1 F.degree x) m k

theorem separate (ok : Γ ⊢[PRAAx] comparison D X Y Z C W P F I N x y a c m k) :
    Γ ⊢[PRAAx] collision Z C W P F I N x y a c ⟶ m ≐ k := by
  unfold comparison at ok
  ipra_rcases ok as ⟨ref,l,r,test⟩
  refine .impI ?_
  have e : collision Z C W P F I N x y a c :: Γ ⊢[PRAAx] collision Z C W P F I N x y a c :=
    Prf.hyp0
  have v := change_reference (U := normal C W P F N y a c) ref.wk e.andE₂.andE₁
  exact index_eq test.wk e.andE₁ v (collision_factors ref.wk l.wk r.wk e)

#print axioms separate

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
