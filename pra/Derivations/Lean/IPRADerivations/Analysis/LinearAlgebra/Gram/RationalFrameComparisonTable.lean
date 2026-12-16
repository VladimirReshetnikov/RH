import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameComparisonData

/-! # Evaluate bounded comparisons at the two computed products -/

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

open OrbitMap (full normal shared source)

variable {D : Data n} {X Y : Lift n} {m k : PTm n}

def geometry (D : Data n) (X Y : Lift n) (Z : Closing) (C : Motion) (W : GramFamily)
    (P : Padding) (F : KernelFamily) (I : Family) (N x y a c : PTm n) :=
  shared C F x y ⋏ source C F N x X.matrix D.columns ⋏ source C F N y Y.matrix D.columns ⋏
    OrbitMap.fullBlocks D.action Z C W P F I N x y a c ⋏
    OrbitMap.normalBlocks D.action C W P F N y a c ⋏
    inputs D X Y
      (inst1 C.metric x) (inst1 C.level x)
      (N*inst1 F.degree x) (inst1 C.dimension x) N (inst1 F.degree x)

def ballotAt (D : Data n) (X Y : Lift n) (Z : Closing) (C : Motion) (W : GramFamily)
    (P : Padding) (F : KernelFamily) (I : Family) (N x y a c : PTm n) :=
  ballot D X Y (full Z C W P F I N x y a c) (normal C W P F N y a c)
      (inst1 C.metric x) (inst1 C.level x) (inst1 C.referenceTop x) (inst1 C.referenceMiddle x)
      (N*inst1 F.degree x) (inst1 C.dimension x) (inst1 C.referenceWidth x) (inst1 F.degree x)

theorem comparison_of_ranked
    (data : Γ ⊢[PRAAx] geometry D X Y Z C W P F I N x y a c)
    (rank : Γ ⊢[PRAAx] (ballotAt D X Y Z C W P F I N x y a c).ranked X.index Y.index m k) :
    Γ ⊢[PRAAx] comparison D X Y Z C W P F I N x y a c m k := by
  unfold geometry at data
  ipra_rcases data as ⟨ref,l,r,u,v,test⟩
  exact .andI ref (.andI l (.andI r (tests_of_ranked test
    (OrbitMap.full_compatible u) (OrbitMap.compatible_at_source ref v) rank)))

#print axioms comparison_of_ranked

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
