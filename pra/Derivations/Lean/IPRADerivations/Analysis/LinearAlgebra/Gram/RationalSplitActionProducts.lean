import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitActionMoves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceCollision

/-! # Transport scalar compatibility to the common frame dimensions -/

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

namespace OrbitMap

variable {K : PTm n}

private theorem change_dimensions {A : PTm n}
    (s : Γ ⊢[PRAAx] shared C F x y)
    (ok : Γ ⊢[PRAAx] respects K K A
      (N*inst1 F.degree y+(inst1 C.dimension y+N*inst1 F.degree y)) (inst1 F.degree y)) :
    Γ ⊢[PRAAx] respects K K A
      (N*inst1 F.degree x+(inst1 C.dimension x+N*inst1 F.degree x)) (inst1 F.degree x) := by
  have deg := s.andE₁
  have dim := s.andE₂.andE₁
  ipra_rw [deg,dim] at ok using [subst_inst1,subst_respects]
  exact ok

theorem compatible_at_source
    (s : Γ ⊢[PRAAx] shared C F x y)
    (ok : Γ ⊢[PRAAx] normalBlocks K C W P F N y a c) :
    Γ ⊢[PRAAx] (normal C W P F N y a c).compatible K C F N x :=
  change_dimensions (A := (normal C W P F N y a c).matrix) s (normal_compatible ok)

#print axioms compatible_at_source

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
