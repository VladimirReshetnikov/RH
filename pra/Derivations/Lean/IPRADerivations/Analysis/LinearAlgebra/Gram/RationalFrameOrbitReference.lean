import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitFactors

/-! # Transport a frame stabilizer between equal reference data -/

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

def shared (C : Motion) (F : KernelFamily) (x y : PTm n) :=
  inst1 F.degree y ≐ inst1 F.degree x ⋏ inst1 C.dimension y ≐ inst1 C.dimension x ⋏
    inst1 C.metric y ≐ inst1 C.metric x ⋏ inst1 C.level y ≐ inst1 C.level x ⋏
    inst1 C.referenceTop y ≐ inst1 C.referenceTop x ⋏
    inst1 C.referenceMiddle y ≐ inst1 C.referenceMiddle x ⋏
    inst1 C.referenceWidth y ≐ inst1 C.referenceWidth x

ipra_subst shared [subst_inst1]

private def accepts (U L D K B G M R T p b s : PTm n) :=
  (OrbitMap.mk U L D K B).allowed G M R T p b s

ipra_subst accepts [allowed,subst_special,subst_metric,subst_matEq,subst_matMul,subst_stack,
  subst_zeroMat,subst_shear]

private theorem transport {L D K B Q : PTm n}
    (s : Γ ⊢[PRAAx] shared C F x y)
    (h : Γ ⊢[PRAAx] accepts Q L D K B (inst1 C.metric y) (inst1 C.level y)
      (inst1 C.referenceTop y) (inst1 C.referenceMiddle y)
      (N*inst1 F.degree y) (inst1 C.dimension y) (inst1 C.referenceWidth y)) :
    Γ ⊢[PRAAx] accepts Q L D K B (inst1 C.metric x) (inst1 C.level x)
      (inst1 C.referenceTop x) (inst1 C.referenceMiddle x)
      (N*inst1 F.degree x) (inst1 C.dimension x) (inst1 C.referenceWidth x) := by
  unfold shared at s
  ipra_rcases s as ⟨deg,dim,g,m,r,t,w⟩
  ipra_rw [deg,dim,g,m,r,t,w] at h using [subst_inst1,subst_accepts]
  exact h

theorem change_reference {U : OrbitMap n}
    (s : Γ ⊢[PRAAx] shared C F x y)
    (h : Γ ⊢[PRAAx] U.stabilizes C F N y) :
    Γ ⊢[PRAAx] U.stabilizes C F N x :=
  transport (Q := U.matrix) (L := U.step) (D := U.row) (K := U.corner) (B := U.column) s h

#print axioms change_reference

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
