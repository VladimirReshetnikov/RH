import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitStages

/-! # Act by the product of the two normalization moves -/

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

theorem normalize (m : Γ ⊢[PRAAx] C.moved W N x a)
    (r : Γ ⊢[PRAAx] P.realigned C W F T (F.multipliers N x c) N x c a) :
    let p := N*inst1 F.degree x
    let d := inst1 C.dimension x
    Γ ⊢[PRAAx] normalAllowed C W P F N x a c ⋏
      matEq (normalImage C W P F N x a c) (finish C W P F N x a c p d) (p+(d+p)) N := by
  intro p d
  unfold Motion.moved at m
  unfold Padding.realigned at r
  ipra_rcases m as ⟨f₁,m₁,_⟩
  ipra_rcases r as ⟨deg,width,f₂,m₂⟩
  ipra_rw [deg] at f₁ using [subst_fixed,subst_inst1,Motion.subst_correction]
  ipra_rw [deg,width] at m₁ using [subst_inst1,subst_matEq,subst_matMul,subst_stack,
    subst_eichler,subst_top,Motion.subst_correction,Motion.subst_normalized]
  refine .andI (compose_allowed (along_allowed f₂) (along_allowed f₁)) ?_
  exact compose_action (second C P F N x c p d) (first C W N x a p d) (inst1 C.level x) p d
    m₂.andE₁ m₁

#print axioms normalize

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
