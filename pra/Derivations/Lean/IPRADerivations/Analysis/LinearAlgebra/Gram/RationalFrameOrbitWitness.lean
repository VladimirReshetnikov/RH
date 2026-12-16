import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitColumns

/-! # Apply the two-sided factorization to the computed frame products -/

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

variable {X Y A : PTm n}

theorem collision_factors (ref : Γ ⊢[PRAAx] shared C F x y)
    (l : Γ ⊢[PRAAx] source C F N x X A) (r : Γ ⊢[PRAAx] source C F N y Y A)
    (e : Γ ⊢[PRAAx] collision Z C W P F I N x y a c) :
    let U := full Z C W P F I N x y a c
    let V := normal C W P F N y a c
    Γ ⊢[PRAAx] U.factored V (inst1 C.metric x) (inst1 C.level x) (inst1 C.referenceTop x)
      (inst1 C.referenceMiddle x) (N*inst1 F.degree x) (inst1 C.dimension x)
      (inst1 C.referenceWidth x) X Y A N := by
  intro U V
  let p := N*inst1 F.degree x
  let q := p+(inst1 C.dimension x+p)
  have v := change_reference (U := V) ref e.andE₂.andE₁
  refine factors (U := U) e.andE₁ v l.andE₁ (matEq_refl _ q N) (matEq_refl _ q N) ?_
  exact matEq_trans (matEq_symm (source_image U l))
    (matEq_trans e.andE₂.andE₂ (source_image_at V ref r))

#print axioms collision_factors

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
