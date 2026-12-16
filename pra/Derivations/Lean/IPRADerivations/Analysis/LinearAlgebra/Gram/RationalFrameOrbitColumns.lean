import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitReference

/-! # Read a frame as the image of specified source columns -/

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

open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {X Y A : PTm n} {U V : OrbitMap n}

def source (C : Motion) (F : KernelFamily) (N x X A : PTm n) :=
  let p := N*inst1 F.degree x
  let d := inst1 C.dimension x
  let q := p+(d+p)
  nonzero (determinant X q) ⋏
    matEq (stack (inst1 C.upper x) (inst1 C.middle x) (inst1 C.lower x) p d N) (matMul X A q q N) q N

ipra_subst source [subst_inst1,subst_nonzero,subst_determinant,subst_matEq,subst_stack,subst_matMul]

theorem source_image (U : OrbitMap n) (h : Γ ⊢[PRAAx] source C F N x X A) :
    let p := N*inst1 F.degree x
    let d := inst1 C.dimension x
    let q := p+(d+p)
    Γ ⊢[PRAAx] matEq (U.image C F N x) (matMul U.matrix (matMul X A q q N) q q N) q N := by
  intro p d q
  exact matMul_congr_right U.matrix q q N h.andE₂

private theorem resize {B L q r : PTm n} (eq : Γ ⊢[PRAAx] q ≐ r)
    (h : Γ ⊢[PRAAx] matEq B (matMul L (matMul Y A q q N) q q N) q N) :
    Γ ⊢[PRAAx] matEq B (matMul L (matMul Y A r r N) r r N) r N := by
  ipra_rw [← eq] using [subst_matEq,subst_matMul]
  exact h

theorem source_image_at (U : OrbitMap n) (s : Γ ⊢[PRAAx] shared C F x y)
    (h : Γ ⊢[PRAAx] source C F N y Y A) :
    let p := N*inst1 F.degree x
    let d := inst1 C.dimension x
    let q := p+(d+p)
    Γ ⊢[PRAAx] matEq (U.image C F N y) (matMul U.matrix (matMul Y A q q N) q q N) q N := by
  refine resize ?_ (source_image U h)
  ipra_rw [s.andE₁,s.andE₂.andE₁] using [subst_inst1]

#print axioms source_image_at

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
