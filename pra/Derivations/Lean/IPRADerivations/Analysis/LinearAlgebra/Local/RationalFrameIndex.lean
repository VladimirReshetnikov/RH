import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturation

/-! # Coordinates of an integral image in its saturation

The selected frame generates the image over the integers. Its
coordinates in the saturated basis form a square integral matrix
of nonzero determinant. The same reader works on all input columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank subst_rank sectionOf subst_sectionOf selected read reader_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frame (B d u : PTm n) := matMul B (sectionOf B d u) d u (rank B d u)
def reader (B d u : PTm n) := RationalSaturation.reader (frame B d u) d (rank B d u)
def basis (B d u : PTm n) := RationalSaturation.basis (frame B d u) d (rank B d u)
def change (B d u : PTm n) := matMul (reader B d u) (frame B d u) (rank B d u) d (rank B d u)

ipra_subst frame [subst_matMul,subst_sectionOf,subst_rank]
ipra_subst reader [RationalSaturation.subst_reader,subst_frame,subst_rank]
ipra_subst basis [RationalSaturation.subst_basis,subst_frame,subst_rank]
ipra_subst change [subst_matMul,subst_reader,subst_frame,subst_rank]

private theorem extend {B F T D K d r u : PTm n}
    (back : Γ ⊢[PRAAx] matEq (matMul K (matMul D F r d r) d r r) F d r)
    (span : Γ ⊢[PRAAx] matEq (matMul F T d r u) B d u) :
    Γ ⊢[PRAAx] matEq (matMul K (matMul D B r d u) d r u) B d u := by
  let P := matMul K D d r d
  have fix := matEq_trans (matMul_assoc K D F d r d r) back
  refine matEq_trans (matEq_symm (matMul_assoc K D B d r d u)) ?_
  refine matEq_trans (matMul_congr_right P d d u (matEq_symm span)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc P F T d d r u))
    (matEq_trans (matMul_congr_left T d r u fix) span)

theorem spec {B d u : PTm n} (ib : Γ ⊢[PRAAx] integerRect B d u) :
    let r := rank B d u
    let F := frame B d u
    let D := reader B d u
    let K := basis B d u
    let A := change B d u
    Γ ⊢[PRAAx] integerMatrix A r ⋏ nonzero (determinant A r) ⋏ integerRect D r d ⋏
      matEq (matMul K A d r r) F d r ⋏ matEq (matMul K (matMul D B r d u) d r u) B d u := by
  have proj := selected (Γ := Γ) B d u
  have sat := RationalSaturation.saturated (reader_left proj (read B d u))
  ipra_rcases sat as ⟨_,id,_,back,nz⟩
  have ia := integer_mul id (integer_mul ib proj.andE₂.andE₁)
  exact .andI ia (.andI nz (.andI id (.andI back (extend back proj.andE₂.andE₂.andE₂))))

#print axioms spec

end LeanProofs.IPRA.Analysis.RationalFrameIndex
