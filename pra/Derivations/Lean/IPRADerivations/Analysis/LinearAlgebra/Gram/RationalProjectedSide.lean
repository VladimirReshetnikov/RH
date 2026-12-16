import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedEstimates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSameKernel

/-! # One side of a comparison of projected cuts

Keep the actual projected columns and the test minor together.
This lets the two sides determine the joint lattice before either
side needs a discriminant lower estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalIntegralBlocks (integerRect)
open RationalCommonIndex (projected_bound projected_left)
open RationalExceptionalImage (certificate)
open RationalGramFactors (disc)
open RationalIndependentColumns (metricLeft)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSelectedTests (forms values testBound)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

structure Side (n : ℕ) where
  cut : Cut n
  tests : PTm n
  entries : PTm n
  columns : PTm n
  coefficients : PTm n
  map : PTm n
  target : PTm n
  tail : PTm n
  generators : PTm n
  lift : PTm n

namespace Side

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O b j t e τ T M N f D I : PTm n}

def valid (s : Side n) (P H U V J O b j t e τ T M N f : PTm n) :=
  let x := s.cut
  x.prepared P H U V (forms H s.tests b e) b e s.tail τ M f ⋏
  certificate (values H s.tests x.extra b e x.q) s.entries e x.q ⋏
  x.imageData H J s.map s.target s.columns s.coefficients b s.generators j t M ⋏
  matEq s.columns (matMul O x.common j b x.p) j x.p ⋏
  le one x.minor ⋏ le one x.index ⋏ T ≐ x.index*x.weight ⋏
  testBound (metricGram H s.tests b e) e x.q N f x.term x.minor

def lifted (s : Side n) (P H U V J O b j t e τ T M N f R A r d : PTm n) :=
  s.valid P H U V J O b j t e τ T M N f ⋏
  integerRect s.lift d s.tail ⋏
  matEq (matMul R s.lift r d s.tail) (zeroMat r s.tail) r s.tail ⋏
  matEq (matMul A s.lift b d s.tail) s.cut.last b s.tail

def lattice (s : Side n) (j t M : PTm n) :=
  RationalImageIntersection.basis s.columns s.map s.target j t s.generators s.cut.p M

theorem independent (s : Side n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (h : Γ ⊢[PRAAx] s.valid P H U V J O b j t e τ T M N f) :
    Γ ⊢[PRAAx] matEq (matMul (metricLeft J s.columns j s.cut.p) s.columns s.cut.p j s.cut.p)
      (identityMat s.cut.p) s.cut.p s.cut.p := by
  have inv := s.cut.first_inverse h.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact projected_left sh ph inv h.andE₂.andE₂.andE₁.andE₂.andE₂.andE₁

def minorValue (s : Side n) (H b e : PTm n) :=
  let W := values H s.tests s.cut.extra b e s.cut.q
  magnitude (RationalScalarDeterminantGaussianEmbedding.determinant
    (RationalExceptionalImage.minor W s.entries e s.cut.q) s.cut.q)

theorem estimates_at (s : Side n) {z : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] s.valid P H U V J O b j t e τ T M N f)
    (meet : Γ ⊢[PRAAx] le z (s.minorValue H b e))
    (low : let X := s.lattice j t M
      Γ ⊢[PRAAx] le (D*denominatorOf (disc J X j s.cut.p)) (pw I two*magnitude (disc J X j s.cut.p))) :
    Γ ⊢[PRAAx] s.cut.estimates H b s.tail D I τ T M N f z := by
  unfold valid at h
  dsimp only at h
  ipra_rcases h as ⟨prep,cert,img,_,hd,hi,scale,budget⟩
  unfold Cut.imageData at img
  ipra_rcases img as ⟨ix,iy,gram,eq⟩
  have inv := s.cut.first_inverse prep.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have bound := projected_bound sh ph inv gram hm ix iy eq low
  exact s.cut.from_selected_at hb sh ph hd hi scale prep bound hn budget cert meet

theorem checked (s : Side n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] s.valid P H U V J O b j t e τ T M N f)
    (low : let X := s.lattice j t M
      Γ ⊢[PRAAx] le (D*denominatorOf (disc J X j s.cut.p)) (pw I two*magnitude (disc J X j s.cut.p))) :
    Γ ⊢[PRAAx] s.cut.checked P H U V b s.tail D I τ T M N f := by
  have prep := h.andE₁
  have est := s.estimates_at hb sh ph hm hn h (z := one)
    h.andE₂.andE₁.andE₂.andE₂.andE₁ low
  unfold Cut.prepared at prep
  ipra_rcases prep as ⟨_,ker,rk,agree,_,_,_⟩
  exact .andI ker (.andI rk (.andI agree est))

#print axioms independent
#print axioms checked

end Side
end LeanProofs.IPRA.Analysis.PairedDiscriminants
