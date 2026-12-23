import IPRADerivations.Algebra.FiniteFields.Words.CompanionDimension
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameImageClasses
import IPRADerivations.Combinatorics.FrameMoments.GaussianFrames

/-! # Counting distinct images of companion frames

Take the least frame for each image. The source consists of k copies of
the companion action of a valid extension field. Its automorphisms account
for the positive factor common to all the images, even when the target
admits no frames of that width.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (qBinom)
open LeanProofs.IPRA.Combinatorics.FrameMoments (count_of_frame_fibers)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t T b : PTm n}

theorem companion_image_count (k : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (e : Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) b) :
    Γ ⊢[PRAAx] FrameImages.count p t d k T (companionMatrix p d H) ≐ qBinom (pw p d) b k := by
  have aut := companion_frame_count k h (copies_count k (pos h) h.andE₂.andE₁ (field_chart h))
  refine count_of_frame_fibers (le_trans (base h) (le_base_pw h.andE₂.andE₁)) ?_
  exact (companion_frame_count k h e).eqSymm.eqTrans
    ((FrameImages.count_mul t d k T (companionMatrix p d H) (base h)).eqTrans
      (congrMul aut (.eqRefl _)))

theorem image_count_dimension (t k T : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] FrameImages.count p t d k T (companionMatrix p d H) ≐
      qBinom (pw p d) (homDimension p t d T H) k :=
  companion_image_count k h (homCount_dimension t T h)

/-- In a standard b-dimensional extension-field space this counts all
k-dimensional images, including zero when k exceeds b. -/
theorem standard_image_count (b k : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] FrameImages.count p (d*b) d k (copies p d b (companionMatrix p d H))
      (companionMatrix p d H) ≐ qBinom (pw p d) b k :=
  companion_image_count k h (copies_count b (pos h) h.andE₂.andE₁ (field_chart h))

#print axioms companion_image_count
#print axioms image_count_dimension
#print axioms standard_image_count

end LeanProofs.IPRA.Algebra.FiniteFields
