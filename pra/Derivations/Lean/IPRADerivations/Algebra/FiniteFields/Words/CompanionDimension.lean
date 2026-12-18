import IPRADerivations.Algebra.FiniteFields.Words.CompanionFrameCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRank

/-! # The dimension of the space of intertwiners from a companion

At the first empty frame length, the frame recurrence gives an upper
bound on the number of intertwiners. The preceding nonempty frame
supplies the matching lower bound by its split image. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.FrameMoments (frames)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t k T : PTm n}

def homDimension (p t d T H : PTm n) := frameRank p t d T (companionMatrix p d H)

ipra_subst homDimension [subst_frameRank,subst_companionMatrix]

theorem homDimension_bound (t T : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] le (d * homDimension p t d T H) t :=
  frameRank_bound _ _ _ (base h) h.andE₂.andE₁

theorem companion_frame_lower (h : Γ ⊢[PRAAx] valid p d H)
    (hc : Γ ⊢[PRAAx] le one (frameCount p t d k T (companionMatrix p d H))) :
    Γ ⊢[PRAAx] le (pw (pw p d) k) (homCount p t d T (companionMatrix p d H)) := by
  have m := chosenFrame_spec hc
  have a := of_frameBody m.andE₂
  have e := inside_count d (companionMatrix p d H) (base h) m.andE₁
    (frameInverse_spec a.andE₂).andE₂ a.andE₁
  exact le_congr (e.eqTrans (copies_count k (pos h) h.andE₂.andE₁ (field_chart h))) (.eqRefl _)
    (le_of_eq_add (hom_partition _ _ _ _ _ _))

theorem companion_frame_upper (h : Γ ⊢[PRAAx] valid p d H)
    (hc : Γ ⊢[PRAAx] le one (frameCount p t d k T (companionMatrix p d H)))
    (hz : Γ ⊢[PRAAx] frameCount p t d (succ k) T (companionMatrix p d H) ≐ zero) :
    Γ ⊢[PRAAx] le (homCount p t d T (companionMatrix p d H)) (pw (pw p d) k) := by
  have e := (companion_frame_succ _ _ _ h).eqSymm.eqTrans hz
  exact Common.mul_cancel_eq (Common.pos_of_one_le hc) (e.eqTrans (IPRA.mul_zero _).eqSymm)

theorem homCount_dimension (t T : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) (homDimension p t d T H) := by
  have a := frameRank_spec t T (companionMatrix p d H) (base h) h.andE₂.andE₁
  exact le_antisymm (companion_frame_upper h a.andE₁ a.andE₂) (companion_frame_lower h a.andE₁)

theorem frames_dimension (t k T : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] frameCount p t d k T (companionMatrix p d H) ≐ frames (pw p d) (homDimension p t d T H) k :=
  companion_frame_count _ h (homCount_dimension _ _ h)

#print axioms homDimension_bound
#print axioms homCount_dimension
#print axioms frames_dimension

end LeanProofs.IPRA.Algebra.FiniteFields
