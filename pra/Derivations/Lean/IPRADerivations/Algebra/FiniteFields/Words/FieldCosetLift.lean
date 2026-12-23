import IPRADerivations.Algebra.FiniteFields.Words.FieldCosetDecode
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisLift

/-! # Lifting both matrices of a decoded coset basis

Every bounded coordinate lift of the decoded basis has an inverse
reducing to the decoded inverse. Whenever the lift respects an action
at the larger modulus, so does that inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H a s k i U T : PTm n}

theorem coset_lift_basis (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (hu : Γ ⊢[PRAAx] lt U (size (pw p a) (f*s) (f*s)))
    (e : Γ ⊢[PRAAx] changeBase (pw p a) p (f*s) (f*s) U ≐
      fieldRectangle p f H s s (cosetBasisWord p f H s k i)) :
    let Q := pw p a
    let V := frameInverse Q (f*s) (f*s) U
    Γ ⊢[PRAAx] basisChange Q (f*s) U V ⋏
      changeBase Q p (f*s) (f*s) V ≐ fieldRectangle p f H s s (cosetInverseWord p f H s k i) := by
  have hp := base h
  have b := coset_words_basis h hi
  have u := basisChange_lift hp ha hu e b
  exact .andI u (changeBase_inverse hp (le_trans hp (le_base_pw ha)) (Common.dvd_pw p ha) u e b)

theorem coset_lift_intertwines (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (hu : Γ ⊢[PRAAx] lt U (size (pw p a) (f*s) (f*s)))
    (e : Γ ⊢[PRAAx] changeBase (pw p a) p (f*s) (f*s) U ≐
      fieldRectangle p f H s s (cosetBasisWord p f H s k i))
    (ht : Γ ⊢[PRAAx] lt T (size (pw p a) (f*s) (f*s)))
    (comm : Γ ⊢[PRAAx] mul (pw p a) (f*s) (f*s) (f*s) T U ≐ mul (pw p a) (f*s) (f*s) (f*s) U T) :
    let Q := pw p a
    let V := frameInverse Q (f*s) (f*s) U
    Γ ⊢[PRAAx] mul Q (f*s) (f*s) (f*s) T V ≐ mul Q (f*s) (f*s) (f*s) V T :=
  inverse_intertwines (le_trans (base h) (le_base_pw ha)) ht (coset_lift_basis h ha hi hu e).andE₁ comm

theorem coset_lift_section (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    let Q := pw p a
    let U := changeBase p Q (f*s) (f*s) (fieldRectangle p f H s s (cosetBasisWord p f H s k i))
    let V := frameInverse Q (f*s) (f*s) U
    Γ ⊢[PRAAx] basisChange Q (f*s) U V ⋏
      changeBase Q p (f*s) (f*s) V ≐ fieldRectangle p f H s s (cosetInverseWord p f H s k i) :=
  coset_lift_basis h ha hi (changeBase_lt _ _ _ _ (pw_one_le (pos h) a))
    (changeBase_section (pos h) (le_base_pw ha) (coset_words_basis h hi).andE₁)

#print axioms coset_lift_basis
#print axioms coset_lift_intertwines
#print axioms coset_lift_section

end LeanProofs.IPRA.Algebra.FiniteFields
