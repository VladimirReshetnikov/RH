import IPRADerivations.Algebra.FiniteFields.Words.MonicBlockDecode
import IPRADerivations.Algebra.FiniteFields.Words.MonicMatrixLift
import IPRADerivations.Algebra.FiniteFields.Words.FieldCosetLift

/-! # Coset bases over a monic ring at every positive precision

Lift the coefficients of the given basis, then invert at the larger
modulus. Both directions act linearly over the same lifted monic ring.
The leading incidence test on a numerator of minimal depth is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open FrameImages (powerBit killTest killData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H a r s k i c δ A Z : PTm n}

def monicCosetBasis (p f H a s k i : PTm n) :=
  liftRectangle p (pw p a) f H s s (cosetBasisWord p f H s k i)

def monicCosetInverse (p f H a s k i : PTm n) :=
  frameInverse (pw p a) (f*s) (f*s) (monicCosetBasis p f H a s k i)

ipra_subst monicCosetBasis [subst_liftRectangle,subst_cosetBasisWord]
ipra_subst monicCosetInverse [subst_frameInverse,subst_monicCosetBasis]

theorem monic_coset_basis (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    let Q := pw p a
    let U := monicCosetBasis p f H a s k i
    let V := monicCosetInverse p f H a s k i
    Γ ⊢[PRAAx] basisChange Q (f*s) U V ⋏
      changeBase Q p (f*s) (f*s) V ≐ fieldRectangle p f H s s (cosetInverseWord p f H s k i) :=
  coset_lift_basis h ha hi (liftRectangle_lt _ _ _ _ _ _ (pw_one_le (pos h) a))
    (liftRectangle_project _ _ _ _ (base h) h.andE₂.andE₁ (le_base_pw ha) (Common.dvd_pw p ha))

theorem monic_coset_scalars (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (hc : Γ ⊢[PRAAx] lt c (pw (pw p a) f)) :
    let Q := pw p a
    let T := scalarBlocks Q f (residueRelation p Q f H) s c
    let U := monicCosetBasis p f H a s k i
    let V := monicCosetInverse p f H a s k i
    Γ ⊢[PRAAx] (mul Q (f*s) (f*s) (f*s) T U ≐ mul Q (f*s) (f*s) (f*s) U T) ⋏
      (mul Q (f*s) (f*s) (f*s) T V ≐ mul Q (f*s) (f*s) (f*s) V T) := by
  have l := pw_one_le (pos h) a
  have hp := le_trans (base h) (le_base_pw ha)
  have hj := residue_relation_lt p (pw p a) f H l
  have e := fieldRectangle_scalars s s (repackEntries p (pw p a) f s s (cosetBasisWord p f H s k i))
    hp h.andE₂.andE₁ hj hc
  exact .andI e (inverse_intertwines hp (transpose_lt _ _ _ l) (monic_coset_basis h ha hi).andE₁ e)

theorem monic_coset_inverse_word (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    let Q := pw p a
    let V := monicCosetInverse p f H a s k i
    Γ ⊢[PRAAx] fieldRectangle Q f (residueRelation p Q f H) s s (fieldDecode Q f s s V) ≐ V := by
  have hp := le_trans (base h) (le_base_pw ha)
  have hf := h.andE₂.andE₁
  have hj := residue_relation_lt p (pw p a) f H (pw_one_le (pos h) a)
  exact monic_rectangle_decode hp hf hj (monic_coset_basis h ha hi).andE₁.andE₂.andE₁
    (monic_coset_scalars h ha hi (point_lt_of_bounds hp hf hj)).andE₂

theorem monic_coset_powers (h : Γ ⊢[PRAAx] valid p f H) (ha : Γ ⊢[PRAAx] le one a)
    (hA : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (e : Γ ⊢[PRAAx] changeBase (pw p a) p (f*r) (f*s) Z ≐ fieldRectangle p f H r s A) :
    let Q := pw p a
    let U := monicCosetBasis p f H a s k i
    Γ ⊢[PRAAx] powerBit Q p (f*r) f k s δ (mul Q (f*r) (f*s) (f*s) Z U) ≐ eqb δ zero * inst2 killTest i
      (killData p (f*r) (f*s) f k (fieldRectangle p f H r s A) (dualBlocks p f H s) (companionMatrix p f H)) :=
  coset_word_powers h (pw_one_le (pos h) a) (Common.dvd_pw p ha) hA minimal hi e
    (liftRectangle_project _ _ _ _ (base h) h.andE₂.andE₁ (le_base_pw ha) (Common.dvd_pw p ha))

#print axioms monic_coset_basis
#print axioms monic_coset_scalars
#print axioms monic_coset_inverse_word
#print axioms monic_coset_powers

end LeanProofs.IPRA.Algebra.FiniteFields
