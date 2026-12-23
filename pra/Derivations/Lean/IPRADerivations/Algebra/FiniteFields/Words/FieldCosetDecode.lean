import IPRADerivations.Algebra.FiniteFields.Words.FieldCosetAdjustment
import IPRADerivations.Algebra.FiniteFields.Words.FieldCosetPowers
import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangleDecode

/-! # An extension-field basis and inverse for each incidence test

The two decoded field words expand to inverse matrices. Any coordinate
lift of the first expansion gives the same power tests on a numerator of
minimal depth. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open FrameImages (powerBit powerBit_product killTest killData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p f H r s k i A δ Z U : PTm n}

def cosetBasisWord (p f H s k i : PTm n) :=
  fieldDecode p f s s (adjustedBasis p f H s k i)

def cosetInverseWord (p f H s k i : PTm n) :=
  fieldDecode p f s s (adjustedInverse p f H s k i)

ipra_subst cosetBasisWord [subst_fieldDecode,subst_adjustedBasis]
ipra_subst cosetInverseWord [subst_fieldDecode,subst_adjustedInverse]

theorem cosetBasisWord_spec (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] fieldRectangle p f H s s (cosetBasisWord p f H s k i) ≐ adjustedBasis p f H s k i :=
  fieldRectangle_decode h (adjusted_basis h hi).andE₁ (adjusted_intertwines h hi)

theorem cosetInverseWord_spec (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] fieldRectangle p f H s s (cosetInverseWord p f H s k i) ≐ adjustedInverse p f H s k i :=
  fieldRectangle_decode h (adjusted_basis h hi).andE₂.andE₁ (adjusted_inverse_intertwines h hi)

theorem coset_words_basis (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] basisChange p (f*s) (fieldRectangle p f H s s (cosetBasisWord p f H s k i))
      (fieldRectangle p f H s s (cosetInverseWord p f H s k i)) := by
  ipra_rw [cosetBasisWord_spec h hi,cosetInverseWord_spec h hi] using [subst_basisChange]
  exact adjusted_basis h hi

theorem coset_word_powers (h : Γ ⊢[PRAAx] valid p f H)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (a : Γ ⊢[PRAAx] changeBase Q p (f*r) (f*s) Z ≐ fieldRectangle p f H r s A)
    (b : Γ ⊢[PRAAx] changeBase Q p (f*s) (f*s) U ≐ fieldRectangle p f H s s (cosetBasisWord p f H s k i)) :
    Γ ⊢[PRAAx] powerBit Q p (f*r) f k s δ (mul Q (f*r) (f*s) (f*s) Z U) ≐ eqb δ zero * inst2 killTest i
      (killData p (f*r) (f*s) f k (fieldRectangle p f H r s A) (dualBlocks p f H s) (companionMatrix p f H)) :=
  (powerBit_product k (base h) hQ div (fieldRectangle_lt r s A h)
    (.impI (minimal.wk.impE (zero_of_fieldRectangle h.wk ha.wk .hyp0))) (adjusted_basis h hi)
    a (b.eqTrans (cosetBasisWord_spec h hi))).eqTrans
      ((adjusted_leading _ _ _ h hi).eqTrans (field_coset_test h ha minimal hi))

#print axioms cosetBasisWord_spec
#print axioms cosetInverseWord_spec
#print axioms coset_words_basis
#print axioms coset_word_powers

end LeanProofs.IPRA.Algebra.FiniteFields
