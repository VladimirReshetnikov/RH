import IPRADerivations.Algebra.FiniteFields.Words.FieldCosetTest
import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangleTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameAdjustment

/-! # Changing the input coordinates of a completed companion frame

The completion L intertwines ordinary companion blocks with dual ones.
Right multiplication by the block pairing K gives an automorphism LK
of the dual action. Its first k blocks are the original frame with the
same pairing applied to its inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open PackedRectangle
open FrameImages (representative representative_width leadingBit subst_leadingBit leadingBit_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H s k i : PTm n}

def adjustedBasis (p f H s k i : PTm n) :=
  mul p (f*s) (f*s) (f*s) (fieldCosetBasis p f H s k i) (copies p f s (fieldHankel p f H))

def adjustedInverse (p f H s k i : PTm n) :=
  mul p (f*s) (f*s) (f*s) (copies p f s (frameInverse p f f (fieldHankel p f H)))
    (frameInverse p (f*s) (f*s) (fieldCosetBasis p f H s k i))

ipra_subst adjustedBasis [subst_mul,subst_fieldCosetBasis,subst_copies,subst_fieldHankel]
ipra_subst adjustedInverse [subst_mul,subst_copies,subst_frameInverse,subst_fieldHankel,subst_fieldCosetBasis]

theorem adjusted_basis (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] basisChange p (f*s) (adjustedBasis p f H s k i) (adjustedInverse p f H s k i) :=
  basisChange_comp (base h) (fieldHankel_copies s h) (dual_representative_completion h hi).andE₁

theorem adjusted_intertwines (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    let D := dualBlocks p f H s
    let U := adjustedBasis p f H s k i
    Γ ⊢[PRAAx] mul p (f*s) (f*s) (f*s) D U ≐ mul p (f*s) (f*s) (f*s) U D :=
  intertwines_comp (pos h) (dual_representative_completion h hi).andE₂.andE₁
    (fieldHankel_intertwines s h)

theorem adjusted_inverse_intertwines (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    let D := dualBlocks p f H s
    let V := adjustedInverse p f H s k i
    Γ ⊢[PRAAx] mul p (f*s) (f*s) (f*s) D V ≐ mul p (f*s) (f*s) (f*s) V D :=
  inverse_intertwines (base h) (transpose_lt _ _ _ (pos h)) (adjusted_basis h hi) (adjusted_intertwines h hi)

theorem adjusted_prefix (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    let X := representative p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H) i
    let E := headIn p (f*k) (f*monus s k)
    Γ ⊢[PRAAx] mul p (f*s) (f*s) (f*k) (adjustedBasis p f H s k i) E ≐
      mul p (f*s) (f*k) (f*k) X (copies p f k (fieldHankel p f H)) := by
  have hk := representative_width (base h) h.andE₂.andE₁ hi
  exact (mul_copies_headIn _ _ _ (base h) h.andE₂.andE₁ hk).eqTrans
    (mul_eq _ _ _ _ (dual_representative_completion h hi).andE₂.andE₂.andE₂.andE₁ (.eqRefl _))

theorem adjusted_leading (m Y δ : PTm n) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] leadingBit p m f k s δ (mul p m (f*s) (f*s) Y (adjustedBasis p f H s k i)) ≐
      leadingBit p m f k s δ (mul p m (f*s) (f*s) Y (fieldCosetBasis p f H s k i)) := by
  have hk := representative_width (base h) h.andE₂.andE₁ hi
  have a := PackedRectangle.mul_assoc m (f*s) (f*s) (f*s) Y (fieldCosetBasis p f H s k i)
    (copies p f s (fieldHankel p f H)) (pos h)
  unfold adjustedBasis
  ipra_rw [← a] using [subst_leadingBit]
  exact leadingBit_copies δ (base h) h.andE₂.andE₁ hk (fieldHankel_copies s h)
    (fieldHankel_copies k h) (mul_lt _ _ _ _ _ (pos h))

#print axioms adjusted_basis
#print axioms adjusted_intertwines
#print axioms adjusted_inverse_intertwines
#print axioms adjusted_prefix
#print axioms adjusted_leading

end LeanProofs.IPRA.Algebra.FiniteFields
