import IPRADerivations.Algebra.FiniteFields.Words.CompanionFrameCompletion
import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangleRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameLeading

/-! # Leading tests for extension-field coset representatives

Use the completed frame of each listed image. Both orientations use
the same dual companion convention. The target acts on the field
transpose, taken before expansion in prime coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open FrameImages (representative subst_representative completion subst_completion
  leadingBit subst_leadingBit representative_leading killTest killData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H r s k A δ i : PTm n}

def fieldCosetBasis (p f H s k i : PTm n) :=
  let T := dualBlocks p f H s
  let B := companionMatrix p f H
  completion p f k s T B (representative p (f*s) f k T B i)

def fieldCosetTest (p f H r s k A δ i : PTm n) :=
  leadingBit p (f*r) f k s δ
    (mul p (f*r) (f*s) (f*s) (fieldRectangle p f H r s A) (fieldCosetBasis p f H s k i))

ipra_subst fieldCosetBasis [subst_completion,subst_representative,subst_dualBlocks,subst_companionMatrix]
ipra_subst fieldCosetTest [subst_leadingBit,subst_mul,subst_fieldRectangle,subst_fieldCosetBasis]

theorem field_coset_test (h : Γ ⊢[PRAAx] valid p f H)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] fieldCosetTest p f H r s k A δ i ≐ eqb δ zero * inst2 killTest i
      (killData p (f*r) (f*s) f k (fieldRectangle p f H r s A) (dualBlocks p f H s) (companionMatrix p f H)) :=
  representative_leading (base h) (fieldRectangle_lt r s A h)
    (.impI (minimal.wk.impE (zero_of_fieldRectangle h.wk ha.wk .hyp0))) (dual_representative_completion h hi)

theorem field_transpose_coset_test (h : Γ ⊢[PRAAx] valid p f H)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*r) f k (dualBlocks p f H r) (companionMatrix p f H))) :
    let C := transpose (pw p f) r s A
    Γ ⊢[PRAAx] fieldCosetTest p f H s r k C δ i ≐ eqb δ zero * inst2 killTest i
      (killData p (f*s) (f*r) f k (fieldRectangle p f H s r C) (dualBlocks p f H r) (companionMatrix p f H)) :=
  field_coset_test h (transpose_lt r s A (pw_one_le (pos h) f))
    (.impI (minimal.wk.impE (zero_of_transpose (pw_one_le (pos h.wk) f) ha.wk .hyp0))) hi

theorem field_coset_integral (r A : PTm n) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] fieldCosetTest p f H r s k A zero i ≐ inst2 killTest i
      (killData p (f*r) (f*s) f k (fieldRectangle p f H r s A) (dualBlocks p f H s) (companionMatrix p f H)) :=
  (representative_leading (δ := zero) (base h) (fieldRectangle_lt r s A h)
    (.impI (.eqRefl _)) (dual_representative_completion h hi)).eqTrans
      ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (IPRA.one_mul _))

theorem field_coset_exterior (h : Γ ⊢[PRAAx] valid p f H)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s)) (nz : Γ ⊢[PRAAx] neg (A ≐ zero))
    (hd : Γ ⊢[PRAAx] neg (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H))) :
    Γ ⊢[PRAAx] fieldCosetTest p f H r s k A δ i ≐ zero :=
  (field_coset_test (δ := δ) h ha (.impI (.botE _ (nz.wk.impE .hyp0))) hi).eqTrans
    (mul_eq_zero_of_left (eqb_of_ne hd))

#print axioms field_coset_test
#print axioms field_transpose_coset_test
#print axioms field_coset_integral
#print axioms field_coset_exterior

end LeanProofs.IPRA.Algebra.FiniteFields
