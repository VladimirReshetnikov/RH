import IPRADerivations.Algebra.FiniteFields.Words.FieldCosetTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFramePowers

/-! # Residue independence of the power tests

Any two integral coordinate lifts of the input and completed basis
give the same bit at minimal depth. The least-residue section supplies
one explicit choice of lifted basis in prime coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open FrameImages (powerBit subst_powerBit powerBit_product killTest killData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p f H r s k A δ i Z U : PTm n}

theorem field_coset_powers (h : Γ ⊢[PRAAx] valid p f H)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (a : Γ ⊢[PRAAx] changeBase Q p (f*r) (f*s) Z ≐ fieldRectangle p f H r s A)
    (b : Γ ⊢[PRAAx] changeBase Q p (f*s) (f*s) U ≐ fieldCosetBasis p f H s k i) :
    Γ ⊢[PRAAx] powerBit Q p (f*r) f k s δ (mul Q (f*r) (f*s) (f*s) Z U) ≐
      fieldCosetTest p f H r s k A δ i :=
  powerBit_product k (base h) hQ div (fieldRectangle_lt r s A h)
    (.impI (minimal.wk.impE (zero_of_fieldRectangle h.wk ha.wk .hyp0)))
    (dual_representative_completion h hi).andE₁ a b

def fieldPowerTest (Q p f H r s k δ Z i : PTm n) :=
  let U := changeBase p Q (f*s) (f*s) (fieldCosetBasis p f H s k i)
  powerBit Q p (f*r) f k s δ (mul Q (f*r) (f*s) (f*s) Z U)

ipra_subst fieldPowerTest [subst_powerBit,subst_mul,subst_changeBase,subst_fieldCosetBasis]

theorem field_power_test (h : Γ ⊢[PRAAx] valid p f H)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*s) f k (dualBlocks p f H s) (companionMatrix p f H)))
    (a : Γ ⊢[PRAAx] changeBase Q p (f*r) (f*s) Z ≐ fieldRectangle p f H r s A) :
    Γ ⊢[PRAAx] fieldPowerTest Q p f H r s k δ Z i ≐ eqb δ zero * inst2 killTest i
      (killData p (f*r) (f*s) f k (fieldRectangle p f H r s A) (dualBlocks p f H s) (companionMatrix p f H)) :=
  (field_coset_powers h hQ div ha minimal hi a
    (changeBase_section (pos h) (dvd_le_of_pos div (Common.pos_of_one_le hQ))
      (dual_representative_completion h hi).andE₁.andE₁)).eqTrans (field_coset_test h ha minimal hi)

theorem field_transpose_power_test (h : Γ ⊢[PRAAx] valid p f H)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (minimal : Γ ⊢[PRAAx] (A ≐ zero) ⟶ (δ ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (f*r) f k (dualBlocks p f H r) (companionMatrix p f H)))
    (a : Γ ⊢[PRAAx] changeBase Q p (f*s) (f*r) Z ≐
      fieldRectangle p f H s r (transpose (pw p f) r s A)) :
    let C := transpose (pw p f) r s A
    Γ ⊢[PRAAx] fieldPowerTest Q p f H s r k δ Z i ≐ eqb δ zero * inst2 killTest i
      (killData p (f*s) (f*r) f k (fieldRectangle p f H s r C) (dualBlocks p f H r) (companionMatrix p f H)) :=
  field_power_test h hQ div (transpose_lt r s A (pw_one_le (pos h) f))
    (.impI (minimal.wk.impE (zero_of_transpose (pw_one_le (pos h.wk) f) ha.wk .hyp0))) hi a

#print axioms field_coset_powers
#print axioms field_power_test
#print axioms field_transpose_power_test

end LeanProofs.IPRA.Algebra.FiniteFields
