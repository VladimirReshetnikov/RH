import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchedUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceTranslation

/-! # Every code in either identity fibre is a unit

At the identity the two indices agree. The unit test therefore
propagates from the identity to every member of the opposite fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1430000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalSlicedFrame (frameScale_integral frameScale_clear_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j X h : PTm n}

theorem keyMatrix_unit_test (a m h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (keyMatrix p a m h (unit q m))) ≐ one := by
  intro q
  have hk := signatureDepth_pos (Γ := Γ) a m h
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have red := localPack_mod_prime hp hk (keyMatrix_integral a m h (unit q m) hp)
  have code := localPack_rationalLift_self hp (unit_lt m (le_trans Common.one_le_two hq))
  have e := ipra_chain [← red,changeBase_eq q p m m code,changeBase_unit m hp.andE₁ hq]
  ipra_rw [e] using [subst_frameTest]
  have u := basisChange_unit m hp.andE₁
  exact frameTest_of u.andE₁ u.andE₂.andE₂

theorem pieceClass.sameUnitIndex (h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    let k := signatureDepth a m h
    let I := unit (pw p k) m
    Γ ⊢[PRAAx] pieceSource p a k m z (keyMatrix p a m h I) ≐
      pieceTarget p a k m z (keyMatrix p a m h I) := by
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have hk := signatureDepth_pos (Γ := Γ) a m h
  have ip := frameScale_integral a hp f
  have ir := frameScale_clear_integral a hp f
  exact (forwardKey_unit hp hk ip ir).eqTrans (reverseKey_unit hp hk ip ir).eqSymm

theorem pieceClass.sourceUnit (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (eq : let k := signatureDepth a m h
      let I := unit (pw p k) m
      Γ ⊢[PRAAx] pieceSource p a k m z (keyMatrix p a m h X) ≐
        pieceTarget p a k m z (keyMatrix p a m h I)) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X) := by
  dsimp only at eq
  have depth := le_trans (add_le_add_left a (pieceDepth_pos (Γ := Γ) a)) (signatureDepth_piece a m h)
  have link := frameKeys_unit hp c.andE₂.andE₂.andE₂.andE₁.andE₁
    (keyMatrix_integral a m h _ hp) (keyMatrix_integral a m h _ hp) depth eq
  exact keyMatrix_basis hp hx (link.eqTrans (keyMatrix_unit_test a m h hp))

theorem pieceClass.targetUnit (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (eq : let k := signatureDepth a m h
      let I := unit (pw p k) m
      Γ ⊢[PRAAx] pieceSource p a k m z (keyMatrix p a m h I) ≐
        pieceTarget p a k m z (keyMatrix p a m h X)) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X) := by
  dsimp only at eq
  have depth := le_trans (add_le_add_left a (pieceDepth_pos (Γ := Γ) a)) (signatureDepth_piece a m h)
  have link := frameKeys_unit hp c.andE₂.andE₂.andE₂.andE₁.andE₁
    (keyMatrix_integral a m h _ hp) (keyMatrix_integral a m h _ hp) depth eq
  exact keyMatrix_basis hp hx (link.eqSymm.eqTrans (keyMatrix_unit_test a m h hp))

#print axioms keyMatrix_unit_test
#print axioms pieceClass.sameUnitIndex
#print axioms pieceClass.sourceUnit
#print axioms pieceClass.targetUnit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
