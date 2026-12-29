import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedChart
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalPrecision

/-! # Invertible partners above a selected residue

The chart test certifies invertibility in scaled coordinates.
The common index transfers this test to the original coordinates.
Both codes are therefore invertible at the signature precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2}
  {p a m h i r L x j U X Y : PTm n}

theorem keyMatrix_basis (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (test : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m (keyMatrix p a m h X)) ≐ one) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X) := by
  have hk := signatureDepth_pos (Γ := Γ) a m h
  have red := localPack_mod_prime hp hk (keyMatrix_integral a m h X hp)
  have code := localPack_rationalLift_self hp hx
  have eq := (changeBase_eq _ _ _ _ code).eqSymm.eqTrans red
  exact basisChange_lift hp.andE₁ hk hx eq
    (.andI (localPack_one_lt m m (keyMatrix p a m h X) hp) (frameInverse_spec test))

theorem chartHit.matchedUnits (hp : Γ ⊢[PRAAx] prime p)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h)) (hy : Γ ⊢[PRAAx] lt Y (keyCount p a m h))
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m (keyMatrix p a m h X) ≐ j)
    (eq : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceSource p a k m (fstT r) (keyMatrix p a m h X) ≐
        pieceTarget p a k m (fstT r) (keyMatrix p a m h Y)) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X) ⋏
      basisChange q m Y (frameInverse q m m Y) := by
  have ix := keyMatrix_integral a m h X hp
  have iy := keyMatrix_integral a m h Y hp
  have unit := chartHit.localUnit hp hit ix code
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have depth := le_trans (add_le_add_left a (pieceDepth_pos (Γ := Γ) a)) (signatureDepth_piece a m h)
  have link := frameKeys_unit hp c.andE₂.andE₂.andE₂.andE₁.andE₁ ix iy depth eq
  exact .andI (keyMatrix_basis hp hx unit) (keyMatrix_basis hp hy (link.eqSymm.eqTrans unit))

#print axioms keyMatrix_basis
#print axioms chartHit.matchedUnits

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
