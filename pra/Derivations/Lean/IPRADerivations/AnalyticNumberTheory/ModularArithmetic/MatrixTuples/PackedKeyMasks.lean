import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedListedBit

/-! # Matching the cell and listed signature tests

For a fixed piece, crossing between the two maps preserves the
product of the cell and signature tests. Each map runs on the
same complete list of matrix codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 26600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit)
open RationalFiberSum (matchingMasks matchingMaskRow)
open RationalMatrixAlgebra (isEq subst_isEq isEq_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j : PTm n}

def sourceMask (G : PTm 2) : PTm 2 :=
  let left := fstT (var 1)
  let right := sndT (var 1)
  let p := fstT (fstT left)
  let a := sndT (fstT left)
  let m := fstT (sndT left)
  let h := sndT (sndT left)
  let j := sndT (fstT right)
  let L := fstT (fstT (sndT right))
  let x := sndT (fstT (sndT right))
  let X := keyMatrix p a m h (var 0)
  band (isEq (localPack p (a+pieceDepth a) m m X) j) (listedBit G p a m h L x X)

theorem sourceMask_at (G : PTm 2) (p a m h z j L x w i : PTm n) :
    let X := keyMatrix p a m h i
    Γ ⊢[PRAAx] inst2 (sourceMask G) i (keyArgs p a m h z j L x w) ≐
      band (isEq (localPack p (a+pieceDepth a) m m X) j) (listedBit G p a m h L x X) := by
  dsimp only
  ipra_eval! [sourceMask,keyArgs,listedArgs,band,subst_isEq,subst_localPack,subst_pieceDepth,
    subst_listedBit,subst_keyMatrix]

theorem sourceMask_cases (G : PTm 2) (p a m h z j L x w i : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (sourceMask G) i (keyArgs p a m h z j L x w)) := by
  unfold Bit
  ipra_rw [sourceMask_at]
  exact band_bit (isEq_cases _ _) (listedBit_cases G _ _ _ _ _ _ _)

def targetMask (G : PTm 2) : PTm 2 :=
  let left := fstT (var 1)
  let right := sndT (var 1)
  let p := fstT (fstT left)
  let a := sndT (fstT left)
  let m := fstT (sndT left)
  let h := sndT (sndT left)
  let z := fstT (fstT right)
  let j := sndT (fstT right)
  let L := fstT (fstT (sndT right))
  let x := sndT (fstT (sndT right))
  let X := keyMatrix p a m h (var 0)
  band (cellSelection p a m z j X) (listedBit G p a m h L x X)

theorem targetMask_at (G : PTm 2) (p a m h z j L x w i : PTm n) :
    let X := keyMatrix p a m h i
    Γ ⊢[PRAAx] inst2 (targetMask G) i (keyArgs p a m h z j L x w) ≐
      band (cellSelection p a m z j X) (listedBit G p a m h L x X) := by
  dsimp only
  ipra_eval! [targetMask,keyArgs,listedArgs,band,subst_cellSelection,
    subst_listedBit,subst_keyMatrix]

theorem targetMask_cases (G : PTm 2) (p a m h z j L x w i : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (targetMask G) i (keyArgs p a m h z j L x w)) := by
  unfold Bit
  ipra_rw [targetMask_at]
  exact band_bit (cellSelection_cases _ _ _ _ _ _) (listedBit_cases G _ _ _ _ _ _ _)

theorem pieceClass.masks_agree (G : PTm 2) (h L x w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    let N := keyCount p a m h
    let r := keyArgs p a m h z j L x w
    Γ ⊢[PRAAx] matchingMasks sourceTag (sourceMask G) targetTag (targetMask G) N r N r := by
  dsimp only
  unfold matchingMasks matchingMaskRow
  ipra_enter [_hi,_hj,hit] with [hp,c] using [Fermat.subst_prime,subst_pieceClass,
    subst_keyCount,subst_keyArgs,subst_inst2]
  ipra_scope [i,t] _ _ shifting [a,m,h,L,x]
  have ix := keyMatrix_integral a' m' h' i hp
  have iy := keyMatrix_integral a' m' h' t hp
  ipra_rw [sourceTag_at,targetTag_at] at hit
  ipra_rw [sourceMask_at,targetMask_at]
  exact congrMul (pieceClass.cellSelection_eq hp c ix iy (signatureDepth_recovery a' m' h') hit).eqSymm
    (pieceClass.listedBit_eq G L' x' hp c ix iy hit)

#print axioms sourceMask_at
#print axioms sourceMask_cases
#print axioms targetMask_at
#print axioms targetMask_cases
#print axioms pieceClass.masks_agree

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
