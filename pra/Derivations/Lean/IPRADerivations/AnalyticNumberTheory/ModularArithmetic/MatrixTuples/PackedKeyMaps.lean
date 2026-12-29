import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeySelection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMatchedFibers

/-! # Two maps on one table of high precision matrix codes

The same parameter carries the cell code j, the frame z, the list
and its data, and the argument w of the input weight. Neither map
inspects j, the list or w. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def keyCount (p a m h : PTm n) := size (pw p (signatureDepth a m h)) m m

def keyMatrix (p a m h i : PTm n) := rationalLift (pw p (signatureDepth a m h)) m m i

def keyArgs (p a m h z j L x w : PTm n) :=
  pairT (pairT (pairT p a) (pairT m h)) (pairT (pairT z j) (listedArgs L x w))

ipra_subst keyCount [subst_size,subst_ap2,subst_signatureDepth]
ipra_subst keyMatrix [subst_rationalLift,subst_ap2,subst_signatureDepth]
ipra_subst keyArgs [subst_pairT,subst_listedArgs]

theorem keyMatrix_integral (a m h i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (keyMatrix p a m h i) m m :=
  integral_rationalLift _ _ _ _ hp

def rawWeight (W : PTm 2) : PTm 2 := inst2 W (var 0) (sndT (sndT (sndT (var 1))))

theorem rawWeight_at (W : PTm 2) (p a m h z j L x w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rawWeight W) i (keyArgs p a m h z j L x w) ≐ inst2 W i w := by
  ipra_eval! [rawWeight,keyArgs,listedArgs,subst_inst2]

def sourceTag : PTm 2 :=
  let left := fstT (var 1)
  let right := sndT (var 1)
  let p := fstT (fstT left)
  let a := sndT (fstT left)
  let m := fstT (sndT left)
  let h := sndT (sndT left)
  let z := fstT (fstT right)
  pieceSource p a (signatureDepth a m h) m z (keyMatrix p a m h (var 0))

theorem sourceTag_at (p a m h z j L x w i : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceTag i (keyArgs p a m h z j L x w) ≐
      pieceSource p a (signatureDepth a m h) m z (keyMatrix p a m h i) := by
  ipra_eval! [sourceTag,keyArgs,subst_pieceSource,subst_signatureDepth,subst_keyMatrix]

theorem sourceTag_covers (a m h z j L x w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] covers sourceTag (keyCount p a m h) (pairLimit p (signatureDepth a m h) m)
      (keyArgs p a m h z j L x w) := by
  unfold covers
  ipra_enter [_hi] with [hp] using [Fermat.subst_prime,subst_inst2,subst_keyArgs,subst_keyCount,
    subst_pairLimit,subst_signatureDepth]
  ipra_rw [sourceTag_at]
  exact forwardKey_lt _ _ _ _ _ hp

def targetTag : PTm 2 :=
  let left := fstT (var 1)
  let right := sndT (var 1)
  let p := fstT (fstT left)
  let a := sndT (fstT left)
  let m := fstT (sndT left)
  let h := sndT (sndT left)
  let z := fstT (fstT right)
  pieceTarget p a (signatureDepth a m h) m z (keyMatrix p a m h (var 0))

theorem targetTag_at (p a m h z j L x w i : PTm n) :
    Γ ⊢[PRAAx] inst2 targetTag i (keyArgs p a m h z j L x w) ≐
      pieceTarget p a (signatureDepth a m h) m z (keyMatrix p a m h i) := by
  ipra_eval! [targetTag,keyArgs,subst_pieceTarget,subst_signatureDepth,subst_keyMatrix]

theorem targetTag_covers (a m h z j L x w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] covers targetTag (keyCount p a m h) (pairLimit p (signatureDepth a m h) m)
      (keyArgs p a m h z j L x w) := by
  unfold covers
  ipra_enter [_hi] with [hp] using [Fermat.subst_prime,subst_inst2,subst_keyArgs,subst_keyCount,
    subst_pairLimit,subst_signatureDepth]
  ipra_rw [targetTag_at]
  exact reverseKey_lt _ _ _ _ _ hp

#print axioms keyMatrix_integral
#print axioms rawWeight_at
#print axioms sourceTag_at
#print axioms sourceTag_covers
#print axioms targetTag_at
#print axioms targetTag_covers

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
