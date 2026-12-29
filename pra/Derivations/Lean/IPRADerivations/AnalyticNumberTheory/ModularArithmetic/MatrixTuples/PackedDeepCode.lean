import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss

/-! # Standard matrix codes with an extra block of precision

Keep an extra block of digits beyond the piece modulus. Equality of
these codes on integral matrices gives a congruence at that depth
and equality of every shallower reading. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect)
open RationalMatrixValuation (lowerAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m K H t j : PTm n}

def deepDepth (a : PTm n) := a+(a+pieceDepth a)

def deepCode (p a m K : PTm n) := localPack p (deepDepth a) m m K

def deepSize (p a m : PTm n) := size (pw p (deepDepth a)) m m

ipra_subst deepDepth [subst_pieceDepth,subst_ap2]
ipra_subst deepCode [subst_localPack,subst_deepDepth]
ipra_subst deepSize [subst_size,subst_deepDepth,subst_ap2]

theorem deepDepth_pos (a : PTm n) : Γ ⊢[PRAAx] le one (deepDepth a) :=
  le_trans (pieceDepth_pos a) (le_trans (le_add_left _ a) (le_add_left _ a))

theorem deepCode_lt (a m K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (deepCode p a m K) (deepSize p a m) :=
  localPack_lt (deepDepth a) m m K hp

theorem deepCode.modAt (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H) :
    Γ ⊢[PRAAx] RationalMatrixValuation.modAt p (deepDepth a) K H m m :=
  modAt_of_localPack_eq hp ik ih eq

theorem deepCode.atDepth (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H) (leq : Γ ⊢[PRAAx] le t (deepDepth a)) :
    Γ ⊢[PRAAx] localPack p t m m K ≐ localPack p t m m H :=
  localPack_eq_of_modAt hp ik ih (lowerAt leq (deepCode.modAt hp ik ih eq))

theorem deepCode_lift (a m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] lt j (deepSize p a m)) :
    Γ ⊢[PRAAx] deepCode p a m (rationalLift (pw p (deepDepth a)) m m j) ≐ j :=
  localPack_rationalLift_self (k := deepDepth a) (m := m) (t := m) hp hj

#print axioms deepDepth_pos
#print axioms deepCode_lt
#print axioms deepCode.modAt
#print axioms deepCode.atDepth
#print axioms deepCode_lift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
