import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocalMean
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeBranches
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Support of an array with separate representatives at each prime

The input vector and the two matrices may all depend on the prime.
Each prime uses the same conductor and its own testing modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ)
open LeanProofs.IPRA.ZB (blockAction blockArgs)
open ModularArithmetic.PrimePowerCRT (primePart subst_primePart)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeRows (f g : ZB) (L T P p K x : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    primeSlot f g (Syn.shift T) (Syn.shift P) (Syn.shift p) (Syn.shift K)
      (pairT (var 0) (Syn.shift x)) (liftQ η))

theorem prime_rows (f g : ZB) (L T P D l p K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (rowTests f g L T P (primePart p K) x η)
      (primeRows f g L T P p K x η) := by
  unfold rowTests primeRows
  refine .iffAll (.iffImp (.iffRefl _) ?_)
  simp only [Syn.shift,subst_primePart]
  refine prime_slot f g (Syn.shift T) (Syn.shift P) (Syn.shift D) (Syn.shift l)
    (Syn.shift p) (Syn.shift K) _ (liftQ η) (Order.shift_one_le hp) (Fermat.prime_shift hr)
    ?_ (Gcd.shift_coprime hc) ?_
  · simpa [Fm.shift,Syn.shift,liftQ,liftZ,LeanProofs.IPRA.Algebra.HermitianForms.norm] using hn.shift
  · simpa [Fm.shift,Syn.shift,dvd,rem,pw] using ht.shift

def primeSupport (U V g : ZB) (L W T P K b y : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    primeRows (blockAction U g) (blockAction V g) (Syn.shift L) (Syn.shift T) (Syn.shift P)
      (var 0) (Syn.shift K) (blockArgs (phi (Syn.shift P)) (Syn.shift W)
        (pairT (var 0) (Syn.shift b)) (pairT (var 0) (Syn.shift y))) (liftQ η))

theorem prime_support (U V g : ZB) (L W T P D l K b y : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (localTests U V g L W T P K b y η)
      (primeSupport U V g L W T P K b y η) := by
  unfold localTests primeSupport
  refine .iffAll (.iffImp (.iffRefl _) (.iffImpUnder ?_))
  refine prime_rows _ _ _ (Syn.shift T) (Syn.shift P) (Syn.shift D) (Syn.shift l)
    (var 0) (Syn.shift K) _ (liftQ η) (Order.shift_one_le hp).wk Prf.hyp0
    (Prf.wk ?_) (Gcd.shift_coprime hc).wk (Prf.wk ?_)
  · simpa [Fm.shift,Syn.shift,liftQ,liftZ,LeanProofs.IPRA.Algebra.HermitianForms.norm] using hn.shift
  · simpa [Fm.shift,Syn.shift,dvd,rem,pw] using ht.shift

#print axioms prime_rows
#print axioms prime_support

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
