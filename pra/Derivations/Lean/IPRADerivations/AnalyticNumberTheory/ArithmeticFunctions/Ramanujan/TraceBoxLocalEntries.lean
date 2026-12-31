import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocalMultiplier
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeEntries

/-! # Character mean with local multiplier tests

Replace each prime test by its local multiplier form, first over all
rows at that prime and then over all primes in the support condition.
The equivalence transports both branches of the indicator estimate
without changing the character mean or its error bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ)
open LeanProofs.IPRA.Analysis
open FiniteFourier (fractionMean)
open GaussianRationalMetric (indicatorDistance)
open GaussianCoefficientNameBounds (unit)
open ModularArithmetic.PrimePowerCRT (patchMatrix)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localRows (f g : ZB) (L T P p K x : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    localSlot f g (Syn.shift T) (Syn.shift P) (Syn.shift p) (Syn.shift K)
      (pairT (var 0) (Syn.shift x)) (liftQ η))

theorem local_rows (f g : ZB) (L T P l p K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (localRows f g L T P p K x η) (primeRows f g L T P p K x η) := by
  unfold localRows primeRows
  refine .iffAll (.iffImp (.iffRefl _) ?_)
  refine local_slot f g (Syn.shift T) (Syn.shift P) (Syn.shift l) (Syn.shift p)
    (Syn.shift K) _ (liftQ η) (Order.shift_one_le hp) (Fermat.prime_shift hr) ?_
  simpa only [Syn.shift,pw,subst_ap2] using Gcd.shift_dvd ht

def localEntries (f g : ZB) (L T P K x : PTm n) (η : QT n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    localRows f g (Syn.shift L) (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift K)
      (pairT (var 0) (Syn.shift x)) (liftQ η))

theorem local_entries (f g : ZB) (L T P l K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (localEntries f g L T P K x η) (entrySupport f g L T P K x η) := by
  unfold localEntries entrySupport
  refine .iffAll (.iffImp (.iffRefl _) (.iffImpUnder ?_))
  refine local_rows f g _ (Syn.shift T) (Syn.shift P) (Syn.shift l) (var 0) (Syn.shift K)
    _ (liftQ η) (Order.shift_one_le hp).wk Prf.hyp0 (Prf.wk ?_)
  simpa only [Syn.shift,pw,subst_ap2] using Gcd.shift_dvd ht

def localEstimate (f g : ZB) (L T P H M x t : PTm n) (π : QT n) :=
  let D := M*M
  let K := P*(H*D)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let N := L*phi P
  let r := patchMatrix f
  let s := patchMatrix g
  let w := fractionMean (mixedRe r s) (mixedIm r s) η D (P*H) N (arrayArgs T P (H*D) (pairT K x)) t
  indicatorDistance (localEntries f g L T P K x η) w one (pw D N * unit t)

theorem local_estimate (f g : ZB) (L T P H M l x t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] localEstimate f g L T P H M x t π := by
  have d := local_entries f g L T P l (P*(H*(M*M))) x (QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π)
    data.conductor data.annihilator
  refine Prf.iffMpr ?_ (entry_estimate f g L T P H M l x t π hh data)
  exact .iffOr (.iffAnd d (.iffRefl _)) (.iffAnd (.iffImp d (.iffRefl _)) (.iffRefl _))

#print axioms local_rows
#print axioms local_entries
#print axioms local_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
