import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocalEntries
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPolynomialFrames

/-! # Support of a polynomial operator in local coordinates

The trace average and every input denominator bound now use
the same test on the reconstructed local coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale recovered liftQ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame (operator operatorArgs)
open LeanProofs.IPRA.QBody (blocks blockArgs)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localInput (F W : QBody) (L N T P C d E M j t z y : PTm n) (π : QT n) :=
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let Y := blocks F W
  let x := blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) N j z y
  localEntries Y.re Y.im L T P (P*(C*d*(M*M))) x η ⟶
    recovered (-ZT.ofNat T) (ZT.ofNat one) η (scale (ZT.ofNat E) (W.cell t j y)) d (M*M)

theorem local_input (F W : QBody) (L N T P C d E M l j t z y : PTm n) (π : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (localInput F W L N T P C d E M j t z y π)
      (inputBound F W L N T P C d E M j t z y π) :=
  .iffImp (local_entries _ _ L T P l _ _ _ hp ht) (.iffRefl _)

def localBounds (A B W : QBody) (T P U V C d E M x r y : PTm n) (π : QT n) :=
  let z := operatorArgs T P U V x
  Fm.all (lt (var 0) (Syn.shift (U*V*phi P)) ⟶
    localInput (operator A B) W (Syn.shift (U*V)) (Syn.shift (U*V*phi P)) (Syn.shift T)
      (Syn.shift P) (Syn.shift C) (Syn.shift d) (Syn.shift E) (Syn.shift M) (Syn.shift r)
      (var 0) (Syn.shift z) (Syn.shift y) (liftQ π))

theorem local_bounds (A B W : QBody) (T P U V C d E M l x r y : PTm n) (π : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (localBounds A B W T P U V C d E M x r y π)
      (allBounds A B W T P U V C d E M x r y π) := by
  unfold localBounds allBounds
  refine .iffAll (.iffImp (.iffRefl _) (local_input _ _ _ _ _ _ _ _ _ _ (Syn.shift l) _ _ _ _ _
    (Order.shift_one_le hp) ?_))
  simpa only [Syn.shift,pw,subst_ap2] using Gcd.shift_dvd ht

def localOperatorEstimate (F W : QBody) (L N T P H M j z y r : PTm n) (π : QT n) :=
  let Y := blocks F W
  localEstimate Y.re Y.im L T P H M (blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) N j z y) r π

theorem local_operator_estimate (F W : QBody) (L N T P H M l j z y r : PTm n) (π : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] localOperatorEstimate F W L N T P H M j z y r π :=
  local_estimate _ _ L T P H M l _ r π hh data

#print axioms local_input
#print axioms local_bounds
#print axioms local_operator_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
