import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLocalMultiplier
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeBranches

/-! # The local multiplier in a trace slot

At a conductor prime test the reconstructed coordinates after
applying the formal derivative on one branch. At all other primes
retain the original level condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative (multiplierZero multiplier_zero)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open FactorVector (prime_dvd_pw)
open QuadraticRootLift (root)
open Primes (prime)
open Valuation (val)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localSlot (f g : ZB) (T P p K x : PTm n) (η : QT n) :=
  let Q := primePart p K
  (dvd p P ⟶ multiplierZero f g P (root T (val p K)) (val p K) Q x) ⋏
  (neg (dvd p P) ⟶ levelAt f g (phi P) T Q x η.re η.im)

theorem local_slot (f g : ZB) (T P l p K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (localSlot f g T P p K x η) (primeSlot f g T P p K x η) := by
  unfold localSlot primeSlot
  refine .iffAnd (.iffImpUnder ?_) (.iffRefl _)
  have div : dvd p P :: Γ ⊢[PRAAx] dvd p P := Prf.hyp0
  have h := prime_dvd_pw hr.wk (dvd_trans_all div ht.wk)
  have d := Common.pw_dvd_of_dvd (val p K) h
  exact multiplier_zero f g P _ (val p K) _ x hp.wk (part_positive p K hr).wk
    (QuadraticRootLift.lift T _ _ d).andE₂

#print axioms local_slot

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
