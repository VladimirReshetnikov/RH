import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingSlotSelectors
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormTests

/-! # Projector families at split primes dividing the quadratic norm

The same family works for every integral row on the quadratic factor.
The period of the prime fixes the cyclic labels, and the generator
of the norm fixes the conjugate factor used by the row test. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace inverse)
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open ModularArithmetic.ColumnFrames (projectors)
open ModularArithmetic.Jacobi (normSlots normSlotArgs normSlotRow projectors_at normTests norm_tests norm_test_at)
open OrdinaryTraceExtension (cyclicData)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderAdmissibleConductor (conductor)
open Primes (prime)
open RationalDoubleCoset (slotReads)
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d k j K : PTm n} {π : QT n} {u err : ZT n}

def slotInput (p h d X : PTm n) (π : QT n) (u : ZT n) :=
  let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
  normSlotArgs p h (conductor (num 18480) X) G.T (fullCount (num 18480) X) two
    (movingFactor d X π).bar (RationalIntegerNormalization.normalize u one)

def slotRow (p h d X : PTm n) (π : QT n) (K j : PTm n) :=
  normSlotRow (conductor (num 18480) X) (splitAtLevel p h X) (fullCount (num 18480) X)
    K two (movingFactor d X π).bar j

variable (X : PTm n)
  (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
  (e : Γ ⊢[PRAAx] ZT.eq (HermitianForms.norm (-ZT.ofNat (coefficient d)) (ZT.ofNat one) π)
    (ZT.ofNat k))
  (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
  (level : Γ ⊢[PRAAx] pred p ≐ h*conductor (num 18480) X)
  (div : Γ ⊢[PRAAx] dvd p k) (inv : Γ ⊢[PRAAx] inverse (trace (ZT.ofNat one) π) k u err)

include res e hp hh level div inv

theorem moving_projectors :
    let U := atLevel d X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] projectors normSlots p U.E U.a U.C (two*f) f (slotInput p h d X π u) :=
  projectors_at (mul_comm (fullCount (num 18480) X) two) (moving_selection X hp hh level res)
    div (moving_factor X res e) (moving_trace d X π) inv

theorem moving_slot_tests :
    let U := atLevel d X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] normTests p U.E U.C (two*f) f (slotInput p h d X π u)
      (conductor (num 18480) X) (splitAtLevel p h X) two (movingFactor d X π).bar :=
  norm_tests (mul_comm (fullCount (num 18480) X) two) (moving_selection X hp hh level res)
    div (moving_factor X res e) (moving_trace d X π) inv

theorem moving_slot_rows (ik : Γ ⊢[PRAAx] integralRect p K one two)
    (hj : Γ ⊢[PRAAx] lt j (fullCount (num 18480) X)) :
    let U := atLevel d X
    let f := fullCount (num 18480) X
    Γ ⊢[PRAAx] slotReads normSlots p U.E U.C (two*f) f (slotInput p h d X π u) (slotRow p h d X π K j) j :=
  (norm_test_at (moving_slot_tests X res e hp hh level div inv) hj ik).andE₂

#print axioms moving_slot_tests
#print axioms moving_projectors
#print axioms moving_slot_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
