import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianIndicatorDistance
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeArray

/-! # Character mean and local support

The local predicate uses only the original data at each prime.
The character mean is formed after simultaneous lifting. Its error
is measured from one on support and from zero off support. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (norm_square)
open LeanProofs.IPRA.Analysis
open FiniteFourier (fractionMean)
open GaussianRationalMetric (indicatorDistance indicator_distance)
open GaussianCoefficientNameBounds (unit)
open LeanProofs.IPRA.ZB (blockAction blockArgs)
open ModularArithmetic.PrimePowerCRT (patchMatrix patched)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeEstimate (U V g : ZB) (L W T P H M b y t : PTm n) (π : QT n) :=
  let D := M*M
  let K := P*(H*D)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let N := L*phi P
  let r := blockAction (patchMatrix U) (patched g)
  let s := blockAction (patchMatrix V) (patched g)
  let x := blockArgs (phi P) W (pairT K b) (pairT K y)
  let w := fractionMean (mixedRe r s) (mixedIm r s) η D (P*H) N (arrayArgs T P (H*D) x) t
  indicatorDistance (primeSupport U V g L W T P K b y η) w one (pw D N * unit t)

theorem prime_estimate (U V g : ZB) (L W T P H M l b y t : PTm n)
    (π : QT n) (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] primeEstimate U V g L W T P H M b y t π := by
  have h := assembled_mean U V g L W T P H M l b y t π hh data
  have a := prime_support U V g L W T P (M*M) l (P*(H*(M*M))) b y _ data.conductor
    (norm_square _ _ _ _ data.norm_eq) data.coprime data.annihilator
  exact indicator_distance _ _ _ _ _ (Common.eqb_le_one _ _)
    (h.andE₁.iffTrans a) h.andE₂.andE₂.andE₁

#print axioms prime_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
