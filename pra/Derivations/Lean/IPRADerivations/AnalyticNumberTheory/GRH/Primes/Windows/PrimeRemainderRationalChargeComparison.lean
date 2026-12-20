import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalHarmonicCharge

/-! Apply geometric moment bounds to harmonic slopes on the rational mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGeometricMoments (inverseMass inverse_mass_bound linear_terminal_error linearSum)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open PrimeRemainderRationalHarmonicCharge (harmonic_infinite_against_inverse)
open PrimeRemainderZerothChargeBounds (harmonic_slope_payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replacing the literal linear sum by its infinite geometric value
preserves the fixed normalization and pays the actual harmonic size. -/
theorem harmonic_terminal_error (a S U V N r M L : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) (hN : Γ ⊢[PRAAx] le (S*r) N) :
    let A := pw a (num 3)
    let z := radiusPoint U V
    let H := radiusPoint (harmonicSlope a S M L) (fact L)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (qmul H (linearSum z N)))
      (qmul (inverseMass A S U V) (qmul H (qmul z (radiusPoint V (monus V U)))))
      (A*(A*(succ S+N))) (S*unit r) := by
  intro A z H
  exact linear_terminal_error A S U V N r H A hS hV huv gap hN
    (harmonic_slope_payment a S M L hS hM hL).andE₁

/-- The original infinite harmonic charge after the fixed model
normalization is the square of the same physical inverse rate up to the coarse error. -/
theorem harmonic_infinite_error (a S U V M L E R : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U))
    (near : Γ ⊢[PRAAx] distanceBounded (inverseMass (pw a (num 3)) S U V) R E S)
    (hR : Γ ⊢[PRAAx] bounded R (pw a (num 3)) one) :
    let A := pw a (num 3)
    let z := radiusPoint U V
    let H := radiusPoint (harmonicSlope a S M L) (fact L)
    Γ ⊢[PRAAx] distanceBounded (qmul (inverseMass A S U V) (qmul H (qmul z (radiusPoint V (monus V U)))))
      (qmul R R) ((num 3*A+E)*A+A*E) S := by
  intro A z H
  let W := inverseMass A S U V
  let B := qmul H (qmul z (radiusPoint V (monus V U)))
  have hW := inverse_mass_bound A S U V huv gap
  have close : Γ ⊢[PRAAx] distanceBounded B W (num 3*A) S :=
    harmonic_infinite_against_inverse a S M L U V hS hM hL hV huv gap
  have paid := product_distance B R W R (num 3*A+E) E S A A hS
    (distance_triangle_same _ _ _ _ _ _ hS close near) near hW hR
  exact distance_congr (qmul_commutative B W) (.eqRefl _) (.eqRefl _) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeComparison
