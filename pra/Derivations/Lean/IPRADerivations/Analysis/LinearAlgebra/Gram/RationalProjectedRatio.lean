import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedValuation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProportionalRatios

/-! # Testing a scalar ratio using projected pairings

Let the Gram determinant of V equal ρ Q b, where Q is integral at p
and b is a reference value. An upper test on the two cross pairings
and a lower test on the projected pairing give a lower bound on the
corrected reciprocal M/ρ. Both tests may depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (divide)
open RationalLocalClearing (restrictionCost)
open RationalMatrixAlgebra (matEq matMul integralRect)
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPrimeValuation (nonzero value)
open RationalProportionalRatios (compensation inverse_floor compensated_floor)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V X Y m k ρ Q b M a c R r u : PTm n}
  {t β : ZT n}
  (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (e : Γ ⊢[PRAAx] rationalEq (determinant (metricGram H V m k) k) (multiply ρ (multiply Q b)))
  (hq : Γ ⊢[PRAAx] integral p Q)
  (nz : Γ ⊢[PRAAx] nonzero (testProduct H V X Y m k))

include hp h e hq nz

theorem inverse_of_test (hm : Γ ⊢[PRAAx] nonzero M)
    (low : Γ ⊢[PRAAx] zle (-β) (value p (determinant (projected H V X Y m k) k))) :
    Γ ⊢[PRAAx] nonzero ρ ⋏
      zle (value p (multiply M b) - value p (testProduct H V X Y m k) - β)
        (value p (divide M ρ)) := by
  have x := inverse_floor hp h e hq hm
  have y := gram_le_of_projected hp h nz low
  refine .andI x.andE₁ ?_
  ipra_zle zsl x.andE₂.andE₂ + zsl y

variable (ha : Γ ⊢[PRAAx] nonzero a) (hc : Γ ⊢[PRAAx] nonzero c)
  (hr : Γ ⊢[PRAAx] nonzero R) (hu : Γ ⊢[PRAAx] nonzero u)
  (high : Γ ⊢[PRAAx] zle (value p (testProduct H V X Y m k))
    (value p (multiply c (power u r)) + t))

include ha hc hr hu high

theorem compensated_of_test
    (low : Γ ⊢[PRAAx] zle (-β) (value p (determinant (projected H V X Y m k) k))) :
    let M := compensation a c R r
    Γ ⊢[PRAAx] nonzero ρ ⋏ nonzero M ⋏
      zle (value p (multiply a b) + ZT.ofNat r * value p (divide R u) - (t + β))
        (value p (divide M ρ)) := by
  have y := gram_le_of_projected hp h nz low
  apply compensated_floor hp h e hq ha hc hr hu
  ipra_zle zsl y + zsl high

theorem compensated_of_columns {F B d : PTm n}
    (wd : Γ ⊢[PRAAx] le d m)
    (eq : Γ ⊢[PRAAx] matEq (matMul F B m d k) Y m k)
    (hx : Γ ⊢[PRAAx] integralRect p (matMul (transpose X m k) H k m m) k m)
    (hy : Γ ⊢[PRAAx] integralRect p Y m k) :
    let M := compensation a c R r
    let β := ZT.ofNat (restrictionCost p (metricProjector H V m k) F m m d)
    Γ ⊢[PRAAx] nonzero ρ ⋏ nonzero M ⋏
      zle (value p (multiply a b) + ZT.ofNat r * value p (divide R u) - (t + β))
        (value p (divide M ρ)) := by
  have y := gram_le_of_restriction hp h nz wd eq hx hy
  apply compensated_floor hp h e hq ha hc hr hu
  ipra_zle zsl y + zsl high

#print axioms inverse_of_test
#print axioms compensated_of_test
#print axioms compensated_of_columns

end LeanProofs.IPRA.Analysis.RationalMetricPairing
