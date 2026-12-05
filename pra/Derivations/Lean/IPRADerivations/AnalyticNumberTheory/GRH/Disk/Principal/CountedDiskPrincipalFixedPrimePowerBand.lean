import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalFixedRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealPrimePowerMargin

/-! At a prime power the sharper real floor gives a height-independent
band whose inverse width is linear in the literal modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFixedPrimePowerBand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open CountedDiskPrincipalAllModuliRealBand (marginDenominator)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator imaginaryPositive imaginaryNegative)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalMeshComparator (rawSample)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRightUniformDerivative (valueCap)
open QuarticTaylorCoefficientProgram (anchor)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def widthDenominator (q : PTm n) : PTm n := num 64*succ (valueCap q zero)

private theorem chart_fits (q : PTm n) (hq : Γ ⊢[PRAAx] le two q) : Γ ⊢[PRAAx] le (num 64) (marginDenominator q) := by
  have cube := Common.mul_le_mul (Common.mul_le_mul hq hq) hq
  exact le_trans (le_of_eq_add (d := num 64) (by ipra_ring))
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] num 16*(two*two*two) ≐ num 128)
      (by unfold marginDenominator; ipra_ring) (mul_le_mul_left (num 16) cube))

/-- A real floor at the original height-zero sample clears the actual
signed node in the linear-width band. -/
theorem node_of_center (q J L S H i j u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] lower (rawSample q zero L a b zero (b*zero) b) one (num 16)) →
    (Γ ⊢[PRAAx] le (widthDenominator q*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro M B z b a near left right raw band
  exact CountedDiskPrincipalFixedRealBand.node_with_floor q J L S H i j u (num 16) (num 64)
    (le_trans Common.one_le_two hq) hL hS hH hl hr hj hu (Common.one_le_succ _)
    (le_of_eq_add (d := num 56) (by ipra_ring)) (le_of_eq_add (d := zero) (by ipra_ring))
    (chart_fits q hq) near left right raw band

/-- The height-zero band pays the original raw node at every prime
power, with the same width at either report cutoff. -/
theorem node_floor (d e J L S H i j u : PTm n) (hp : Γ ⊢[PRAAx] prime d)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let q := pw d (succ e)
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    let b := rawDen z
    let a := realNumerator (anchor J) z
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] le b (two*a)) → (Γ ⊢[PRAAx] lt a b) →
    (Γ ⊢[PRAAx] le (widthDenominator q*height (imaginaryPositive z) (imaginaryNegative z)) b) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u) := by
  intro q M B z b a near left right band
  have hd := hp.andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hd (le_congr (one_mul d) (pw_succ d e).eqSymm
    (mul_le_mul_right d (pw_one_le (le_trans Common.one_le_two hd) e)))
  have ha := Common.one_le_of_pos (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans (raw_den_positive z) left)) (.eqRefl (two*a)))
  exact node_of_center q J L S H i j u hq hL hS hH hl hr hj hu near left right
    (PrincipalRealPrimePowerMargin.scheduled_lower d e zero L a b zero (b*zero) hp ha right left (mul_zero b).eqSymm) band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalFixedPrimePowerBand
