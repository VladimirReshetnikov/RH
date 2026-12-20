import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricPowerDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalColumnSuffix

/-! A coarse geometric gap pays both terminal endpoints of the actual
clipped prime kernel, independently of the rational mesh denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminal

open_ipra
open LeanProofs.IPRA.Analysis
open GeometricPowerDecay (drop_terminal)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderGeometricHinge (crossing hingeBody)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalColumnSuffix
  (columnBoundary columnCoefficient columnDenominatorBase columnNumeratorBase large_base_positive
    original_prime_clipped_on_common_mass small_base_le)
open PrimeRemainderRationalHinge (originalHinge reweight)
open RationalGeometricSuffixFactors (gap_covers_common_mass negative_suffix_factor_bounded)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The entry-value term of the original reweighted column, before
subtracting its terminal power. -/
def columnEntry (positive : Bool) (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  let C := radiusPoint (columnCoefficient positive grid horizon data x) one
  let base := radiusPoint (columnNumeratorBase positive grid horizon U data x)
    (columnDenominatorBase grid horizon V data x)
  qmul C (power base (crossing h x))

/-- Both literal endpoints share the coarse dyadic terminal clock.
The explicit numerator retains both original arithmetic coefficients. -/
theorem original_prime_clipped_terminal_error (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (x B r : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT x)) (scalarAt V (sndT x)))
    (gap : Γ ⊢[PRAAx] le (scalarAt V (sndT x)) (succ B*monus (scalarAt V (sndT x)) (scalarAt U (sndT x))))
    (hN : Γ ⊢[PRAAx] le (B*r) (scalarAt horizon (sndT x))) :
    let h := originalHinge grid horizon data
    let g := reweight h horizon U V
    let u := scalarAt U (sndT x)
    let v := scalarAt V (sndT x)
    let A := scalarAt h.largeBase x
    let D := scalarAt h.smallBase x
    let N := scalarAt horizon (sndT x)
    let C := radiusPoint (monus v u*A) (monus (v*A) (u*D))
    let mass := qmul (radiusPoint (monus v u) v) (radiusPoint (ap2 (sumF (hingeBody g)) N x) (pw (v*A) N))
    let E := columnCoefficient true grid horizon data x+columnCoefficient false grid horizon data x
    Γ ⊢[PRAAx] distanceBounded mass
      (qsub (columnEntry true grid horizon U V data x) (qmul C (columnEntry false grid horizon U V data x))) E (unit r) := by
  intro h g u v A D N C mass E
  let j := crossing h x
  let H := unit r
  let W := v*A
  have hp : Γ ⊢[PRAAx] le one A := large_base_positive grid horizon data x
  have hW : Γ ⊢[PRAAx] le one W := positive_product _ _ hV hp
  have hDA : Γ ⊢[PRAAx] le D A := small_base_le grid horizon data x
  have hH : Γ ⊢[PRAAx] le one H := unit_positive r
  have floor (P : PTm n) (cmp : Γ ⊢[PRAAx] le P A) : Γ ⊢[PRAAx] le W (succ B*monus W (u*P)) :=
    le_trans (le_congr (.eqRefl _) (mul_assoc (succ B) (monus v u) A) (mul_le_mul_right A gap))
      (mul_le_mul_left (succ B) (gap_covers_common_mass u v P A (le_of_lt huv) cmp))
  have close (positive : Bool) : Γ ⊢[PRAAx] distanceBounded (columnBoundary positive grid horizon U V data x)
      (columnEntry positive grid horizon U V data x) (columnCoefficient positive grid horizon data x) H := by
    let P := scalarAt (if positive then h.largeBase else h.smallBase) x
    have cmp : Γ ⊢[PRAAx] le P A := by
      cases positive
      · exact hDA
      · exact le_refl _
    exact drop_terminal (columnCoefficient positive grid horizon data x) (u*P) W B j N r hW hB
      (le_trans (mul_le_mul_right P (le_of_lt huv)) (mul_le_mul_left v cmp)) (floor P cmp) hN
  have hC : Γ ⊢[PRAAx] bounded C one one := negative_suffix_factor_bounded u v D A hp huv hDA
  have neg := distance_mul_left_one hH hC (close false)
  exact distance_congr (original_prime_clipped_on_common_mass grid horizon U V data x hV huv).eqSymm
    (.eqRefl _) (congrAdd (.eqRefl _) (one_mul _)) (.eqRefl _) (distance_difference_same _ _ _ _ _ _ _ hH (close true) neg)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminal
