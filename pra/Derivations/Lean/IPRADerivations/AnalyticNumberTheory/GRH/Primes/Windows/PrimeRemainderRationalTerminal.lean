import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecaySchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalColumnSuffix
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! A coarse geometric gap pays both terminal endpoints of the actual
clipped prime kernel, independently of the rational mesh denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_power bounded_product_one_left power)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderDecaySchedule (dyadic_homogeneous)
open PrimeRemainderGeometricHinge (crossing hingeBody)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalColumnSuffix
  (columnBoundary columnCoefficient columnDenominatorBase columnNumeratorBase large_base_positive
    original_prime_clipped_on_common_mass small_base_le)
open PrimeRemainderRationalHinge (originalHinge reweight)
open PrimeRemainderRationalSuffixFactors (gap_covers_common_mass negative_suffix_factor_bounded)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ratio_le_coarse (U V B : PTm n) (huv : Γ ⊢[PRAAx] le U V)
    (gap : Γ ⊢[PRAAx] le V (succ B*monus V U)) : Γ ⊢[PRAAx] le (U*succ B) (B*V) := by
  have split : Γ ⊢[PRAAx] succ B*V ≐ succ B*U+succ B*monus V U :=
    (congrMul (.eqRefl _) (eq_add_of_le huv)).eqTrans (mul_add _ _ _)
  have bound := le_congr (.eqRefl _) (split.eqSymm.eqTrans (succ_mul B V)) (add_le_add_left (succ B*U) gap)
  exact le_of_add_le_add_right (le_congr (congrAdd (mul_comm (succ B) U) (.eqRefl V)) (.eqRefl _) bound)

/-- The exponent depends on the coarse gap floor, so the exact
rational denominator may grow with an independent observation clock. -/
theorem terminal_power_of_gap (U V B N r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B) (huv : Γ ⊢[PRAAx] le U V)
    (gap : Γ ⊢[PRAAx] le V (succ B*monus V U)) (hN : Γ ⊢[PRAAx] le (B*r) N) :
    Γ ⊢[PRAAx] bounded (power (radiusPoint U V) N) one (unit r) := by
  have base := bounded_radius_mono (radiusPoint U V) U V B (succ B) hV (Common.one_le_succ B)
    (ratio_le_coarse U V B huv gap) (radius_bounded U V hV)
  have hP := pw_one_le (Γ := Γ) (Common.one_le_succ B) N
  have pay := le_congr (mul_comm (unit r) (pw B N)) (one_mul (pw (succ B) N)).eqSymm
    (dyadic_homogeneous B r N hB hN)
  exact bounded_radius_mono _ _ _ _ _ hP (unit_positive r) pay
    (bounded_power (radiusPoint U V) B (succ B) N (Common.one_le_succ B) base)

private theorem drop_terminal (C U V B j N r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B) (huv : Γ ⊢[PRAAx] le U V)
    (gap : Γ ⊢[PRAAx] le V (succ B*monus V U)) (hN : Γ ⊢[PRAAx] le (B*r) N) :
    let a := radiusPoint C one
    let s := radiusPoint U V
    let e := qmul a (power s j)
    Γ ⊢[PRAAx] distanceBounded (qsub e (qmul a (power s N))) e C (unit r) := by
  intro a s e
  let t := qmul a (power s N)
  let H := unit r
  have hH : Γ ⊢[PRAAx] le one H := unit_positive r
  have small : Γ ⊢[PRAAx] bounded t C H :=
    bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
      (bounded_product_one_left hH (radius_bounded C one (le_refl one)) (terminal_power_of_gap U V B N r hV hB huv gap hN))
  have near := (distance_zero_iff t C H hH).iffMpr small
  exact distance_congr (.eqRefl _) (qsub_zero_right e (qmul_canonical _ _)) (zero_add C) (.eqRefl _)
    (distance_difference_same e t e qzero zero C H hH (distance_refl_zero e H hH) near)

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
