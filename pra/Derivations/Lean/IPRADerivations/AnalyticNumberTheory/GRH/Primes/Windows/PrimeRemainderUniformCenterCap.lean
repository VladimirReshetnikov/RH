import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenterComparison

/-! A single numerical bound for the original stored center and the real
projection of every later cofinal center observation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderUniformCenterCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data)
open GaussianGammaRealValues (projection projection_distance)
open GaussianGeneralFTAConstants (ceilL1 ceil_norm_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (canonical_congr qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderCenterCofinality (centerClock centers_at_precision)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center withCenterObservation)
open PrimeRemainderZerothCenterComparison (stored_center_columns_bound stored_center_distance)
open PrimeRemainderZerothCenteredReadback (centerSample)
open PrimeRemainderTwistOrdinal (table)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def reference (q d J : PTm n) : PTm n :=
  projection (center (centerClock zero q J) q d J (table q d))

/-- The bound depends on the original character data and initial center
alone, through the ceiling of its real norm and two unit allowances. -/
def cap (q d J : PTm n) : PTm n :=
  succ (succ (ceilL1 (reference q d J)))

/-- The same cap bounds the actual rounded source observation and the
projection of the original late value. -/
theorem center_bounds (data : Data) (z : PTm 1) (x q d J s : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d)
    (hLate : Γ ⊢[PRAAx] le (centerClock zero q J) s)
    (hRead : Γ ⊢[PRAAx] scalarAt z x ≐ center s q d J (table q d)) :
    Γ ⊢[PRAAx] bounded (centerSample (withCenterObservation data z) x) (cap q d J) one ⋏
      bounded (projection (scalarAt z x)) (cap q d J) one := by
  let t := centerClock zero q J
  let F := fact (scalarAt data.arithmetic.horizon x)
  let V := reference q d J
  let M := ceilL1 V
  let Z := scalarAt z x
  have hFact : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have near := centers_at_precision zero q d J s t hSrc.andE₁ hSrc.andE₂.andE₁
    hSrc.andE₂.andE₂.andE₁ hSrc.andE₂.andE₂.andE₂ hLate (le_refl t)
  have proj : Γ ⊢[PRAAx] projection Z ≐ projection (center s q d J (table q d)) := by
    ipra_congr (projection (var 0) : PTm 1) with [hRead]
  have shift : Γ ⊢[PRAAx] distanceBounded (projection Z) V one one :=
    distance_congr proj.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (projection_distance _ _ one one (le_refl _)
        (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_zero two) near))
  have hProj := norm_from_distance_same (le_refl one) shift (ceil_norm_bound V)
  have round := distance_radius_mono _ _ _ _ one one hFact (le_refl one)
    (mul_le_mul_left one hFact) (stored_center_distance data z x)
  have rounded := distance_congr (.eqRefl _) (PrimeRemainderZerothProjection.projection_readback Z).eqSymm
    (.eqRefl _) (.eqRefl _) round
  have hRound := norm_from_distance_same (le_refl one) rounded hProj
  have hLe : Γ ⊢[PRAAx] le (one+M) (cap q d J) :=
    le_congr (by ipra_ring) (.eqRefl _) (le_succ_self (succ M))
  exact .andI
    (bound_congr (.eqRefl _) (by change Γ ⊢[PRAAx] one+(one+M) ≐ succ (succ M); ipra_ring)
      (.eqRefl _) hRound)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
      (mul_le_mul_right one hLe) hProj)

/-- The fixed reference cap also pays the unsigned original integer
columns, which are used by the signed window's linear growth bound. -/
theorem center_column_bound (data : Data) (z : PTm 1) (x q d J s : PTm n)
    (hSrc : Γ ⊢[PRAAx] source q d)
    (hLate : Γ ⊢[PRAAx] le (centerClock zero q J) s)
    (hRead : Γ ⊢[PRAAx] scalarAt z x ≐ center s q d J (table q d)) :
    let g := withCenterObservation data z
    let F := fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] le (scalarAt g.centerPos x+scalarAt g.centerNeg x) (F*cap q d J) := by
  have valid := canonical_congr hRead (qmul_canonical _ _)
  exact stored_center_columns_bound data z x (cap q d J) valid
    (center_bounds data z x q d J s hSrc hLate hRead).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderUniformCenterCap
