import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalModelComposition

/-! Independently pay the variable Euler observation and the coarse
inverse mass before combining their exact physical normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalScaledPrime

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGeometricMoments (inverseMass)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data hData)
open CenteredGeometricPrimeModel (primeComponent prime_component_on_common_mass)
open CenteredGeometricPrimeModelGuard (physicalScale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianNaturalFraction (radius_reciprocal)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderRationalFold (normalizedSeries)
open PrimeRemainderRationalModelComposition (scaledPrime)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exact_scale (data : Data) (U V : PTm 1) (x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x)) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let S := scalarAt data.grid.denominator x
    let u := scalarAt U x
    let v := scalarAt V x
    let z := radiusPoint u v
    let K := fact (scalarAt (lastCutoff data.grid data.horizon) x)*fact (scalarAt data.arithmetic.horizon x)
    let P := qmul (radiusPoint one K) (normalizedSeries data.grid data.horizon U V (hData data) x)
    Γ ⊢[PRAAx] qmul (inverseMass A S u v) P ≐ scaledPrime data x z := by
  intro A S u v z K P
  let g := monus v u
  let a := radiusPoint v g
  let b := radiusPoint g v
  let w := physicalScale data x
  let Q := primeComponent data x z
  have hg := Common.one_le_monus_of_lt u v huv
  have eq := prime_component_on_common_mass (Γ := Γ) data U V x
  have inv := radius_reciprocal g v hg hv
  have exactInverse := qmul_roundtrip a b Q inv (qmul_canonical _ _)
  exact (qmul_congr (.eqRefl _) eq.eqSymm).eqTrans
    ((qmul_associative w a (qmul b Q)).eqTrans (qmul_congr (.eqRefl w) exactInverse))

/-- The prime fold precision depends on the scale a³. The distinct
coarse inverse-mass payment also accounts for the finite mean norm. -/
theorem scaled_prime_at_paid_rates (data : Data) (U V : PTm 1) (x F R r C E : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x)) :
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let S := scalarAt data.grid.denominator x
    let u := scalarAt U x
    let v := scalarAt V x
    let z := radiusPoint u v
    let K := fact (scalarAt (lastCutoff data.grid data.horizon) x)*fact (scalarAt data.arithmetic.horizon x)
    let P := qmul (radiusPoint one K) (normalizedSeries data.grid data.horizon U V (hData data) x)
    let Y := inverseMass A S u v
    let e := succ r+binaryLength A
    (Γ ⊢[PRAAx] bounded F C one) →
    (Γ ⊢[PRAAx] bounded Y A one) →
    (Γ ⊢[PRAAx] distanceBounded P F one (unit e)) →
    (Γ ⊢[PRAAx] distanceBounded Y R E S) →
    (Γ ⊢[PRAAx] le ((C*E)*unit (succ r)) S) →
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x z) (qmul R F) one (unit r)) := by
  intro A S u v z K P Y e hF hY near rate pay
  let d := unit (succ r)
  have hd := unit_positive (Γ := Γ) (succ r)
  have hU := unit_positive (Γ := Γ) e
  have first := distance_mul_left_one hU hY near
  have paid₁ : Γ ⊢[PRAAx] le ((A*one)*d) (one*unit e) :=
    le_congr (congrMul (Common.mul_one_right A).eqSymm (.eqRefl d)) (one_mul _).eqSymm
      (binary_power_budget A (succ r))
  have e₁ := distance_radius_mono _ _ _ _ one d hU hd paid₁ first
  have second := distance_mul_left_one hS hF rate
  have paid₂ := le_congr (.eqRefl _) (one_mul S).eqSymm pay
  have e₂ := distance_congr (qmul_commutative F Y) (qmul_commutative F R) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one d hS hd paid₂ second)
  have combined := distance_triangle_same _ _ _ _ _ _ hd e₁ e₂
  have doubled : Γ ⊢[PRAAx] (one+one)*unit r ≐ d :=
    (congrMul (by ipra_ring : Γ ⊢[PRAAx] one+one ≐ two) (.eqRefl (unit r))).eqTrans
      ((pw_succ two r).eqTrans (mul_comm _ _)).eqSymm
  have cost : Γ ⊢[PRAAx] le ((one+one)*unit r) (one*d) :=
    le_congr doubled.eqSymm (one_mul d).eqSymm (le_refl d)
  exact distance_congr (exact_scale data U V x hV huv) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ one (unit r) hd (unit_positive r) cost combined)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalScaledPrime
