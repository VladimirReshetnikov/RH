import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalModelComposition

/-! Compare the actual normalized physical center and harmonic pole
charges with the operands of the centered variable transform. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalModelCharges

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data harmonicSlope)
open CenteredGeometricPrimeModelGuard (physicalScale)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderRationalChargeComparison (center_terminal_error harmonic_infinite_error harmonic_terminal_error inverseMass)
open PrimeRemainderRationalChargeMass (linearSum)
open PrimeRemainderRationalModelComposition (scaledCenter scaledHarmonic)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderZerothCenteredReadback (centerSample slopeSample)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mean_factor_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (meanFactor q) one one := by
  let T := phi q
  have hT : Γ ⊢[PRAAx] le one T := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have small : Γ ⊢[PRAAx] bounded (radiusPoint one T) one one :=
    bounded_radius_mono _ _ _ _ _ hT (le_refl one)
      (le_congr (one_mul one).eqSymm (one_mul T).eqSymm hT) (radius_bounded one T hT)
  exact GaussianRationalReciprocal.bound_congr (radius_reciprocal T one hT (le_refl one)).eqSymm
    (.eqRefl _) (.eqRefl _) small

/-- The literal signed stored center, including its finite geometric
mass, approaches the named center multiplied by the physical inverse rate. -/
theorem scaled_center_against_named (data : Data) (x U V r R C M T W E K D : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ (scalarAt data.grid.denominator x)*monus V U))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*r) (scalarAt data.horizon x))
    (hD : Γ ⊢[PRAAx] le one D) :
    let S := scalarAt data.grid.denominator x
    let A := pw (scalarAt data.grid.scale x) (num 3)
    let J := centerSample data x
    let Y := inverseMass A S U V
    (Γ ⊢[PRAAx] bounded J M one) →
    (Γ ⊢[PRAAx] bounded C W one) →
    (Γ ⊢[PRAAx] bounded Y A one) →
    (Γ ⊢[PRAAx] distanceBounded J C E D) →
    (Γ ⊢[PRAAx] distanceBounded Y R K D) →
    (Γ ⊢[PRAAx] le ((M*A)*D) (T*unit r)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter data x (radiusPoint U V)) (qmul C R)
      (T+(E*A+W*K)) D) := by
  intro S A J Y hJ hC hY stored mass pay
  have exactFinite := center_terminal_error A S U V (scalarAt data.horizon x) r J M hS hV huv gap hN hJ
  have first := distance_radius_mono _ _ _ _ _ _ (unit_positive r) hD pay exactFinite
  have second := product_distance J C Y R E K D A W hD stored mass hY hC
  exact distance_triangle_same _ _ _ _ _ _ hD first second

/-- Read the original harmonic slope normalization as the original
positive factorial sample times the existing reciprocal totient. -/
theorem scaled_harmonic_readback (data : Data) (x z M : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hs : Γ ⊢[PRAAx] scalarAt data.logSlope x ≐ harmonicSlope (scalarAt data.grid.scale x)
      (scalarAt data.grid.denominator x) M (scalarAt data.arithmetic.horizon x)) :
    let q := scalarAt data.arithmetic.modulus x
    let F := fact (scalarAt data.arithmetic.horizon x)
    let H := radiusPoint (harmonicSlope (scalarAt data.grid.scale x) (scalarAt data.grid.denominator x)
      M (scalarAt data.arithmetic.horizon x)) F
    Γ ⊢[PRAAx] scaledHarmonic data x z ≐ qmul (meanFactor q)
      (qmul (physicalScale data x) (qmul H (linearSum z (scalarAt data.horizon x)))) := by
  intro q F H
  let P := phi q
  let Z := harmonicSlope (scalarAt data.grid.scale x) (scalarAt data.grid.denominator x)
    M (scalarAt data.arithmetic.horizon x)
  let T := linearSum z (scalarAt data.horizon x)
  let R := physicalScale data x
  let S := meanFactor q
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  have factor : Γ ⊢[PRAAx] S ≐ radiusPoint one P := radius_reciprocal P one hP (le_refl one)
  have slope : Γ ⊢[PRAAx] slopeSample data x ≐ qmul S H :=
    (radius_congr hs (.eqRefl (P*F))).eqTrans
      (((qmul_congr factor (.eqRefl H)).eqTrans ((radius_multiply one P Z F hP hF).eqTrans
        (radius_congr (one_mul Z) (.eqRefl (P*F))))).eqSymm)
  exact (qmul_congr (.eqRefl R) (qmul_congr slope (.eqRefl T))).eqTrans
    ((qmul_congr (.eqRefl R) (qmul_associative S H T)).eqTrans
      (commute_nested R S (qmul H T)))

/-- After the literal finite endpoint and coarse gap clocks are paid,
the original harmonic charge approaches 1/(phi(q)t²). -/
theorem scaled_harmonic_against_pole (data : Data) (x U V r M R K T W D : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*succ (scalarAt data.grid.denominator x)) (scalarAt data.arithmetic.horizon x))
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ (scalarAt data.grid.denominator x)*monus V U))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*r) (scalarAt data.horizon x))
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] scalarAt data.logSlope x ≐ harmonicSlope (scalarAt data.grid.scale x)
      (scalarAt data.grid.denominator x) M (scalarAt data.arithmetic.horizon x)) :
    let a := scalarAt data.grid.scale x
    let S := scalarAt data.grid.denominator x
    let A := pw a (num 3)
    let N := scalarAt data.horizon x
    let q := scalarAt data.arithmetic.modulus x
    (Γ ⊢[PRAAx] distanceBounded (inverseMass A S U V) R K S) →
    (Γ ⊢[PRAAx] bounded R A one) →
    (Γ ⊢[PRAAx] le ((A*(A*(succ S+N)))*D) (T*(S*unit r))) →
    (Γ ⊢[PRAAx] le (((num 3*A+K)*A+A*K)*D) (W*S)) →
    (Γ ⊢[PRAAx] distanceBounded (scaledHarmonic data x (radiusPoint U V))
      (qmul (meanFactor q) (qmul R R)) (T+W) D) := by
  intro a S A N q near hR pTerminal pCoarse
  let L := scalarAt data.arithmetic.horizon x
  let z := radiusPoint U V
  have tail := harmonic_terminal_error a S U V N r M L hS hM hL hV huv gap hN
  have first := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hS (unit_positive r)) hD pTerminal tail
  have infinite := harmonic_infinite_error a S U V M L K R hS hM hL hV huv gap near hR
  have second := distance_radius_mono _ _ _ _ _ _ hS hD pCoarse infinite
  have result := multiply_distance_bound (meanFactor q) _ _ _ _ hD (mean_factor_bound q hq)
    (distance_triangle_same _ _ _ _ _ _ hD first second)
  exact distance_congr (scaled_harmonic_readback data x z M hq hs).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl D) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalModelCharges
