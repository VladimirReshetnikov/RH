import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPoleAlgebra
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalFactorialEulerSums
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound

/-! An explicit bound for the principal logarithmic prefix and the
finite regularized slope model at the original real point. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRawSlope

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (logSample)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalFactorialEulerSums (scale_zero_value)
open GaussianRationalHorner (canonical positive_product qadd qmul qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalReciprocal (bounded_negative bounded_product bounded_product_one_left)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qzero_canonical)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReconstructionRoots (distance_zero_iff)
open NonprincipalHarmonicLogDyadicBound (log_sample_bounded)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample)
open PrimeRemainderPrincipalPoleAlgebra (pole_product_step)
open PrimeRemainderPrincipalPrefixStep (logData logHead log_row_at subst_logData)
open RawCharacterRightStripTail (power_weight weighted_phase_of_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem log_row_bounded (q K p a b tp tn den N B : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (qmul (unitDirichletRow q K p N a b tp tn den) (logSample p N)) (two*B) N := by
  let D := N*num 64
  have hD := positive_product N (num 64) hN (Common.one_le_succ (num 63))
  have pw := power_weight one K a b N hb (le_congr (one_mul _).eqSymm (.eqRefl _) ha) hN
  have hw := le_congr (congrMul (pw_one N) (.eqRefl _)) (.eqRefl _) pw
  have phase := weighted_phase_of_weight N K p N a b tp tn den hp hN hN hw hden
  have hUnit : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have w := bounded_product_one_left hD hUnit phase
  have L := log_sample_bounded p N B hN hB
  have out := bounded_product _ _ _ _ _ _ hD (le_refl _) w L
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD (le_refl _)) hN
    (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_right (B*N) (le_of_eq_add (d := num 63) (by ipra_ring) : Γ ⊢[PRAAx] le (num 65) (num 128)))) out

/-- The complete first logarithmic prefix pays only the square of the
cutoff height, with arbitrary original observation clocks. -/
theorem log_head_bound (N q K p a b tp tn den B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le N (unit B)) :
    Γ ⊢[PRAAx] bounded (logHead N q K p a b tp tn den) (two*B*(one+B)) one := by
  let x := logData q K p a b tp tn den
  let f := PrimeRemainderPrincipalPrefixStep.logBody
  have rows : Γ ⊢[PRAAx] PrimeRemainderHarmonicDistance.liveRows f constantBody N x qzero zero (two*B) one := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (sh N) := Prf.hyp0
    have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
      simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk
    have hB' : Δ ⊢[PRAAx] le (sh N) (unit (sh B)) := by
      simpa only [sh,Syn.shift,subst_unit] using (Order.shift_le hB).wk
    have row := log_row_bounded (sh q) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (succ i) (sh B)
      hp' (Common.one_le_succ i) (Order.shift_one_le hb).wk (Order.shift_le ha).wk
      (Order.shift_one_le hden).wk (le_trans hi hB')
    have hq' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
    have read := log_row_at (sh q) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i hq'
    have done := distance_congr read.eqSymm (.eqRefl _)
      (by ipra_ring : Δ ⊢[PRAAx] two*sh B ≐ zero*succ i+two*sh B)
      (one_mul _).eqSymm ((distance_zero_iff _ _ _ (Common.one_le_succ i)).iffMpr row)
    simpa only [Δ,i,x,f,sh,Syn.shift,subst_logData,constant_entry,GaussianRationalHorner.subst_qzero,
      PTm.subst_zero,PTm.subst_succ,PTm.subst_mul,one,two] using done
  have cmp := PrimeRemainderHarmonicDistance.compare f constantBody N x qzero zero (two*B) one B
    (le_refl one) hB rows
  have zs := (constant_sum (Γ := Γ) (qzero : PTm n) N).eqTrans (scale_zero_value N)
  have e : Γ ⊢[PRAAx] zero*N+two*B*(one+B) ≐ two*B*(one+B) := by ipra_ring
  have d : Γ ⊢[PRAAx] distanceBounded (logHead N q K p a b tp tn den) qzero (two*B*(one+B)) one :=
    distance_congr (.eqRefl _) zs e (.eqRefl _) cmp
  exact (distance_zero_iff _ _ _ (le_refl one)).iffMp d

/-- The corrected product's divided difference already approximates
the finite logarithmic slope model when its bare divided difference and
first moment obey the displayed paid estimates. -/
theorem corrected_slope_step (D x W W' L M U : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hU : Γ ⊢[PRAAx] le one U)
    (hW' : Γ ⊢[PRAAx] canonical W') (hx : Γ ⊢[PRAAx] bounded x (num 3) one)
    (hL : Γ ⊢[PRAAx] bounded L M one) (hpay : Γ ⊢[PRAAx] le (M*U) D)
    (hm : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient W W' D) (qnegative L) two U) :
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (qmul x W) (qmul (qadd x (radiusPoint one D)) W') D)
      (qsub W (qmul x L)) (num 9) U := by
  let h := radiusPoint one D
  let nL := qnegative L
  let a := radiusPoint D one
  have hDU := positive_product _ _ hD hU
  have shift := distance_mul_left (Γ := Γ) hD hU (radius_bounded one D hD) hm
  have step : Γ ⊢[PRAAx] distanceBounded (qsub W' W) (qmul h nL) two (D*U) :=
    distance_congr (qmul_roundtrip h a (qsub W' W) (inverse_radius D one hD (le_refl _))
      (qsub_canonical _ _)) (.eqRefl _) (one_mul _) (.eqRefl _) shift
  have UDU : Γ ⊢[PRAAx] le U (D*U) :=
    le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U hD)
  have small : Γ ⊢[PRAAx] bounded (qmul h nL) one U := by
    have bound := bounded_product_one_left hD (bounded_negative L M one (le_refl _) hL)
      (radius_bounded one D hD)
    exact bounded_radius_mono _ _ _ _ _ hD hU
      (le_congr (congrMul (Common.mul_one_right M).eqSymm (.eqRefl _)) (one_mul D).eqSymm hpay)
      (GaussianRationalReciprocal.bound_congr (GaussianRationalPowerAlgebra.qmul_commutative nL h)
        (.eqRefl _) (.eqRefl _) bound)
  have drop : Γ ⊢[PRAAx] distanceBounded W' W (num 3) U := by
    have b := (distance_zero_iff _ _ _ hU).iffMpr small
    have cmp := distance_triangle_same _ _ _ _ _ _ hU (distance_radius_mono_den hU UDU step) b
    exact GaussianRationalReciprocal.bound_congr
      (GaussianRationalReconstruction.qsub_zero_right (qsub W' W) (qsub_canonical _ _))
      (by ipra_ring) (.eqRefl _) cmp
  have main := distance_mul_left_one hU hx hm
  have all := sum_distance _ _ _ _ _ _ _ hU drop main
  exact distance_congr (pole_product_step D x W W' hD hW').eqSymm
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
      ((GaussianRationalPowerAlgebra.qmul_commutative x nL).eqTrans
        ((negative_product L x).eqSymm.eqTrans
          (negative_congr (GaussianRationalPowerAlgebra.qmul_commutative L x)))))
    (by ipra_ring) (.eqRefl _) all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRawSlope
