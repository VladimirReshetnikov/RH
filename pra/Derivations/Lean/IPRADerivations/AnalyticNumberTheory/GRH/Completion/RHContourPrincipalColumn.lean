import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistPrincipal

/-! Compare the principal log derivative with the actual split table.
Both probes in the forward difference use the same fixed observation
stage and the same horizontal gap. The denominator of the probe only
affects the auxiliary phase and weight clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalColumn

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open FarRightPrincipalColumn (displacement_bounded displacement_lower_strip strip_gap)
open FarRightPrincipalQuotient (euler_against_pole_model_cap)
open FarRightPrincipalSlope (derivative_against_raw_slope_cap)
open GaussianCoefficientNameBounds (bounded_radius_mono_den bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den distance_symmetric
  distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (difference_chain)
open MellinTwistPrincipal (principalName)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderRetainedRealChart (forward_chart_guard)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap scheduled_derivative_bounded)
open PrincipalRightVaryingMomentName (momentClock momentCutoff prefix_against_name_at_smaller_gap)
open PrincipalRightVaryingMomentProduct (phaseClock prefix_product_against_logHead_at_gap)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerLogTail (rate mass)
open PrimeWindowTowerPrincipalColumn (principalModel)
open PrimeWindowTowerPrincipalSlope (forwardVertex forward_increment_at)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)
open RHContourPrincipalStage (stage value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (q J : PTm n) : PTm n :=
  one+(((num 6+two*(num 3+one+one))*(two*num 8)+derivativeCap q J*((two*num 8)*num 8*num 4))+
    (((two*num 8)*(num 3+one+one))*num 3))

theorem column (q J L steps K p b a j t D B s m r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hleft : Γ ⊢[PRAAx] le (two*b) a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*one))) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hXB : Γ ⊢[PRAAx] le (cutoff one t) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hms : Γ ⊢[PRAAx] le m s)
    (hk : Γ ⊢[PRAAx] le (stage q J s) (succ (reportSplitStage q J L)))
    (hshell : Γ ⊢[PRAAx] le (tailCost (num 3+one+one+one) one*unit (succ s)) (unit t))
    (hN₀ : Γ ⊢[PRAAx] le (cutoff one t)
      (length q J (witnessLength (succ s) q J a j (b*one)) steps))
    (hN₁ : Γ ⊢[PRAAx] le (cutoff one t)
      (length q J (witnessLength (succ s) q J (a*D+b) (j*D) ((b*D)*one)) steps))
    (hp₀ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength (succ s) q J a j (b*one)) steps a b j (b*one) b) p)
    (hp₁ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength (succ s) q J (a*D+b) (j*D) ((b*D)*one)) steps (a*D+b) (b*D)
        (j*D) ((b*D)*one) (b*D)) p)
    (hK₀ : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength (succ s) q J a j (b*one)) p b) K)
    (hK₁ : Γ ⊢[PRAAx] le
      (weightFloor q J (witnessLength (succ s) q J (a*D+b) (j*D) ((b*D)*one)) p (b*D)) K)
    (hKstep : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p b D) K)
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit m) (two*unit s))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*cutoff one t+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit m)
      (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit m) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError q J*unit m) D)
    (payFloor : Γ ⊢[PRAAx] le (num 4*(two*num 8)) (unit m))
    (hXe : Γ ⊢[PRAAx] le (thresholdAt (rate one zero) (mass one zero) (mass one zero) (unit m))
      (cutoff one t))
    (hpe : Γ ⊢[PRAAx] le (phaseClock m (cutoff one t)) p)
    (hKe : Γ ⊢[PRAAx] cutoffClocks (cutoff one t) K p a b j (b*one) b)
    (hmr : Γ ⊢[PRAAx] le m r)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff m one zero) (cutoff one t))
    (hpm : Γ ⊢[PRAAx] le (momentClock m one zero) p)
    (hKm : Γ ⊢[PRAAx] le (momentClock m one zero) K) :
    Γ ⊢[PRAAx] distanceBounded (principalName q a b j one r)
      (principalModel q J (succ (reportSplitStage q J L)) (centeredVertex J b one a j)) (cap q J)
      (unit m) := by
  let k := succ (reportSplitStage q J L)
  let z := centeredVertex J b one a j
  let X := cutoff one t
  let C : PTm n := num 3+one+one
  have hH : Γ ⊢[PRAAx] le one (J+num 8) := by ipra_le!
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le! with [hb,hleft]
  have hba := le_of_lt ha
  have a4 : Γ ⊢[PRAAx] le a (num 4*b) := by ipra_le! with [h3]
  have hx := displacement_bounded J a b j one hb h3 hj
  have hxl := displacement_lower_strip J a b j one hb ha
  have hx' := bounded_radius_mono_one (le_add_right _ one) hx
  have hC₁ := bound_congr ((difference_chain (forwardVertex J b one a j D) z
        (centeredVertex J one zero one zero)).eqSymm.eqTrans
      ((qadd_congr (forward_increment_at J b one a j D hb hD) (.eqRefl _)).eqTrans
        (qadd_commutative _ _))).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_one hx (bounded_radius_mono_den (le_refl one) hD (radius_bounded one D hD)))
  have hgap : Γ ⊢[PRAAx] le (succ one*b) (a*one) := by ipra_le! with [hleft]
  have chart₀ := value s q J k steps K p b a j t (C+one) hq hb hba a4 hj hP
    (strip_gap a b hleft) hx' hk hshell hN₀ hp₀ hK₀
  have chart₁ := value s q J k steps K p (b*D) (a*D+b) (j*D) t (C+one) hq
    (positive_product _ _ hb hD) (by ipra_le! with [hba]) (forward_chart_guard a b D h3 hD)
    (by ipra_le! with [hj]) hP (strip_gap _ _ (by ipra_le! with [hleft])) hC₁ hk hshell hN₁ hp₁ hK₁
  have der := derivative_against_raw_slope_cap q J k K p b one a j D B X s m C
    hq hb hba h3 hj hH hD hP hXB hBD hKstep hx chart₀ chart₁ payValue payDelta logPay meshPay
  have hu := unit_positive (Γ := Γ) m
  have table := euler_against_pole_model_cap (evaluate (source q J k) z)
    (GaussianRationalHornerDerivative.evaluate (source q J k) z)
    (qsub z (centeredVertex J one zero one zero))
    (rawHead X q K p a b j (b*one) b) (logHead X q K p a b j (b*one) b)
    (eulerPrefix q p K p a b j (b*one) b X zero) (num 8) (derivativeCap q J) b
    C (num 4) (num 6+two*C) (unit m) (num 3) (unit m) (by ipra_le!) hb (by unfold C; ipra_le!) hu hu
    (strip_evaluator_data q J L b one a j hq hL hb hleft a4 hj hH).andE₂.andE₂.andE₁
    (scheduled_derivative_bounded q J k z hq
      (centered_vertex_three_eighths_gap J b one a j hb (by ipra_le! with [hba]) a4
        (le_congr (.eqRefl _) (by ipra_ring) hj) hH))
    hxl hx (sum_canonical _ _ _) (distance_radius_mono_den hu (unit_monotone hms) chart₀)
    der payFloor (prefix_product_against_logHead_at_gap m q K p a b one j (b*one) b X
      hq hb (le_refl _) hgap hb hXe hpe hKe)
  have named := prefix_against_name_at_smaller_gap m r q p K p a b one j (b*one) b X zero
    hb (le_refl _) hb hgap hb hmr hXm hpm hKm hpm
  unfold cap
  refine distance_triangle_same _ _ _ _ _ _ hu (distance_symmetric _ _ _ _ hu named) ?_
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hu hu) hu (by unfold C; ipra_le!) table

#print axioms column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalColumn
