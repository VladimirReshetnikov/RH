import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyUnitCircle
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! A uniform distance bound for the finite Cauchy kernel on the inward disk. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000
set_option maxRecDepth 2200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyKernelDistance

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskCauchyKernel (prefix_bound power_sum_step weight)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction)
open GaussianNameArithmetic (sum_difference_cancel_left)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub subst_bounded subst_distanceBounded)
open GaussianRationalOrbitMoments (powerSum subst_powerSum)
open GaussianRationalPowerAlgebra (qmul_commutative unit_bounded)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero product_difference)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qsub_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prefix_step (z w m A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z (num 14) (num 15))
    (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hzw : Γ ⊢[PRAAx] distanceBounded z w A D)
    (hm : Γ ⊢[PRAAx] distanceBounded (powerSum z m) (powerSum w m) (num 225*A) D) :
    Γ ⊢[PRAAx] distanceBounded (powerSum z (succ m)) (powerSum w (succ m)) (num 225*A) D := by
  let Z := powerSum z m
  let W := powerSum w m
  let E := num 15*D
  let P := qmul (qsub z w) Z
  let Q := qmul w (qsub Z W)
  have h15 := Common.one_le_succ (Γ := Γ) (num 14)
  have hE := Common.one_le_mul (num 15) D h15 hD
  have x₀ := bounded_product_one_right hD hzw (prefix_bound z m hz)
  have x : Γ ⊢[PRAAx] bounded P (num 225*A) E :=
    bounded_radius_mono _ _ _ _ _ hD hE
      (le_congr (by try dsimp only [E]; ipra_ring) (.eqRefl _) (le_refl _)) x₀
  have y : Γ ⊢[PRAAx] bounded Q (num 14*(num 225*A)) E :=
    bounded_product _ _ _ _ _ _ h15 hD hw hm
  have total := bounded_sum_same P Q (num 225*A) (num 14*(num 225*A)) E hE x y
  have eqScale : Γ ⊢[PRAAx] (num 225*A)*(num 15*D) ≐ (num 225*A + num 14*(num 225*A))*D := by
    ipra_ring
  have b : Γ ⊢[PRAAx] bounded (qadd P Q) (num 225*A) D :=
    bounded_radius_mono _ _ _ _ _ hE hD (le_congr eqScale (.eqRefl _) (le_refl _)) total
  have diff : Γ ⊢[PRAAx] qsub (powerSum z (succ m)) (powerSum w (succ m)) ≐ qadd P Q :=
    (qsub_congr (power_sum_step z m) (power_sum_step w m)).eqTrans
    ((sum_difference_cancel_left qone (qmul z Z) (qmul w W)).eqTrans
      (product_difference z w Z W))
  exact bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) b

/-- The geometric prefix changes by at most 225 times the change in its
argument, uniformly in the number of terms. -/
theorem prefix_distance (z w m A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z (num 14) (num 15))
    (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hzw : Γ ⊢[PRAAx] distanceBounded z w A D) :
    Γ ⊢[PRAAx] distanceBounded (powerSum z m) (powerSum w m) (num 225*A) D := by
  let shift (t : PTm n) := Syn.shift t
  let z' := shift z
  let w' := shift w
  let A' := shift A
  let D' := shift D
  have all : Γ ⊢[PRAAx] .all (distanceBounded
      (powerSum (Syn.shift z) (var 0)) (powerSum (Syn.shift w) (var 0)) (num 225*Syn.shift A) (Syn.shift D)) := by
    ipra_qfind (le_QF _ _) [subst_distanceBounded,subst_powerSum,PTm.subst_num,PTm.subst_mul]
    · have dist := distance_refl_zero qzero D hD
      have rad : Γ ⊢[PRAAx] distanceBounded qzero qzero (num 225*A) D :=
        bounded_radius_mono _ _ _ _ _ hD hD
          (le_congr (zero_mul D).eqSymm (.eqRefl _) (zero_le _)) dist
      exact distance_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (.eqRefl _) (.eqRefl _) rad
    · have sz : Γ.map Fm.shift ⊢[PRAAx] bounded z' (num 14) (num 15) := by
        simpa only [z',shift,Fm.shift,Syn.shift,subst_bounded,PTm.subst_num] using hz.shift
      have sw : Γ.map Fm.shift ⊢[PRAAx] bounded w' (num 14) (num 15) := by
        simpa only [w',shift,Fm.shift,Syn.shift,subst_bounded,PTm.subst_num] using hw.shift
      have szw : Γ.map Fm.shift ⊢[PRAAx] distanceBounded z' w' A' D' :=
        GaussianRationalMetric.shift_distanceBounded hzw
      exact prefix_step _ _ _ _ _ (Order.shift_one_le hD).wk sz.wk sw.wk szw.wk Prf.hyp0
  ipra_simpa_inst [z',w',A',D',shift,subst_distanceBounded,subst_powerSum,PTm.subst_num,PTm.subst_mul] using all.allE m

/-- The Cauchy weights at the same exact unit-circle node inherit the
degree-independent distance bound. -/
theorem weight_distance (w v z m A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hv : Γ ⊢[PRAAx] bounded v (num 14) (num 15))
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one)
    (hclose : Γ ⊢[PRAAx] distanceBounded w v A D) :
    Γ ⊢[PRAAx] distanceBounded (weight w z m) (weight v z m) (num 225*A) D := by
  let t := point z
  have ht := point_bound z one one (le_refl one) (unit_bounded z hz)
  have h15 := Common.one_le_succ (Γ := Γ) (num 14)
  have product (u : PTm n) (hu : Γ ⊢[PRAAx] bounded u (num 14) (num 15)) :
      Γ ⊢[PRAAx] bounded (qmul u t) (num 14) (num 15) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) (bounded_product_one_right h15 hu ht)
  have near : Γ ⊢[PRAAx] distanceBounded (qmul w t) (qmul v t) A D :=
    distance_congr (qmul_commutative t w) (qmul_commutative t v) (one_mul A) (.eqRefl _)
      (distance_mul_left_one hD ht hclose)
  exact prefix_distance _ _ m A D hD (product w hw) (product v hv) near

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskCauchyPolynomialError (depth orbitPrecision paidMean paid_polynomial_mean)
open CountedDiskCauchyPolynomialMean (polynomialMean evaluationBody evaluationData evaluation_at subst_evaluationData)
open CountedDiskCauchyUnitCircle (unitCircleCap subst_unitCircleCap unit_cap_at)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonPolynomialError (precision)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalDivisionByNatural (inverse_bound)
open GaussianRationalHorner (evaluate)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRootSchedule (binaryLength binary_length_correct)

/-- Two finite Cauchy means on the same exact circle orbit inherit the
bound on the change of the kernel weights. -/
theorem orbit_mean_distance (C w v a T m M A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hcap : Γ ⊢[PRAAx] unitCircleCap C M)
    (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hv : Γ ⊢[PRAAx] bounded v (num 14) (num 15))
    (hclose : Γ ⊢[PRAAx] distanceBounded w v A D) :
    let S := samples a T
    let N := sampleCount a
    Γ ⊢[PRAAx] distanceBounded
      (polynomialMean C S (pairT w m) N) (polynomialMean C S (pairT v m) N) (M*(num 225*A)) D := by
  intro S N
  let X := evaluationData C S (pairT w m)
  let Y := evaluationData C S (pairT v m)
  let B := M*(num 225*A)
  have rows : Γ ⊢[PRAAx] termsDistance evaluationBody evaluationBody N X Y B D := by
    refine .allI (.impI ?_)
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (s N) :: Γ.map Fm.shift
    let S' := samples (s a) (s T)
    let z := entry S' i
    let J := s m
    let C' := s C
    have cap' : Δ ⊢[PRAAx] unitCircleCap C' (s M) := by
      simpa only [C',s,Fm.shift,Syn.shift,subst_unitCircleCap] using hcap.shift.wk
    have iw : Δ ⊢[PRAAx] lt i (sampleCount (s a)) := by
      simpa only [Δ,s,Syn.shift,N,subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N))
    have hz : Δ ⊢[PRAAx] GaussianRationalHorner.canonical z ⋏ qnormSq z ≐ fraction one one :=
      orbit_entry_unit (Γ := Δ) _ _ i iw (GaussianRationalDyadicOrbit.rotation_unit (s a) (s T))
    have hcapZ := unit_cap_at C' (s M) z cap' hz
    have sw : Δ ⊢[PRAAx] bounded (s w) (num 14) (num 15) := by
      simpa only [s,Fm.shift,Syn.shift,subst_bounded,PTm.subst_num] using hw.shift.wk
    have sv : Δ ⊢[PRAAx] bounded (s v) (num 14) (num 15) := by
      simpa only [s,Fm.shift,Syn.shift,subst_bounded,PTm.subst_num] using hv.shift.wk
    have hnear := weight_distance (s w) (s v) z J (s A) (s D) (Order.shift_one_le hD).wk
      sw sv hz.andE₂ (GaussianRationalMetric.shift_distanceBounded hclose).wk
    have prod := distance_mul_left_one (Order.shift_one_le hD).wk hcapZ hnear
    have read (u : PTm (n+1)) : Δ ⊢[PRAAx] inst2 evaluationBody i (evaluationData C' S' (pairT u J)) ≐
        qmul (evaluate C' z) (weight u z J) := by
      have cal : Δ ⊢[PRAAx] CountedDiskCauchyPolynomialMean.weight z (pairT u J) ≐ weight u z J := by
        unfold CountedDiskCauchyPolynomialMean.weight
        ipra_congr (weight (var 0) (var 1) (var 2) : PTm 3) with [fst_pair _ _,.eqRefl _,snd_pair _ _]
          using [CountedDiskCauchyKernel.subst_weight]
      exact (evaluation_at C' S' (pairT u J) i).eqTrans
        ((GaussianRationalSyntheticDivision.qmul_congr cal (.eqRefl _)).eqTrans (qmul_commutative _ _))
    have row := distance_congr (read (s w)).eqSymm (read (s v)).eqSymm (.eqRefl _) (.eqRefl _) prod
    simpa only [Δ,s,S,S',X,Y,B,C',J,Syn.shift,subst_evaluationData,subst_samples,subst_pairT,
      PTm.subst_mul,PTm.subst_num] using row
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have summed := sum_distance (Γ := Γ) evaluationBody evaluationBody N X Y B D hD rows
  have inv : Γ ⊢[PRAAx] bounded (inversePoint N) one N := inverse_bound N hN
  have mean : Γ ⊢[PRAAx] distanceBounded
      (polynomialMean C S (pairT w m) N) (polynomialMean C S (pairT v m) N) (one*(N*B)) (N*D) :=
    distance_mul_left hN hD inv summed
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hN hD) hD
    (le_congr (by dsimp only [B]; ipra_ring) (.eqRefl _) (le_refl _)) mean

/-- A paid orbit gives the original polynomial's distance bound with
three quarter-sized error allowances. The degree only determines the
orbit depth and the precision used in its finite realization. -/
theorem evaluation_distance_paid (C d w v M A D E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcap : Γ ⊢[PRAAx] unitCircleCap C M)
    (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hv : Γ ⊢[PRAAx] bounded v (num 14) (num 15))
    (hclose : Γ ⊢[PRAAx] distanceBounded w v A D)
    (paid : Γ ⊢[PRAAx] le ((M*(num 225*A))*(num 4*E)) D) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C w) (evaluate C v) one E := by
  let B := num 4*E
  let k := binaryLength B
  let W := paidMean C d w k
  let V := paidMean C d v k
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hE
  have hk : Γ ⊢[PRAAx] le B (unit k) := (binary_length_correct B).andE₁
  have unitdisk (z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 14) (num 15)) :
      Γ ⊢[PRAAx] bounded z one one :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 14)) (le_refl _) (by ipra_le 1) hz
  have app (z : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 14) (num 15)) :
      Γ ⊢[PRAAx] distanceBounded (paidMean C d z k) (evaluate C z) one B :=
    distance_radius_mono_den hB hk (paid_polynomial_mean C d z k hC (unitdisk z hz))
  have center : Γ ⊢[PRAAx] distanceBounded W V one B :=
    distance_radius_mono _ _ _ _ _ _ hD hB
      (le_congr (.eqRefl _) (one_mul D).eqSymm paid)
      (orbit_mean_distance C w v (depth d) (orbitPrecision d (precision C d k)) (succ d) M A D hD hcap hw hv hclose)
  have combined := distance_triangle_same (evaluate C w) W V one one B hB
    (distance_symmetric _ _ _ _ hB (app w hw)) center
  have final := distance_triangle_same (evaluate C w) V (evaluate C v) (one+one) one B hB combined (app v hv)
  exact distance_radius_mono _ _ _ _ _ _ hB hE (by dsimp only [B]; ipra_le sl (zero_le E)) final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyKernelDistance
