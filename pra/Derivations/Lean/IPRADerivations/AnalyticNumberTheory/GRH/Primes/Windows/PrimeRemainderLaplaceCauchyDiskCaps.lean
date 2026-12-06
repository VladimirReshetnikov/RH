import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCauchyScaledCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyMomentCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCauchyPolynomialDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBuffer

/-! The radius-four germ bound and radius-one-eighth defect bound give
the two original Cauchy payments on the actual finite Laplace moments. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCauchyDiskCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCoefficientL1 (subCoefficients)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalHorner (canonical evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderCauchyPolynomialDifference (difference_length difference_coefficient difference_evaluation)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle unitCircle subst_unitCircle coefficient_bound)
open PrimeRemainderLaplaceCauchyMomentCaps (estimates estimatesAt cauchy_caps_from_coefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_at subst_buffer)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyCaps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def defectCircle (F C t A B : PTm n) : Fm PTm n := .all
  (unitCircle (var 0) ⟶
    distanceBounded (evaluate (Syn.shift F) (qmul (Syn.shift t) (var 0)))
      (evaluate (Syn.shift C) (qmul (Syn.shift t) (var 0))) (Syn.shift A) (Syn.shift B))
ipra_subst defectCircle [Syn.shift_subst,Syn.subst_shift]

def canonicalCoefficients (C d J : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶ canonical (coefficient (Syn.shift C) (Syn.shift d) (var 0)))
ipra_subst canonicalCoefficients [Syn.shift_subst,Syn.subst_shift]

private theorem difference_circle (F C d t A B : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (h : Γ ⊢[PRAAx] defectCircle F C t A B) :
    Γ ⊢[PRAAx] evaluatedCircle (subCoefficients F C (succ d)) t A B := by
  refine .allI (.impI ?_)
  let z : PTm (n+1) := var 0
  let Δ := unitCircle z :: Γ.map Fm.shift
  let U := Syn.shift F
  let V := Syn.shift C
  let D := Syn.shift d
  let w := qmul (Syn.shift t) z
  let A' := Syn.shift A
  let B' := Syn.shift B
  have df : Δ ⊢[PRAAx] length U ≐ succ D := by
    simpa [Δ,U,D,Fm.shift,Syn.shift] using hF.shift.wk
  have dc : Δ ⊢[PRAAx] length V ≐ succ D := by
    simpa [Δ,V,D,Fm.shift,Syn.shift] using hC.shift.wk
  have hdist : Δ ⊢[PRAAx] distanceBounded (evaluate U w) (evaluate V w) A' B' :=
    h.allOpen.wk.impE Prf.hyp0
  have cap : Δ ⊢[PRAAx] bounded (evaluate (subCoefficients U V (succ D)) w) A' B' :=
    bound_congr (difference_evaluation U V D w df dc).eqSymm (.eqRefl _) (.eqRefl _) hdist
  simpa only [Δ,z,U,V,D,w,A',B',Syn.shift,GaussianCoefficientL1.subst_subCoefficients,PTm.subst_succ] using cap

private theorem four_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 4) j ≐ unit (two*j) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  exact (congrAp2 powF (.eqRefl _) four.eqSymm).eqTrans (pw_pow two two j)

private theorem eight_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 8) j ≐ unit (num 3*j) := by
  have four : Γ ⊢[PRAAx] pw two two ≐ num 4 := (Common.pw_two two).eqTrans (by ipra_ring)
  have eight : Γ ⊢[PRAAx] pw two (num 3) ≐ num 8 :=
    (pw_succ two two).eqTrans ((congrMul four (.eqRefl two)).eqTrans (by ipra_ring))
  exact (congrAp2 powF (.eqRefl _) eight.eqSymm).eqTrans (pw_pow two (num 3) j)

private theorem one_order (F C d j B p : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ d)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (hc : Γ ⊢[PRAAx] canonical (coefficient C d j))
    (large : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 4) one) B one)
    (small : Γ ⊢[PRAAx] defectCircle F C (radiusPoint one (num 8)) one (unit p)) :
    Γ ⊢[PRAAx] bounded (coefficient C d j) B (unit (two*j)) ⋏
      distanceBounded (coefficient F d j) (coefficient C d j) (unit (num 3*j)) (unit p) := by
  have out := coefficient_bound C d j (num 4) one B one hC hj hc (Common.one_le_succ (num 3))
    (le_refl one) (le_refl one) large
  have largeRead : Γ ⊢[PRAAx] pw (num 4) j*one ≐ unit (two*j) :=
    (Common.mul_one_right _).eqTrans (four_power j)
  have hc₀ : Γ ⊢[PRAAx] pw (one : PTm n) j ≐ one := LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j
  have largeResult := bound_congr (.eqRefl _) ((congrMul hc₀ (.eqRefl B)).eqTrans (one_mul B)) largeRead out
  let E := subCoefficients F C (succ d)
  have dRead := difference_coefficient (Γ := Γ) F C d j
  have can := GaussianRationalHorner.canonical_congr dRead (qsub_canonical (coefficient F d j) (coefficient C d j))
  have inside := coefficient_bound E d j one (num 8) one (unit p) (difference_length F C d) hj can
    (le_refl one) (Common.one_le_succ (num 7)) (unit_positive p) (difference_circle F C d _ _ _ hF hC small)
  have smallResult := bound_congr dRead ((Common.mul_one_right _).eqTrans (eight_power j))
    ((congrMul hc₀ (.eqRefl _)).eqTrans (one_mul _)) inside
  exact .andI largeResult smallResult

/-- The exact finite Laplace step now takes two finite disk comparisons
with the reference germ polynomial, at the original eight-to-one and
one-to-four radii of the normalized leftward coordinate. -/
theorem caps_from_disk_comparisons (weight argument : PTm 2) (N J x C d B p : PTm n)
    (hd : Γ ⊢[PRAAx] le J (succ d)) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d J)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (large : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (num 4) one) B one)
    (small : Γ ⊢[PRAAx] defectCircle (buffer weight argument d N x) C (radiusPoint one (num 8)) one (unit p)) :
    Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p := by
  apply cauchy_caps_from_coefficients weight argument N J x C d B p hw ha
  unfold estimates
  ipra_enter [j] with [hd,hC,large,small] using
    [PrimeRemainderCauchyScaledCircle.subst_evaluatedCircle,subst_defectCircle,subst_length,subst_radiusPoint,
      GaussianCoefficientNameBounds.subst_unit,subst_buffer,PTm.subst_num]
  let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
  let D := Syn.shift d
  let R := Syn.shift C
  let F := buffer weight argument D (Syn.shift N) (Syn.shift x)
  let i : PTm (n+1) := var 0
  have live : Δ ⊢[PRAAx] lt i (succ D) := lt_of_lt_of_le j hd
  have can : Δ ⊢[PRAAx] canonical (coefficient R D i) := hcan.allOpen.wk.impE j
  have est := one_order F R D i (Syn.shift B) (Syn.shift p) (buffer_length weight argument D _ _) hC live can large small
  exact .andI est.andE₁ (GaussianRationalDistanceOrder.distance_congr
    (coefficient_at weight argument D (Syn.shift N) (Syn.shift x) i live) (.eqRefl _) (.eqRefl _) (.eqRefl _) est.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCauchyDiskCaps
