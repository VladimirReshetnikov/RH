import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealMean
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitivePascal

/-! Factor the single principal row out of the actual augmented mean.
The other rows retain their original progression and twist indices. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerMeanRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_numerator_norm radius_represents)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianNamedDifference (difference_distance negative_distance)
open GaussianNameArithmetic (sum_difference sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_succ)
open GaussianRationalHorner (qadd qadd_canonical qmul qzero)
open GaussianRationalLowerBounds (inverse_bound lower lower_from_representation)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone_canonical qsub_congr reverse_difference)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GeneratedExponentTables (count subst_count)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalRealLogDerivative (logDerivative)
open PrimeRemainderRealMean (observation)
open PrimeRemainderRealMeanRows
  (base_principal base_retained parameters principal retained row_at rowBody subst_parameters)
open PrimeRemainderTwistOrdinal (table)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedRows (s q d b g : PTm n) : PTm n :=
  sum rowBody (count q) (parameters s zero q d zero b g)

def finalTwist (s q d b g : PTm n) : PTm n :=
  retained s (q*d) (entry (table q d) (count q)) b g

def withPrincipal (s q d b g P : PTm n) : PTm n :=
  quotient (qsub (qadd (retainedRows s q d b g) (qsub P (finalTwist s q d b g))) qone)
    (naturalPoint (phi q))

def strictRightEulerMean (s q d b g E : PTm n) : PTm n :=
  quotient (qadd (retainedRows s q d b g) (qsub E (finalTwist s q d b g))) (naturalPoint (phi q))

def poleAndConstant (q b g : PTm n) : PTm n :=
  quotient (qadd (radiusPoint b g) qone) (naturalPoint (phi q))

private theorem read_retained_prefix (s u q d J b g : PTm n) :
    Γ ⊢[PRAAx] sum rowBody (count q) (parameters s u q d J b g) ≐ retainedRows s q d b g := by
  refine GaussianRationalFiniteSum.sum_congr_bounded rowBody rowBody (count q) _ _ (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (count q)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (count (sh q)) := by
    have hi : Δ ⊢[PRAAx] lt i (sh (count q)) := Prf.hyp0
    simpa only [sh,Syn.shift,subst_count] using hi
  have read (u J : PTm (n+1)) : Δ ⊢[PRAAx]
      inst2 rowBody i (parameters (sh s) u (sh q) (sh d) J (sh b) (sh g)) ≐
        qsub (retained (sh s) (sh q) i (sh b) (sh g))
          (retained (sh s) (sh q*sh d) (entry (table (sh q) (sh d)) i) (sh b) (sh g)) :=
    (row_at (sh s) u (sh q) (sh d) J (sh b) (sh g) i).eqTrans
      (qsub_congr (base_retained (sh s) u (sh q) i J (sh b) (sh g) hi) (.eqRefl _))
  simpa only [Δ,i,sh,Syn.shift,subst_parameters,PTm.subst_zero] using
    (read (sh u) (sh J)).eqTrans (read zero zero).eqSymm

/-- The actual strict-right mean has exactly one principal row. -/
theorem observation_split (s u q d J b g : PTm n) :
    Γ ⊢[PRAAx] observation s u q d J b g ≐ withPrincipal s q d b g (principal u q J b g) := by
  let N := count q
  let x := parameters s u q d J b g
  have tail : Γ ⊢[PRAAx] inst2 rowBody N x ≐ qsub (principal u q J b g) (finalTwist s q d b g) :=
    (row_at s u q d J b g N).eqTrans
      (qsub_congr (base_principal s u q N J b g (.eqRefl N)) (.eqRefl _))
  exact qmul_congr (qsub_congr ((GaussianRationalFiniteSum.sum_succ rowBody N x).eqTrans
    (qadd_congr (read_retained_prefix s u q d J b g) tail)) (.eqRefl _)) (.eqRefl _)

/-- The positive Euler operand gives the exact common pole and one
subtraction outside the normalized strict-right finite character fold. -/
theorem with_principal_euler (s q d b g E : PTm n) :
    Γ ⊢[PRAAx] withPrincipal s q d b g (qsub E (radiusPoint b g)) ≐
      qsub (strictRightEulerMean s q d b g E) (poleAndConstant q b g) := by
  let R := retainedRows s q d b g
  let T := finalTwist s q d b g
  let P := radiusPoint b g
  let C := qadd R (qsub E T)
  let V := naturalPoint (phi q)
  have swap : Γ ⊢[PRAAx] qsub (qsub E P) T ≐ qsub (qsub E T) P :=
    (qadd_associative E (qnegative P) (qnegative T)).eqTrans
      ((qadd_congr (.eqRefl E) (qadd_commutative (qnegative P) (qnegative T))).eqTrans
        (qadd_associative E (qnegative T) (qnegative P)).eqSymm)
  have group : Γ ⊢[PRAAx] qadd R (qsub (qsub E P) T) ≐ qsub C P :=
    (qadd_congr (.eqRefl R) swap).eqTrans (qadd_associative R (qsub E T) (qnegative P)).eqSymm
  have correction : Γ ⊢[PRAAx] qsub C (qadd P qone) ≐ qsub (qsub C P) qone :=
    (qsub_congr (qadd_zero_right C (qadd_canonical _ _)).eqSymm (.eqRefl _)).eqTrans
      ((sum_difference C P qzero qone).eqTrans
        (qadd_congr (.eqRefl _) ((reverse_difference qone qzero).eqTrans
          (GaussianInverseBinomialRows.negative_congr (qsub_zero_right qone qone_canonical)))))
  exact (qmul_congr ((qsub_congr group (.eqRefl _)).eqTrans correction.eqSymm) (.eqRefl _)).eqTrans
    (right_product_difference C (qadd P qone) (reciprocal V))

private theorem normalizer_bound (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (reciprocal (naturalPoint (phi q))) one one := by
  let P := phi q
  let V := naturalPoint P
  have hphi : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have floor : Γ ⊢[PRAAx] lower V one one :=
    lower_from_representation V (radiusNumerator P) one one one (le_refl _) (le_refl _)
      (radius_represents P one (le_refl _))
      (le_congr (by ipra_ring) ((radius_numerator_norm P).eqSymm.eqTrans (by ipra_ring))
        (Common.mul_le_mul hphi hphi))
  exact inverse_bound V one one (le_refl _) (le_refl _) floor

/-- Replace the only principal report by its cofinal Euler operand.
The twisted final row and every retained row are exactly unchanged. -/
theorem observation_against_euler_operand (s u q d J b g E A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (logDerivative q J (reportStage q J u) (b+g) b)
      (qsub (radiusPoint b g) E) A D) :
    Γ ⊢[PRAAx] distanceBounded (observation s u q d J b g)
      (qsub (strictRightEulerMean s q d b g E) (poleAndConstant q b g)) A D := by
  let R := retainedRows s q d b g
  let T := finalTwist s q d b g
  let P := principal u q J b g
  let Q := qsub E (radiusPoint b g)
  let V := reciprocal (naturalPoint (phi q))
  have neg : Γ ⊢[PRAAx] distanceBounded P Q A D :=
    distance_congr (.eqRefl _) (reverse_difference (radiusPoint b g) E).eqSymm (.eqRefl _) (.eqRefl _)
      (negative_distance _ _ _ _ hD h)
  have last := difference_distance P Q T T A zero D hD neg (distance_refl_zero T D hD)
  have total := sum_distance R R _ _ zero (A+zero) D hD (distance_refl_zero R D hD) last
  have num := difference_distance _ _ qone qone (zero+(A+zero)) zero D hD total (distance_refl_zero qone D hD)
  have scaled := distance_mul_left_one hD (normalizer_bound q hq) num
  exact distance_congr
    ((qmul_commutative V (qsub (qadd R (qsub P T)) qone)).eqTrans (observation_split s u q d J b g).eqSymm)
    ((qmul_commutative V (qsub (qadd R (qsub Q T)) qone)).eqTrans (with_principal_euler s q d b g E))
    (by ipra_ring) (.eqRefl _) scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerMeanRows
