import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianDyadicOrbitTotal
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Approximating conjugate samples on a shared circle

A polynomial can approximate the values at zero and at the grid
points with an error of A/Q at each point. A separate comparison
controls the contribution of the positive powers. The three errors
are added before dividing by the sample count. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCircularMean
  (evaluationBody evaluation_at)
open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianFiniteSumSquaredNorm (timesCount count_point count_distance)
open GaussianRationalConjugation (point point_congr point_mul point_distance subst_point)
open GaussianRationalConjugationFiniteOperations (pointBody point_sum point_body_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qzero subst_evaluate subst_qzero)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRealPoints (point_naturalPoint)
open QSumTactics (qsum_distance_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C d k t A Q x w : PTm n} {f : PTm 2}

theorem point_count (N z : PTm n) :
    Γ ⊢[PRAAx] point (timesCount N z) ≐ timesCount N (point z) := by
  unfold timesCount
  refine (point_mul _ _).eqTrans (qmul_congr ?_ (.eqRefl _))
  exact (point_congr (count_point N)).eqTrans ((point_naturalPoint N).eqTrans
    (count_point N).eqSymm)

def circleApprox (f : PTm 2) (C d k t x w A Q : PTm n) :=
  (length C ≐ succ d) ⋏
    distanceBounded w (point (evaluate C qzero)) A Q ⋏
    Fm.all (lt (var 0) (unit (succ (Syn.shift k))) ⟶
      distanceBounded (point (evaluate (Syn.shift C) (entry (circleRows (Syn.shift k) (Syn.shift t)) (var 0))))
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift Q))

ipra_subst circleApprox [Syn.shift_subst,Syn.subst_shift,subst_length,PTm.subst_succ,
  subst_unit,subst_distanceBounded,subst_point,
  subst_evaluate,subst_qzero,subst_entry,subst_circleRows,subst_inst2]

theorem conjugate_total (hlen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hd : Γ ⊢[PRAAx] lt d (unit (succ k)))
    (hf : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (timesCount (unit (succ k)) (point (evaluate C qzero)))
      (sum (pointBody evaluationBody) (unit (succ k)) (pairT C (circleRows k t)))
      (orbitLoss C d k) (unit t) :=
  distance_congr (point_count (unit (succ k)) (evaluate C qzero))
    (point_sum evaluationBody (unit (succ k)) (pairT C (circleRows k t))) (.eqRefl _) (.eqRefl _)
    (point_distance _ _ _ _ (unit_positive t) (dyadic_total C d k t hlen hd hf))

private theorem sample_total (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] circleApprox f C d k t x w A Q) :
    let N := unit (succ k)
    Γ ⊢[PRAAx] distanceBounded
      (sum (pointBody evaluationBody) N (pairT C (circleRows k t))) (sum f N x) (N*A) Q := by
  dsimp only
  refine qsum_distance_bounded (pointBody evaluationBody) f _ _ _ _ _ hq ?_
  ipra_enter [hi] using [subst_distanceBounded,subst_inst2,subst_pairT,subst_circleRows,
    subst_unit,PTm.subst_succ]
  rw [point_body_at]
  have e := evaluation_at (Γ := lt (var 0) (unit (succ (Syn.shift k))) :: Γ.map Fm.shift)
    (Syn.shift C) (circleRows (Syn.shift k) (Syn.shift t)) (var 0)
  exact distance_congr (point_congr e).eqSymm (.eqRefl _) (.eqRefl _)
    (.eqRefl _) (h.andE₂.andE₂.allOpen.wk.impE hi)

theorem approximation_total (hq : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] lt d (unit (succ k)))
    (hf : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit t))
    (loss : Γ ⊢[PRAAx] le (orbitLoss C d k * Q) (unit (succ k)*A*unit t))
    (h : Γ ⊢[PRAAx] circleApprox f C d k t x w A Q) :
    let N := unit (succ k)
    Γ ⊢[PRAAx] distanceBounded (timesCount N w) (sum f N x) (N*(num 3*A)) Q := by
  intro N
  have first := count_distance N hq h.andE₂.andE₁
  have second := distance_radius_mono _ _ (orbitLoss C d k) (unit t) (N*A) Q
    (unit_positive t) hq loss (conjugate_total (C := C) h.andE₁ hd hf)
  have last := sample_total hq h
  have endError := distance_triangle_same _ _ _ (N*A) (N*A) Q hq second last
  have total := distance_triangle_same _ _ _ (N*A) (N*A+N*A) Q hq first endError
  have three : Γ ⊢[PRAAx] N*A+(N*A+N*A) ≐ N*(num 3*A) := by ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) three (.eqRefl _) total

#print axioms point_count
#print axioms conjugate_total
#print axioms approximation_total

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
