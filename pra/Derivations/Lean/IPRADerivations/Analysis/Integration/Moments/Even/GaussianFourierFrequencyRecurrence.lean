import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyGrid
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierRealFrequencyDrift

/-! Combining the finite frequency derivative with the first-moment
identity gives the real Gaussian frequency recurrence on one immutable
spatial grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFrequencyRecurrence

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierFrequencyGrid (finite_frequency_increment rowError rowDenominator)
open GaussianFourierMomentGrid (zeroMoment firstMoment)
open GaussianFourierMomentSolve (first_moment_near)
open GaussianFourierPhasePoint (point point_bound point_negate)
open GaussianFourierRealFrequencyDrift (real_frequency_drift)
open GaussianNameArithmetic (sum_distance)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical qadd qmul positive_product qmul_canonical)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left multiplication_difference)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr qmul_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open GaussianReconstructionRoots (difference_chain distance_triangle)
open QSumTactics (qsum_qsub_qadd_shuffle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mass (p R k b a C E N c d : PTm n) : PTm n :=
  qadd (zeroMoment false p R k b a C E N c d) (zeroMoment true p R k b a C E N c d)

def moment (p R k b a C E N c d : PTm n) : PTm n :=
  qsub (firstMoment false p R k b a C E N c d) (firstMoment true p R k b a C E N c d)

private theorem combine_signs (v w Z Y : PTm n) (h : Γ ⊢[PRAAx] qnegative v ≐ w) :
    Γ ⊢[PRAAx] qadd (qmul v Z) (qmul w Y) ≐ qmul v (qsub Z Y) := by
  have neg : Γ ⊢[PRAAx] qmul w Y ≐ qnegative (qmul v Y) :=
    (qmul_congr (h.eqSymm.eqTrans (negative_as_minusOne v)) (.eqRefl Y)).eqTrans
      ((qmul_associative minusOne v Y).eqTrans (negative_as_minusOne _).eqSymm)
  exact (qadd_congr (.eqRefl _) neg).eqTrans (multiplication_difference v Z Y)

set_option maxHeartbeats 900000 in
private theorem bilateral_frequency_increment (p R k e b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le ((k+e)*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (e*(a+C)) (b*E)) :
    let B := E*N
    let H := b*B
    let M := (a+C)*N
    Γ ⊢[PRAAx] distanceBounded (qsub (mass p R (k+e) b a C E N c d) (mass p R k b a C E N c d))
      (qmul (point false e b) (moment p R k b a C E N c d))
      (two*(C*(N*rowError p R e M H))) (B*rowDenominator p H) := by
  intro B H M
  have hB := positive_product (Γ := Γ) E N hE hN
  have hH := positive_product (Γ := Γ) b B hb hB
  have den : Γ ⊢[PRAAx] le one (B*rowDenominator p H) :=
    positive_product _ _ hB (positive_product _ _ (positive_product _ _ hH hH) (unit_positive p))
  have forward := finite_frequency_increment false p R k e b a C E N c d hR hb ha hE hN hc hd cap small
  have backward := finite_frequency_increment true p R k e b a C E N c d hR hb ha hE hN hc hd cap small
  let positiveNext := zeroMoment false p R (k+e) b a C E N c d
  let positiveNow := zeroMoment false p R k b a C E N c d
  let negativeNext := zeroMoment true p R (k+e) b a C E N c d
  let negativeNow := zeroMoment true p R k b a C E N c d
  have read := qsum_qsub_qadd_shuffle (Γ := Γ) positiveNext negativeNext positiveNow negativeNow
  have combine := combine_signs _ _ (firstMoment false p R k b a C E N c d)
     (firstMoment true p R k b a C E N c d) (point_negate e b hb)
  exact distance_congr read.eqSymm combine (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ den forward backward)

private theorem from_difference (u v a C D : PTm n) (hv : Γ ⊢[PRAAx] canonical v)
    (h : Γ ⊢[PRAAx] distanceBounded (qsub u v) (qmul v a) C D) :
    Γ ⊢[PRAAx] distanceBounded u (qmul v (qadd qone a)) C D := by
  let w := qmul v a
  let t := qadd v w
  have step : Γ ⊢[PRAAx] qmul v (qadd qone a) ≐ t :=
    (qmul_add v qone a).eqTrans (qadd_congr (qmul_one_right v hv) (.eqRefl w))
  have drift : Γ ⊢[PRAAx] qsub t v ≐ w := qadd_sub_cancel v w (qmul_canonical _ _)
  have inc : Γ ⊢[PRAAx] qsub u v ≐ qadd w (qsub u t) :=
    (difference_chain u t v).eqSymm.eqTrans
      ((qadd_congr (.eqRefl _) drift).eqTrans (qadd_commutative (qsub u t) w))
  have residual := (qsub_congr inc (.eqRefl w)).eqTrans (qadd_sub_cancel w (qsub u t) (qsub_canonical _ _))
  exact bound_congr (residual.eqTrans (qsub_congr (.eqRefl u) step.eqSymm)) (.eqRefl _) (.eqRefl _) h

/-- On one fixed spatial grid the bilateral mass obeys the real
Gaussian recurrence to the sum of the frequency-discretization error
and the independently bounded spatial first-moment residual. -/
theorem frequency_recurrence (s p R k e b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le ((k+e)*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (e*(a+C)) (b*E))
    (residual : Γ ⊢[PRAAx] bounded
      (qadd (qmul (point false k b) (mass p R k b a C E N c d))
        (qmul (decayPoint (two*c) d) (moment p R k b a C E N c d))) one (unit s)) :
    let B := E*N
    let H := b*B
    let M := (a+C)*N
    let K := B*rowDenominator p H
    let D := b*((two*c)*unit s)
    let V := mass p R k b a C E N c d
    Γ ⊢[PRAAx] distanceBounded (mass p R (k+e) b a C E N c d)
      (qmul V (qadd qone (decayPoint (d*e*k) ((two*c)*(b*b)))))
      (two*(C*(N*rowError p R e M H))*D+(e*d)*K) (K*D) := by
  intro B H M K D V
  let V' := mass p R (k+e) b a C E N c d
  let w := point false e b
  let scale := fraction d (two*c)
  let drift := decayPoint (d*e*k) ((two*c)*(b*b))
  have hS := unit_positive (Γ := Γ) s
  have hB := positive_product (Γ := Γ) E N hE hN
  have hH := positive_product (Γ := Γ) b B hb hB
  have hK : Γ ⊢[PRAAx] le one K :=
    positive_product _ _ hB (positive_product _ _ (positive_product _ _ hH hH) (unit_positive p))
  have hSlope := positive_product (Γ := Γ) _ _ (positive_product _ _ Common.one_le_two hc) hS
  have hD := positive_product (Γ := Γ) b ((two*c)*unit s) hb hSlope
  have update := bilateral_frequency_increment p R k e b a C E N c d hR hb ha hE hN hc hd cap small
  have solved := first_moment_near k b c d V (moment p R k b a C E N c d) one (unit s) hc hd hS residual
  have wBound := point_bound false e b e b hb hb (le_congr (mul_comm e b) (.eqRefl _) (le_refl (e*b)))
  have after := distance_mul_left hb hSlope wBound solved
  have real : Γ ⊢[PRAAx] qmul w (qmul (qmul scale (point false k b)) V) ≐ qmul V drift :=
    (qmul_associative w (qmul scale (point false k b)) V).eqSymm.eqTrans
      ((qmul_congr (real_frequency_drift k e b c d hb hc hd) (.eqRefl V)).eqTrans (qmul_commutative drift V))
  have actual := distance_congr (.eqRefl _) real (congrMul (.eqRefl e) (Common.mul_one_right d)) (.eqRefl D) after
  have both := distance_triangle _ _ _ _ K _ D hK hD update actual
  exact from_difference V' V drift _ _ (GaussianRationalHorner.qadd_canonical _ _) both

#print axioms frequency_recurrence

end LeanProofs.IPRA.Analysis.GaussianFourierFrequencyRecurrence
