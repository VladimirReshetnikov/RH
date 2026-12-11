import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentGrid

/-! Combining reflected grids gives the finite bilateral Gaussian
integration-by-parts identity. The four actual endpoint values remain
visible, so the outer tails and the central seam can be controlled. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierBilateralGrid

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierGridRate (panels precision intercept curvature rounding excess_clock_fourier_integration_by_parts)
open GaussianFourierGridTelescope (gridData gridBody)
open GaussianFourierMomentGrid (zeroMoment firstMoment scheduled_fourier_moments derivative_sum_moments)
open GaussianFourierPhasePoint (point point_negate)
open GaussianNamedDifference (difference_distance)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open MetricTactics (qnegative_congr)
open QSumTactics (qsum_qsub_qadd_shuffle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def endpoint (negative : Bool) (p R k b a C E N c d : PTm n) : PTm n :=
  let x := gridData p R k b a C E N c d
  let f := gridBody false negative
  qsub (inst2 f N x) (inst2 f zero x)

private theorem two_phases (k b Z Y : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qsub (qmul (point false k b) Z) (qmul (point true k b) Y) ≐
      qmul (point false k b) (qadd Z Y) := by
  let v := point false k b
  have changeSign : Γ ⊢[PRAAx] qmul (point true k b) Y ≐ qnegative (qmul v Y) :=
    (qmul_congr (point_negate k b hb).eqSymm (.eqRefl Y)).eqTrans
      ((qmul_congr (negative_as_minusOne v) (.eqRefl Y)).eqTrans
        ((qmul_associative _ _ _).eqTrans (negative_as_minusOne (qmul v Y)).eqSymm))
  exact (qsub_congr (.eqRefl _) changeSign).eqTrans
    ((qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution _ (qmul_canonical _ _))).eqTrans
      (qmul_add v Z Y).eqSymm)

private theorem subtract_drifts (k b c d Z Y M L : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let α := decayPoint (two*c) d
    Γ ⊢[PRAAx] qsub (qadd (qmul (point false k b) Z) (qmul α M))
      (qadd (qmul (point true k b) Y) (qmul α L)) ≐
      qadd (qmul (point false k b) (qadd Z Y)) (qmul α (qsub M L)) := by
  intro α
  refine (qsum_qsub_qadd_shuffle _ _ _ _).eqTrans ?_
  exact qadd_congr (two_phases k b Z Y hb) (multiplication_difference α M L)

/-- On the common prescribed finite grid, the reflected endpoint
difference agrees with the zero-moment sum and first-moment difference.
The two omitted endpoint gaps can be bounded separately. -/
theorem bilateral_fourier_moments (s R k b a C E c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (hC : Γ ⊢[PRAAx] le one C)
    (hE : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E))) :
    let N := panels s R k b a C E c d
    let p := precision s R N
    let prop := qsub (endpoint false p R k b a C E N c d) (endpoint true p R k b a C E N c d)
    let mass := qadd (zeroMoment false p R k b a C E N c d) (zeroMoment true p R k b a C E N c d)
    let first := qsub (firstMoment false p R k b a C E N c d) (firstMoment true p R k b a C E N c d)
    Γ ⊢[PRAAx] distanceBounded prop (qadd (qmul (point false k b) mass) (qmul (decayPoint (two*c) d) first))
      two (unit s) := by
  intro N p prop mass first
  have positive := scheduled_fourier_moments false s R k b a C E c d hR hb ha hC hE hc hd phaseCap
  have reflected := scheduled_fourier_moments true s R k b a C E c d hR hb ha hC hE hc hd phaseCap
  have raw := difference_distance _ _ _ _ one one (unit s) (unit_positive s) positive reflected
  have drift := subtract_drifts k b c d (zeroMoment false p R k b a C E N c d) (zeroMoment true p R k b a C E N c d)
    (firstMoment false p R k b a C E N c d) (firstMoment true p R k b a C E N c d) hb
  exact distance_congr (.eqRefl _) drift (by ipra_ring) (.eqRefl _) raw

/-- The bilateral moment comparison also permits an independently
funded shared spatial mesh and observation clock. -/
theorem excess_clock_bilateral_moments (s p R k b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (c*(C*(intercept a C*N))) (d*((E*N)*(E*N))))
    (phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*(E*N)))
    (mesh : Γ ⊢[PRAAx] le (curvature R k b a C E c d*unit (succ s)) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ s)) (unit p)) :
    let prop := qsub (endpoint false p R k b a C E N c d) (endpoint true p R k b a C E N c d)
    let mass := qadd (zeroMoment false p R k b a C E N c d) (zeroMoment true p R k b a C E N c d)
    let first := qsub (firstMoment false p R k b a C E N c d) (firstMoment true p R k b a C E N c d)
    Γ ⊢[PRAAx] distanceBounded prop (qadd (qmul (point false k b) mass) (qmul (decayPoint (two*c) d) first))
      two (unit s) := by
  intro prop mass first
  have hB := positive_product (Γ := Γ) E N hE hN
  have positive := excess_clock_fourier_integration_by_parts false s p R k b a C E N c d
    hR hb ha hC hE hN hc hd phaseCap small phaseSmall mesh clock
  have reflected := excess_clock_fourier_integration_by_parts true s p R k b a C E N c d
    hR hb ha hC hE hN hc hd phaseCap small phaseSmall mesh clock
  have nearPos := distance_congr (.eqRefl _) (derivative_sum_moments false p R k b a C E N c d hB hb hd)
    (.eqRefl _) (.eqRefl _) positive
  have nearNeg := distance_congr (.eqRefl _) (derivative_sum_moments true p R k b a C E N c d hB hb hd)
    (.eqRefl _) (.eqRefl _) reflected
  have raw := difference_distance _ _ _ _ one one (unit s) (unit_positive s) nearPos nearNeg
  have drift := subtract_drifts k b c d (zeroMoment false p R k b a C E N c d) (zeroMoment true p R k b a C E N c d)
    (firstMoment false p R k b a C E N c d) (firstMoment true p R k b a C E N c d) hb
  exact distance_congr (.eqRefl _) drift (by ipra_ring) (.eqRefl _) raw

#print axioms bilateral_fourier_moments
#print axioms excess_clock_bilateral_moments

end LeanProofs.IPRA.Analysis.GaussianFourierBilateralGrid
