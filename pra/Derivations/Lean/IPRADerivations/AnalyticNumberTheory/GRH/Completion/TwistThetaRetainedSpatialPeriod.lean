import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedNamedPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedSpatialWeight
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodization

/-! Comparison of the fixed frozen spatial period with the named
spatial period at every conductor residue. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded qsum_read_mul_left)
open TwistThetaGaussianUniformCoefficientBudget (spatialError coefficient_units_positive)
open TwistThetaNativeParitySign (paritySign)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare subst_numeratorSquare subst_denominatorSquare)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits)
open TwistThetaRetainedNamedPeriod (period pairEntry pairBody pair_at weightData subst_weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem positions (P K k r : PTm n) (hk : Γ ⊢[PRAAx] lt k K) (hr : Γ ⊢[PRAAx] lt r P) :
    Γ ⊢[PRAAx] le (k*P+r) (P*K) ⋏ le (monus (succ k*P) r) (P*K) := by
  have high : Γ ⊢[PRAAx] le (succ k*P) (P*K) :=
    le_congr (.eqRefl _) (mul_comm K P) (mul_le_mul_right P hk)
  exact .andI (le_trans (le_congr (.eqRefl _) (succ_mul k P).eqSymm (add_le_add_left (k*P) (le_of_lt hr))) high)
    (le_trans (Common.monus_le_self (succ k*P) r) high)

theorem even_at (p h q P K U V z r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hr : Γ ⊢[PRAAx] lt r P) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let E := spatialError p h q (U*(P*K)) z
    Γ ⊢[PRAAx] distanceBounded (GaussianFourierPeriodization.period p c d P K r)
      (period P K U V zero p z r) (K*(E+E)) (coefficientUnits p h q) := by
  intro c d E
  unfold GaussianFourierPeriodization.period period
  refine qsum_distance_bounded _ _ _ _ _ _ _ (coefficient_units_positive p h q) ?_
  ipra_enter [hk] with [hP, hV, hr] using [c, d, E, subst_numeratorSquare, subst_denominatorSquare,
    GaussianFourierPeriodization.subst_rowData, subst_weightData, subst_pairT,
    TwistThetaNamedGaussianBilateral.subst_spatialError, TwistThetaNamedGaussianBilateral.subst_coefficientUnits]
  ipra_scope k sh Δ shifting [p,h,q,P,K,U,V,z,r]
  ipra_rcases positions P' K' k r' hk hr as ⟨lo, hi⟩
  let a := k*P'+r'
  let b := monus (succ k*P') r'
  have first := TwistThetaNamedEvenCoefficient.spatial_at p' h' q' P' a U' V' (P'*K') z' hP hV lo
  have second := TwistThetaNamedEvenCoefficient.spatial_at p' h' q' P' b U' V' (P'*K') z' hP hV hi
  have left := GaussianFourierPeriodization.paired_at (Γ := Δ) p' (numeratorSquare h' P' U')
    (denominatorSquare h' V') P' k r'
  have right := pair_at (Γ := Δ) P' U' V' zero p' z' k r'
  have sign : Δ ⊢[PRAAx] paritySign (zero : PTm (n+1)) ≐ qone := sel_zero (.eqRefl _)
  have pos : Δ ⊢[PRAAx] pairEntry P' U' V' zero p' z' k r' ≐
      qadd (TwistThetaGaussianParityVariation.sample (a*U') V' zero z' p')
        (TwistThetaGaussianParityVariation.sample (b*U') V' zero z' p') := by
    ipra_gauss_eq with [sign] using [pairEntry, a, b]
  exact distance_congr left.eqSymm (right.eqTrans pos).eqSymm (.eqRefl _) (.eqRefl _)
    (qsum_distance_add_same (coefficient_units_positive p' h' q') first second)

theorem odd_at (p h q P K U V z r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V)
    (hr : Γ ⊢[PRAAx] lt r P) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let E := (P*K)*spatialError p h q (U*(P*K)) z
    Γ ⊢[PRAAx] distanceBounded
      (qmul (fraction (P*U) V) (GaussianFourierOddPeriodization.period p c d P K r))
      (period P K U V one p z r) (K*(E+E)) (coefficientUnits p h q) := by
  intro c d E
  let a := fraction (P*U) V
  let f := GaussianFourierOddPeriodization.pairedBody
  let x := GaussianFourierOddPeriodization.rowData p c d P r
  refine distance_congr (sum_multiply f a K x) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  unfold period
  refine qsum_distance_bounded _ _ _ _ _ _ _ (coefficient_units_positive p h q) ?_
  ipra_enter [hk] with [hP, hV, time, hr] using [c, d, E, x, a, subst_fraction, subst_numeratorSquare, subst_denominatorSquare,
    GaussianFourierOddPeriodization.subst_rowData, subst_weightData, subst_pairT,
    TwistThetaNamedGaussianBilateral.subst_spatialError, TwistThetaNamedGaussianBilateral.subst_coefficientUnits]
  ipra_scope k sh Δ shifting [p,h,q,P,K,U,V,z,r]
  ipra_rcases positions P' K' k r' hk hr as ⟨lo, hi⟩
  let i := k*P'+r'
  let j := monus (succ k*P') r'
  let c' := numeratorSquare h' P' U'
  let d' := denominatorSquare h' V'
  let u := GaussianFourierOddPeriodization.firstWeight p' i P' c' d'
  let v := GaussianFourierOddPeriodization.firstWeight p' j P' c' d'
  let w := fraction (P'*U') V'
  let X := TwistThetaGaussianParityVariation.sample (i*U') V' one z' p'
  let Y := TwistThetaGaussianParityVariation.sample (j*U') V' one z' p'
  have first := TwistThetaRetainedSpatialWeight.odd_at p' h' q' P' i U' V' (P'*K') z' hP hV time lo
  have second := TwistThetaRetainedSpatialWeight.odd_at p' h' q' P' j U' V' (P'*K') z' hP hV time hi
  have hD := coefficient_units_positive (Γ := Δ) p' h' q'
  have sign : Δ ⊢[PRAAx] paritySign (one : PTm (n+1)) ≐ GaussianRationalMatrixFiniteSums.minusOne := sel_one (.eqRefl _)
  have left := qsum_read_mul_left f w k (GaussianFourierOddPeriodization.rowData p' c' d' P' r')
    (GaussianFourierOddPeriodization.paired_at (Γ := Δ) p' c' d' P' k r')
  have expand : Δ ⊢[PRAAx] qmul w (qsub u v) ≐ qsub (qmul w u) (qmul w v) := by ipra_gauss_eq
  have right := pair_at (Γ := Δ) P' U' V' one p' z' k r'
  have neg : Δ ⊢[PRAAx] pairEntry P' U' V' one p' z' k r' ≐ qsub X Y := by
    ipra_gauss_eq with [sign] using [pairEntry, X, Y, i, j]
  have subtractLeft : Δ ⊢[PRAAx] qsub (qmul w u) (qmul w v) ≐
      qadd (qmul w u) (qnegative (qmul w v)) := by ipra_gauss_eq
  have subtractRight : Δ ⊢[PRAAx] qsub X Y ≐ qadd X (qnegative Y) := by ipra_gauss_eq
  have reflected := GaussianEulerExponentCompactBounds.negative_distance _ _ _ _ hD second
  exact distance_congr (left.eqTrans (expand.eqTrans subtractLeft)).eqSymm
    (right.eqTrans (neg.eqTrans subtractRight)).eqSymm (.eqRefl _) (.eqRefl _)
    (qsum_distance_add_same hD first reflected)

#print axioms even_at
#print axioms odd_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialPeriod
