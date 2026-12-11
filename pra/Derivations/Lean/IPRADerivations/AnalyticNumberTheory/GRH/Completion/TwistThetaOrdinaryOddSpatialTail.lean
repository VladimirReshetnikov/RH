import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodizationTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalTruncation

/-! A fixed positive head controls the spatial conductor sum at every
larger periodization height with the same Gaussian observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierOddPeriodization (period)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost periodization_tail)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFubini (columnSumBody)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open TwistThetaOrdinaryOddSpatialFold (matrix params subst_params residueSum residue_row)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaCandidateReadback (primeCharacter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Truncating each residue period to a common head costs a single
uniform first-moment tail per residue. -/
theorem residue_tail (p c d P N L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (residueSum p c d P (N+L)) (residueSum p c d P N)
      (P*(num 48*(d*d))) ((c*c)*N) := by
  let x := params p c d P
  let f := columnSumBody matrix
  have hD := positive_product (Γ := Γ) (c*c) N (positive_product _ _ hc hc) hN
  refine qsum_distance_bounded f f P (pairT (N+L) x) (pairT N x) (num 48*(d*d)) ((c*c)*N) hD ?_
  ipra_enter [hr] with [hP, hc, hd, hN, hour] using [Syn.shift, x, subst_params, subst_pairT, subst_clockCost,
    subst_unit, PTm.subst_add, PTm.subst_mul]
  ipra_scope r sh Δ
  have dPos := positive_product (Γ := Δ) (sh c*sh c) (sh N) (positive_product _ _ hc hc) hN
  have tail := periodization_tail (sh p) (sh c) (sh d) (sh P) r (sh N) (sh L) hP hc hd hN (le_of_lt hr) hour
  have raw := distance_mul_left_one dPos (character_unit (sh P) r) tail
  exact distance_congr (residue_row (sh p) (sh c) (sh d) (sh P) (sh N+sh L) r).eqSymm
    (residue_row (sh p) (sh c) (sh d) (sh P) (sh N) r).eqSymm (one_mul _) (.eqRefl _) raw

theorem scaled_residue_tail (p c d P N L U V T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (width : Γ ⊢[PRAAx] le U (T*V)) (hour : Γ ⊢[PRAAx] le (clockCost c (N+L)) (unit p)) :
    let s := fraction (P*U) V
    Γ ⊢[PRAAx] distanceBounded (qmul s (residueSum p c d P (N+L))) (qmul s (residueSum p c d P N))
      ((P*T)*(P*(num 48*(d*d)))) ((c*c)*N) := by
  intro s
  have hD := positive_product (Γ := Γ) (c*c) N (positive_product _ _ hc hc) hN
  have cap : Γ ⊢[PRAAx] le (P*U) ((P*T)*V) :=
    le_congr (.eqRefl _) (mul_assoc P T V).eqSymm (mul_le_mul_left P width)
  exact distance_mul_left_one hD (fraction_bound (P*U) V (P*T) hV cap)
    (residue_tail p c d P N L hP hc hd hN hour)

#print axioms scaled_residue_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSpatialTail
