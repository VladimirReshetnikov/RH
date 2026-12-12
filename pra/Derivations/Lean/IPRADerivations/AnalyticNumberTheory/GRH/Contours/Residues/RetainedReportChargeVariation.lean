import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportChargeOrder
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper

/-! Dyadic variation of the report's rounded precision-sixteen charge. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator denominator_positive)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact quotient transport of an integral increment across different native factorials. -/
theorem rounded_charge_increment (q j k v : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hjk : Γ ⊢[PRAAx] le j k)
    (interval : let N := chargeDenominator*chargeArgument q j
      let M := chargeDenominator*chargeArgument q k
      Γ ⊢[PRAAx] le (S M (fact M)) (S N (fact M)+v*fact M)) :
    Γ ⊢[PRAAx] le (chargeNumerator q k) (chargeNumerator q j+chargeDenominator*v) := by
  let Q : PTm n := chargeDenominator
  let N := Q*chargeArgument q j
  let M := Q*chargeArgument q k
  let F := fact N
  let G := fact M
  let B := S Q G
  let d := monus (S N F) (S Q F)
  let e := monus (S M G) (S Q G)
  let U := upperNumerator q j Q
  let V := upperNumerator q k Q
  let D := denominator q j Q
  let E := denominator q k Q
  let a := quo (Q*U) D
  let b := quo (Q*V) E
  have hQ : Γ ⊢[PRAAx] le one Q := by ipra_pos
  have hN : Γ ⊢[PRAAx] le Q N := by
    dsimp only [N, chargeArgument]
    ipra_le! with [hq]
  have hNM : Γ ⊢[PRAAx] le N M := by
    dsimp only [N, M, chargeArgument]
    ipra_le! with [hjk]
  have lo := eq_add_of_le (S_mono F hN)
  have hM : Γ ⊢[PRAAx] le Q M := by ipra_le! with [hN, hNM]
  have hi := eq_add_of_le (S_mono G hM)
  have scaleLo : Γ ⊢[PRAAx] F*S Q G ≐ G*S Q F := S_denom hN hNM
  have scaleHi : Γ ⊢[PRAAx] F*S N G ≐ G*S N F := S_denom (le_refl N) hNM
  have h1 : Γ ⊢[PRAAx] F*S M G ≐ F*e+F*B := by
    ipra_rw [hi]
    dsimp only [B]
    ipra_ring
  have h2 : Γ ⊢[PRAAx] F*S N G ≐ G*d+F*B := by
    ipra_rw [scaleHi, lo]
    dsimp only [B]
    ipra_rw [scaleLo]
    ipra_ring
  have gap : Γ ⊢[PRAAx] le (F*e) (G*d+v*(F*G)) :=
    le_of_add_le_add_right (c := F*B) (by ipra_le! with [mul_le_mul_left F interval, h1, h2])
  have cross : Γ ⊢[PRAAx] le (D*(Q*V)) (E*(Q*U)+(D*E)*(Q*v)) := by
    change Γ ⊢[PRAAx] le ((Q*F)*(Q*(Q*e+G))) ((Q*G)*(Q*(Q*d+F))+((Q*F)*(Q*G))*(Q*v))
    ipra_le! with [mul_le_mul_left (Q*Q*Q) gap]
  have hD := Common.pos_of_one_le (denominator_positive q j Q hQ)
  have hE := Common.pos_of_one_le (denominator_positive q k Q hQ)
  have hDE : Γ ⊢[PRAAx] lt ((D*E)*b) ((D*E)*succ (a+Q*v)) := by
    ipra_le! with [mul_le_mul_left D (Division.mul_quo_le (x := Q*V) hE), cross,
      Order.mul_lt_mul_left (Common.one_le_of_pos hE) (Division.lt_mul_succ_quo (x := Q*U) hD)]
  have quot := Order.lt_of_mul_lt_mul_left hDE
  change Γ ⊢[PRAAx] le (succ b) (succ a+Q*v)
  ipra_le! with [quot]

/-- Each doubling in height costs at most two units of the original charge. -/
theorem rounded_charge_dyadic_increment (q j k r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hjk : Γ ⊢[PRAAx] le j k) (height : Γ ⊢[PRAAx] le (k+num 8) (unit r*(j+num 8))) :
    Γ ⊢[PRAAx] le (chargeNumerator q k) (chargeNumerator q j+num 32*r) := by
  let Q : PTm n := chargeDenominator
  let N := Q*chargeArgument q j
  let M := Q*chargeArgument q k
  let F := fact M
  have hN : Γ ⊢[PRAAx] le one N := by
    dsimp only [N, Q, chargeDenominator, chargeArgument]
    ipra_pos [hq]
  have sq : Γ ⊢[PRAAx] unit r*unit r ≐ unit (two*r) :=
    ((Common.pw_two (unit r)).eqSymm.eqTrans (pw_pow two r two)).eqTrans
      (congrAp2 powF (mul_comm _ _) (.eqRefl two))
  have bound : Γ ⊢[PRAAx] le M (N*unit (two*r)) := by
    dsimp only [M, N, chargeArgument]
    ipra_le! with [sq_le_sq height, sq]
  have interval := le_trans (S_mono F bound) (RationalHarmonicDyadicUpper.offset_dyadic N (two*r) F hN)
  have res := rounded_charge_increment q j k (two*r) hq hjk interval
  dsimp only [chargeDenominator] at res
  ipra_le! with [res]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportChargeVariation
