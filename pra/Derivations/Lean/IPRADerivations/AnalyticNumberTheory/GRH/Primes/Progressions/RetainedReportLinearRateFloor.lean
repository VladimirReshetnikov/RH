import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRateFloor

/-! Clear the original nonprincipal counted grid down to a
report-dependent neighborhood of the line of real part one. The
linear denominator for the Möbius inverse permits a reciprocal
exponent gap exponential in the actual report precision. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportLinearRateFloor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDyadicPrefixBounds (capLinear)
open GaussianRationalHorner (positive_product)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open CountedGridResolutionTerm (resolutionT precisionExponentT)
open RetainedReportVertexMinimum (minimumAt)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (samples)
open GaussianDyadicHyperbolaTail (threshold)
open RetainedMobiusRightStripLower (denominatorLinear finite_head_linear)
open RetainedRateVertexTransfer (strict stored_of_heads)
open RetainedReportRateFloor (counted_budget minimum_of_selected_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sharp finite head has denominator 32+64R independently of the
unreduced rational presentation of the vertex. -/
theorem denominator_value (R : PTm n) : Γ ⊢[PRAAx] denominatorLinear R ≐ num 32+num 64*R := by
  unfold denominatorLinear capLinear
  ipra_ring

private theorem positive_denominator (R : PTm n) : Γ ⊢[PRAAx] le one (denominatorLinear R) :=
  le_congr (.eqRefl _) (denominator_value R).eqSymm (le_trans (Common.one_le_succ (num 31)) (le_add_right _ _))

/-- A freely chosen rate and stored observation stage. The two budget
conditions are evaluated at the original report precision. -/
theorem minimum_at_rate (q J L S i j R s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] le (num 8*denominatorLinear R) (unit s))
    (hstage : Γ ⊢[PRAAx] le (s+num 539) (precisionExponentT q L (J+num 8)))
    (hleft : Γ ⊢[PRAAx] le (succ R*S) (R*i)) (hright : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let D := resolutionT q L H
  let k := prescribedStage q J L
  let B := denominatorLinear R
  have pos := positive_denominator (Γ := Γ) R
  have paid := (counted_budget q J L s B hs hstage).andE₁
  apply minimum_of_selected_floor q J L S i j s B pos hs hstage
  let w := QuadraticRightBoxGrid.centeredVertex J S H i j
  let V := samples q J k w
  let r := RationalArgmin.selected RetainedReportVertexMinimum.slotScore (pred (count q)) V
  let Δ := lt zero (count q) :: Γ
  refine .impI ?_
  have live : Δ ⊢[PRAAx] lt r (count q) := Foundations.FiniteHausdorff.index_lt Prf.hyp0 (RationalArgmin.selected_spec _ _ _)
  have ha := strict i S R hS hleft
  apply stored_of_heads q r J k i S H j s (threshold R two two) B hq.wk live hS.wk ha.wk hright.wk
    hj.wk (le_refl _) paid.wk pos.wk hs.wk
  intro X c p floor hX hc h552 hp h7
  exact finite_head_linear q r c X floor p i S j (S*H) S R hq.wk live hR.wk (.andI (le_of_lt ha.wk) hleft.wk)
    hS.wk hS.wk hX hc h552 hp h7

/-- R=2^(E−549), with E the precision exponent already fixed by the report. -/
def rate (q J L : PTm n) := unit (RetainedReportRateFloor.rate q J L)
ipra_subst rate [RetainedReportRateFloor.subst_rate,subst_unit]

theorem rate_at_least (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (unit (num 1071)) (rate q J L) :=
  GaussianExponentialReference.unit_monotone (RetainedReportRateFloor.rate_paid q J L hq hL).andE₁

private theorem pays_radius (e : PTm n) : Γ ⊢[PRAAx] le (num 8*denominatorLinear (unit e)) (unit (e+num 10)) := by
  let R := unit e
  have small := add_le_add_right (num 512*R) (mul_le_mul_left (num 256) (unit_positive (Γ := Γ) e))
  have mid : Γ ⊢[PRAAx] le (num 8*denominatorLinear R) (num 768*R) :=
    le_congr (by unfold denominatorLinear capLinear; ipra_ring) (by ipra_ring) small
  have big := le_trans mid (mul_le_mul_right R (le_of_eq_add (d := num 256)
    (by ipra_ring) : Γ ⊢[PRAAx] le (num 768) (num 1024)))
  exact le_congr (.eqRefl _) ((congrMul (pw_numeral 2 10).eqSymm (.eqRefl R)).eqTrans
    ((mul_comm _ _).eqTrans (pw_add two e (num 10)).eqSymm)) big

/-- On the actual counted grid only vertices strictly below 1+1/R
still need a separate argument. -/
theorem right_minimum (q J L S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hleft : Γ ⊢[PRAAx] le (succ (rate q J L)*S) (rate q J L*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8)))) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let e := RetainedReportRateFloor.rate q J L
  have paid := (RetainedReportRateFloor.rate_paid q J L hq hL).andE₂
  have stage : Γ ⊢[PRAAx] le ((e+num 10)+num 539) (precisionExponentT q L (J+num 8)) :=
    le_congr (by ipra_ring) paid (le_refl (e+num 549))
  exact minimum_at_rate q J L S i j (rate q J L) (e+num 10) hq hS (unit_positive e)
    (pays_radius e) stage hleft hright hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportLinearRateFloor
