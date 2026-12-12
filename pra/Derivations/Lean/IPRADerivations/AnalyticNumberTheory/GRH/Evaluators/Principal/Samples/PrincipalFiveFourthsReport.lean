import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalEulerQueryRate

/-! A uniform application of the Euler rate budget. At rate four the
required mesh precision is at most 2067 bits; every positive report
length pays it. Thus the literal principal sample clears the report floor
everywhere on Re(s)≥5/4, at all ordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFiveFourthsReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianDyadicHyperbolaTail (highScale lowScale split)
open GaussianDyadicPrefixBounds (cap)
open PrincipalEulerReportBudget (stage scale errorCost bits clockCost)
open PrincipalTaylorPrescribedBudget (majorant_caps)
open GaussianRationalLowerBounds (lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem length_le (z k : PTm n) (h : Γ ⊢[PRAAx] le z (unit k)) : Γ ⊢[PRAAx] le (binaryLength z) k := by
  refine (lt_or_le k (binaryLength z)).orE ?_ Prf.hyp0
  exact .botE _ ((binary_length_minimal z k Prf.hyp0).impE h.wk)

private theorem unit_product (i j k : PTm n) (eq : Γ ⊢[PRAAx] i+j ≐ k) :
    Γ ⊢[PRAAx] unit i*unit j ≐ unit k :=
  (pw_add two i j).eqSymm.eqTrans (congrAp2 powF eq (.eqRefl two))

private theorem cap_four : Γ ⊢[PRAAx] cap two (num 4 : PTm n) ≐ num 66 :=
  (congrAdd (.eqRefl two) (congrMul (.eqRefl two) (congrMul (.eqRefl two) (pw_numeral 2 4)))).eqTrans (by ipra_ring)

private theorem scale_four : Γ ⊢[PRAAx] scale (num 4 : PTm n) ≐ num 4224 :=
  (congrMul (.eqRefl (num 4)) (congrMul (.eqRefl (num 4)) (congrMul (.eqRefl (num 4)) cap_four))).eqTrans (by ipra_ring)

private theorem stage_four : Γ ⊢[PRAAx] le (stage (num 4 : PTm n)) (num 127) := by
  let r : PTm n := num 4
  have p4 : Γ ⊢[PRAAx] unit r ≐ num 16 := pw_numeral 2 4
  have p19 : Γ ⊢[PRAAx] unit (num 19) ≐ num 524288 := pw_numeral 2 19
  have hi : Γ ⊢[PRAAx] le (highScale r two two) (num 19) := by
    apply length_le
    ipra_le! with [cap_four (Γ := Γ), p4, p19] using [r]
  have hr : Γ ⊢[PRAAx] le (highScale r two two*r) (num 76) := by ipra_le! with [hi] using [r]
  have ys : Γ ⊢[PRAAx] le (split r two two) (unit (num 76)) := unit_monotone hr
  have lo : Γ ⊢[PRAAx] le (lowScale r two two) (num 89) := by
    have hlo : Γ ⊢[PRAAx] le (num 32*(split r two two*(two*(num 4*(two*unit r))))) (unit (num 89)) := by
      have p13 : Γ ⊢[PRAAx] unit (num 13) ≐ num 8192 := pw_numeral 2 13
      have u89 := unit_product (Γ := Γ) (num 76) (num 13) (num 89) (by ipra_ring)
      ipra_le! with [p4, p13, ys, u89] using [r]
    exact length_le _ _ hlo
  have err : Γ ⊢[PRAAx] le (binaryLength (errorCost r)) (num 19) := by
    apply length_le
    ipra_le! with [p4, p19, scale_four (Γ := Γ)] using [r, errorCost]
  ipra_le! with [hi, lo, err] using [stage, r]

theorem budget_four : Γ ⊢[PRAAx] le (bits (num 4 : PTm n)+num 7) (num 2067) := by
  let r : PTm n := num 4
  let x := PrincipalEulerReportBudget.length r
  have ex : Γ ⊢[PRAAx] le (stage r*r) (num 508) := by ipra_le! with [stage_four (Γ := Γ)] using [r]
  have size : Γ ⊢[PRAAx] le x (unit (num 508)) := unit_monotone ex
  have p14 : Γ ⊢[PRAAx] unit (num 14) ≐ num 16384 := pw_numeral 2 14
  have clock : Γ ⊢[PRAAx] le (binaryLength (clockCost r)) (num 522) := by
    apply length_le
    have u522 := unit_product (Γ := Γ) (num 508) (num 14) (num 522) (by ipra_ring)
    ipra_le! with [scale_four (Γ := Γ), size, p14, u522] using [clockCost, r, x]
  have prec : Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision x (num 8)) (num 1030) := by
    apply length_le
    have pos : Γ ⊢[PRAAx] le one x := by ipra_pos using [x, PrincipalEulerReportBudget.length, unit]
    have sq := le_congr (.eqRefl _) (unit_product _ _ (num 1016) (by ipra_ring))
      (AnalyticNumberTheory.PhiLower.le_mul_mono size size)
    have u1030 := unit_product (Γ := Γ) (num 14) (num 1016) (num 1030) (by ipra_ring)
    ipra_le! with [pos, sq, p14, u1030] using [PrincipalMobiusCutoffInverse.cost]
  ipra_le! with [ex, clock, prec] using [bits, r, x]

theorem mesh_pays_four (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (bits (num 4)+num 7) (meshExponent q J L) := by
  let y := binaryLength (num 128*L)
  have y7 : Γ ⊢[PRAAx] le (num 7) y := PrincipalEulerQueryRate.exponent_le_of_unit_le (by
    have p7 : Γ ⊢[PRAAx] unit (num 7) ≐ num 128 := pw_numeral 2 7
    ipra_le! with [hL, p7, (binary_length_correct (Γ := Γ) (num 128*L)).andE₁] using [y, unit])
  have v : Γ ⊢[PRAAx] le (num 145) (num 13+num 11*(y+num 5)) := by ipra_le! with [y7]
  have lo := AnalyticNumberTheory.PhiLower.le_mul_mono (majorant_caps q J hq).andE₁ v
  ipra_le! with [budget_four (Γ := Γ), lo] using [meshExponent, y]

theorem scheduled_floor (q J L a b tp tn : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] le one b)
    (quarter : Γ ⊢[PRAAx] le (num 5*b) (num 4*a)) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) := by
  have a₁ : Γ ⊢[PRAAx] le b a := mul_le_cancel (by ipra_le! with [quarter] : Γ ⊢[PRAAx] le (num 4*b) (num 4*a))
  exact PrincipalEulerRateReport.scheduled_floor q J L a b tp tn (num 4) hq hb (Common.one_le_succ _)
    (.andI a₁ quarter) (mesh_pays_four q J L hq hL)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFiveFourthsReport
