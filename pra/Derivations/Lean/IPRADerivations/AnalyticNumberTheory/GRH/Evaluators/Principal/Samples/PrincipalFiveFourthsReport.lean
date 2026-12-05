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
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianDyadicHyperbolaTail (highScale lowScale split)
open GaussianDyadicPrefixBounds (cap)
open PrincipalEulerReportBudget (stage scale errorCost bits clockCost)
open PrincipalEulerHeadFloor (denominator)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps)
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
  let h := highScale r two two
  let Y := split r two two
  let k := lowScale r two two
  have hi : Γ ⊢[PRAAx] le h (num 19) := by
    apply length_le
    have z := congrMul (.eqRefl (num 32)) (congrMul (.eqRefl two)
      (congrMul (congrMul (.eqRefl two) (congrMul (.eqRefl two) (cap_four (Γ := Γ)))) (pw_numeral 2 4)))
    exact le_congr z.eqSymm (pw_numeral 2 19).eqSymm (le_of_eq_add (d := num 253952) (by ipra_ring))
  have ys : Γ ⊢[PRAAx] le Y (unit (num 76)) := unit_monotone
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (num 4) hi))
  have factor : Γ ⊢[PRAAx] two*(num 4*(two*unit r)) ≐ num 256 :=
    (congrMul (.eqRefl two) (congrMul (.eqRefl _) (congrMul (.eqRefl two) (pw_numeral 2 4)))).eqTrans (by ipra_ring)
  have yi : Γ ⊢[PRAAx] num 32*(Y*(two*(num 4*(two*unit r)))) ≐ Y*unit (num 13) :=
    (congrMul (.eqRefl _) (congrMul (.eqRefl Y) factor)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] num 32*(Y*num 256) ≐ Y*num 8192).eqTrans (congrMul (.eqRefl Y) (pw_numeral 2 13).eqSymm))
  have lo : Γ ⊢[PRAAx] le k (num 89) := length_le _ _ (le_congr yi.eqSymm
    (unit_product (num 76) (num 13) (num 89) (by ipra_ring)) (mul_le_mul_right (unit (num 13)) ys))
  have err : Γ ⊢[PRAAx] le (binaryLength (errorCost r)) (num 19) := by
    apply length_le
    have error := congrMul (congrAdd (congrMul (.eqRefl two) (congrMul (.eqRefl two) (pw_numeral 2 4)))
      (.eqRefl (two*num 4))) (scale_four (Γ := Γ))
    exact le_congr error.eqSymm (pw_numeral 2 19).eqSymm (le_of_eq_add (d := num 220160) (by ipra_ring))
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (add_le_add₂ hi lo) err)

theorem budget_four : Γ ⊢[PRAAx] le (bits (num 4 : PTm n)+num 7) (num 2067) := by
  let r : PTm n := num 4
  let x := PrincipalEulerReportBudget.length r
  have ex : Γ ⊢[PRAAx] le (stage r*r) (num 508) := le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_right (num 4) stage_four)
  have size : Γ ⊢[PRAAx] le x (unit (num 508)) := unit_monotone ex
  have clock : Γ ⊢[PRAAx] le (binaryLength (clockCost r)) (num 522) := by
    have cap : Γ ⊢[PRAAx] le ((x*num 3)*num 4224) (x*num 16384) := by ipra_le 3712*sl (zero_le x)
    have upper := le_trans cap (mul_le_mul_right (num 16384) size)
    exact length_le _ _ (le_congr (congrMul (.eqRefl _) scale_four).eqSymm
      ((congrMul (.eqRefl _) (pw_numeral 2 14).eqSymm).eqTrans (unit_product _ _ _ (by ipra_ring))) upper)
  have prec : Γ ⊢[PRAAx] le (PrincipalMobiusCutoffInverse.precision x (num 8)) (num 1030) := by
    have pos : Γ ⊢[PRAAx] le one x := unit_positive _
    have twice : Γ ⊢[PRAAx] le (succ x) (two*x) := by ipra_le sl pos
    have cost : Γ ⊢[PRAAx] le (num 8*PrincipalMobiusCutoffInverse.cost x) (num 16384*(x*x)) := by
      have z := mul_le_mul_left (num 8*x*num 632) twice
      change Γ ⊢[PRAAx] le (num 8*(x*(succ x*num 632))) (num 16384*(x*x))
      ipra_le sl z+6272*sl (zero_le (x*x))
    have sq := le_congr (.eqRefl _) (unit_product _ _ (num 1016) (by ipra_ring)) (AnalyticNumberTheory.PhiLower.le_mul_mono size size)
    have bound := le_trans cost (mul_le_mul_left (num 16384) sq)
    exact length_le _ _ (le_congr (.eqRefl _) ((congrMul (pw_numeral 2 14).eqSymm (.eqRefl _)).eqTrans
      (unit_product _ _ _ (by ipra_ring))) bound)
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (add_le_add₂ (add_le_add₂ ex clock) prec) (le_refl (num 7)))

theorem mesh_pays_four (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (bits (num 4)+num 7) (meshExponent q J L) := by
  let y := binaryLength (num 128*L)
  have up := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 128) hL)
  have y7 : Γ ⊢[PRAAx] le (num 7) y := PrincipalEulerQueryRate.exponent_le_of_unit_le
    (le_congr (pw_numeral 2 7).eqSymm (.eqRefl _) (le_trans up (binary_length_correct _).andE₁))
  have v : Γ ⊢[PRAAx] le (num 145) (num 13+num 11*(y+num 5)) := by ipra_le 11*sl y7
  have lo := AnalyticNumberTheory.PhiLower.le_mul_mono (majorant_caps q J hq).andE₁ v
  exact le_trans budget_four (le_trans (le_of_eq_add (d := num 543) (by ipra_ring)) lo)

theorem scheduled_floor (q J L a b tp tn : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le one L) (hb : Γ ⊢[PRAAx] le one b)
    (quarter : Γ ⊢[PRAAx] le (num 5*b) (num 4*a)) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) := by
  have bb : Γ ⊢[PRAAx] le (num 4*b) (num 5*b) := by ipra_le sl (zero_le b)
  have a₁ : Γ ⊢[PRAAx] le b a := mul_le_cancel (le_trans bb quarter)
  exact PrincipalEulerRateReport.scheduled_floor q J L a b tp tn (num 4) hq hb (Common.one_le_succ _)
    (.andI a₁ quarter) (mesh_pays_four q J L hq hL)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalFiveFourthsReport
