import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrincipalReportCostBound
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAllModuliRealBand

/-! Every prescribed principal stage, including that of the local
height-zero chart, pays comparison against any common cofinal prefix
at denominator 64q³. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealChartBudget

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalAllModuliRealBand (marginDenominator)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalReportCostBound (Fits)
open PrincipalTaylorPrescribedBudget (prescribedStage prescribed_stage_eq majorantBits majorant_caps)
open QuarticTaylorCoefficientProgram (anchor)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both comparison errors can be absorbed while keeping the fixed
real margin, independently of the chart height and report length. -/
theorem paid (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (cost q J*(num 4*marginDenominator q)) (unit (prescribedStage q J L)) := by
  let v := majorantBits q J
  let V := unit (succ v)
  let A := anchor J
  have caps := majorant_caps q J hq
  have qv := le_trans (le_succ_self q) caps.andE₂.andE₂
  have dbl : Γ ⊢[PRAAx] unit v+unit v ≐ V :=
    ((by ipra_ring : Γ ⊢[PRAAx] unit v+unit v ≐ unit v*two).eqTrans (pw_succ two v).eqSymm)
  have extra := unit_monotone (Γ := Γ) (le_succ_self v)
  have qV := le_trans qv extra
  have aV := le_trans caps.andE₂.andE₁ extra
  have cV := le_congr (.eqRefl _) dbl (add_le_add₂ (le_trans (Common.monus_le_self A one) caps.andE₂.andE₁) caps.andE₂.andE₁)
  have cc := PrincipalReportCostBound.prescribed q J V (unit_positive _) qV aV cV
  have d : Fits Γ V (num 4*marginDenominator q) 6 3 :=
    le_congr (by unfold marginDenominator; ipra_ring : Γ ⊢[PRAAx] num 64*(q*q*q) ≐ num 4*marginDenominator q)
      (.eqRefl _) (PrincipalReportCostBound.product (PrincipalReportCostBound.digit V 64 6 (by decide))
        (PrincipalReportCostBound.product (PrincipalReportCostBound.product (PrincipalReportCostBound.base qV)
          (PrincipalReportCostBound.base qV)) (PrincipalReportCostBound.base qV)))
  have both : Fits Γ V (cost q J*(num 4*marginDenominator q)) 61 7 := PrincipalReportCostBound.product cc d
  have shift : Γ ⊢[PRAAx] unit (num 61)*pw V (num 7) ≐ unit (num 61+succ v*num 7) :=
    (congrMul (.eqRefl _) (pw_pow two (succ v) (num 7))).eqTrans (pw_add two _ _).eqSymm
  have bound : Γ ⊢[PRAAx] le (num 61+succ v*num 7) (v*(num 13+num 11*binaryLength (num 128*L))+num 4) := by
    ipra_le 6*sl caps.andE₁+11*sl (zero_le (v*binaryLength (num 128*L)))+44*sl (zero_le one)
  exact le_trans (le_congr (.eqRefl _) shift both) (unit_monotone (le_congr (.eqRefl _) (prescribed_stage_eq q J L).eqSymm bound))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealChartBudget
