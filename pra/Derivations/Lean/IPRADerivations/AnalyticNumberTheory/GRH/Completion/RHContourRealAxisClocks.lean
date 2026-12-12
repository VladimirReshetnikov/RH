import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealRightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorShift
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerWindow

/-! Joint right-axis clock guards. The allowance for both the
retained tables and the principal chart is independent of the mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisClocks

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open KappaLinkCollar (marginIndex)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ}

def rightClocks (q J k kp a D L s : PTm n) :=
  le (num 8) L ⋏ (kp ≐ reportSplitStage q J L) ⋏
  le (a*RHContourRealRightProduct.denominator q J) D ⋏
  le (clock (marginIndex q J)) (succ k) ⋏ le (clock s) (succ k) ⋏
  le (num 8*RetainedMobiusRightStripLower.denominator (RHContourRealRightProduct.rate q J)) (unit s) ⋏
  le (cost q J*RightHalfFloorRight.floorDenominator (RHContourRealRightProduct.rate q J))
    (unit (prescribedStage q J L))

ipra_subst RHContourRealRightProduct.rate
  [RetainedLocalAxisMargin.radiusDenominator,RHContourAnchorClearance.subst_denominator,
    RetainedEulerCenterReadback.lipschitz,RetainedTaylorValueLipschitz.cap,
    RetainedTaylorDegreeBudget.subst_magnitude,RetainedTaylorDegreeBudget.subst_outerNumerator,
    CountedDiskPrincipalUniformPole.denominator,RightHalfFloorShift.Caps.subst_valueCap]

ipra_subst RHContourRealRightProduct.denominator
  [RHContourRealRightProduct.retainedDen,RHContourRealRightProduct.principalDen,
    RHContourAnchorClearance.subst_denominator,RetainedMobiusRightStripLower.denominator,
    GaussianDyadicPrefixBounds.subst_cap,RightHalfFloorShift.Right.subst_floorDenominator,
    GeneratedExponentTables.subst_count]

ipra_subst rightClocks
  [PrincipalRightLiteralEulerWindow.subst_reportSplitStage,
    PrincipalRightLiteralEulerWindow.subst_prescribedStage,
    RHContourAnchorClearance.subst_marginIndex,RightHalfFloorShift.Cost.subst_cost,
    RightHalfFloorShift.Right.subst_floorDenominator,RetainedMobiusRightStripLower.denominator,
    GaussianDyadicPrefixBounds.subst_cap]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisClocks

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisPayment

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open KappaLinkCollar (marginIndex)
open PrincipalPrescribedCofinalComparison (cost)
open RetainedTaylorEvaluationName (clock)
open RHContourRealAxisClocks (rightClocks)
open RHContourRealRightProduct (rate retainedDen principalDen denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (q J : PTm n) :=
  binaryLength (num 8*RetainedMobiusRightStripLower.denominator (rate q J))

def threshold (q J : PTm n) :=
  num 8+clock (marginIndex q J)+clock (precision q J)+
    binaryLength (cost q J*RightHalfFloorRight.floorDenominator (rate q J))

theorem positive (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (denominator q J) := by
  have hr : Γ ⊢[PRAAx] le one (retainedDen q J) := by
    ipra_pos with [RetainedLocalAxisMargin.denominator_positive (Γ := Γ) q] using [retainedDen]
  have hp : Γ ⊢[PRAAx] le one (principalDen q J) := by ipra_pos with [hq] using [principalDen]
  exact positive_product _ _ (pw_one_le hr (count q)) hp

theorem paid (q J k D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (threshold q J) k)
    (hD : Γ ⊢[PRAAx] le (denominator q J) D) :
    Γ ⊢[PRAAx] rightClocks q J k (reportSplitStage q J (unit k)) one D (unit k) (precision q J) := by
  have low : Γ ⊢[PRAAx] le (num 8) k :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hk))
  have high := (RHContourListLengths.clock q J k hq (le_trans (Common.one_le_succ _) low)).andE₁
  unfold rightClocks
  ipra_split!
  · exact le_trans low (le_trans (le_succ_self k) (RationalClosure.succ_le_two_pow k))
  · exact .eqRefl _
  · exact le_congr (one_mul _).eqSymm (.eqRefl _) hD
  · ipra_le! with [hk] using [threshold]
  · ipra_le! with [hk] using [threshold]
  · exact (binary_length_correct _).andE₁
  · exact le_trans (binary_length_correct _).andE₁
      (unit_monotone (le_trans (le_add_left _ _) (le_trans hk high)))

#print axioms positive
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisPayment
