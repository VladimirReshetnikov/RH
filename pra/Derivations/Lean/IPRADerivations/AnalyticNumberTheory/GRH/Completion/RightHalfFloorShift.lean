import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleUniform

/-!
# Substitution lemmas for the constants of the floor right of `1 − 1/W`

To use `RightHalfFloorRoot.right_half_root_absurd` under the binder of an entry of a root list, the
stage payment `cost q J · floorBound q J H ≤ 2^(prescribedStage q J L)` has to be shifted. This
module generates the substitution lemmas of the defined terms that occur in it (`ipra_subst`), down
to lemmas that already exist.

## Results

* `Root.subst_floorBound`, `Cost.subst_cost` (and the lemmas of the terms below them:
  `Caps.subst_valueCap`, `Band.subst_rate`, `Center.subst_denominator`, `Line.subst_stripWidth`,
  `Line.subst_lineDenominator`, `Head.subst_denominator`, `Right.subst_floorDenominator`, ...).
* `shift_floorBound`, `shift_stripWidth`, `shift_cost`: the same for `Syn.shift`.
* `shifted_payment`: from `Γ ⊢ cost q J · floorBound q J H ≤ 2^(prescribedStage q J L)`, the same
  inequality for the shifted terms in `Γ.map Fm.shift`.

Not proved here: nothing analytic; this module contains no statement about a table.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorShift

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ}

namespace Caps
open PrincipalRightUniformDerivative (derivativeCap innerNumerator outerNumerator valueCap normCap)
ipra_subst innerNumerator [QuarticTaylorCoefficientProgram.subst_anchor, PTm.subst_num]
ipra_subst outerNumerator
ipra_subst derivativeCap [PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap]
ipra_subst valueCap
ipra_subst normCap [PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap]
end Caps

namespace Band
ipra_subst CountedDiskPrincipalOrdinateBand.rate [PTm.subst_num, Caps.subst_valueCap]
end Band

namespace Payment
ipra_subst NonrealEulerCenterPayment.requiredDenominator [PTm.subst_num]
end Payment

namespace Shift
ipra_subst NonrealEulerDirectShift.denominator [Payment.subst_requiredDenominator]
end Shift

namespace Upper
ipra_subst PrincipalNonzeroOrdinateUpper.box [PTm.subst_num]
ipra_subst PrincipalNonzeroOrdinateUpper.ambient [PTm.subst_num]
ipra_subst PrincipalNonzeroOrdinateUpper.compactCap [PrincipalTaylorRawTerminalAgreement.subst_cost,
  QuarticTaylorCoefficientProgram.subst_anchor, Caps.subst_normCap]
end Upper

namespace Correction
ipra_subst PrincipalNonzeroCorrectionLower.compactCap [Upper.subst_compactCap]
end Correction

namespace Margin
ipra_subst PrincipalEulerOrdinateMargin.compactStepDen [Shift.subst_denominator,
  Correction.subst_compactCap, PTm.subst_num]
end Margin

namespace Center
ipra_subst PrincipalPrescribedOrdinateCenter.numerator [Caps.subst_valueCap, PTm.subst_num]
ipra_subst PrincipalPrescribedOrdinateCenter.denominator [Margin.subst_compactStepDen]
end Center

namespace Line
ipra_subst RightHalfFloorLine.lineDenominator [Center.subst_denominator, Band.subst_rate,
  PTm.subst_num]
ipra_subst RightHalfFloorLine.stripWidth [Caps.subst_valueCap]
end Line

namespace Head
ipra_subst PrincipalEulerHeadFloor.denominator [GaussianDyadicPrefixBounds.subst_cap, PTm.subst_num]
end Head

namespace Right
ipra_subst RightHalfFloorRight.floorDenominator [Head.subst_denominator, PTm.subst_num]
end Right

namespace Root
ipra_subst RightHalfFloorRoot.floorBound [Right.subst_floorDenominator, Line.subst_stripWidth,
  Line.subst_lineDenominator]
end Root

namespace Cost
ipra_subst PrincipalPrescribedCofinalComparison.cost [PrincipalRegularizedCofinalTail.subst_cost,
  QuarticTaylorCoefficientProgram.subst_anchor, PTm.subst_num]
end Cost

open GaussianCoefficientNameBounds (unit subst_unit)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open RightHalfFloorLine (stripWidth)
open RightHalfFloorRoot (floorBound)

theorem shift_floorBound (q J H : PTm n) :
    (Syn.shift (floorBound q J H) : PTm (n+1)) =
      floorBound (Syn.shift q) (Syn.shift J) (Syn.shift H) := by
  simp only [Syn.shift, Root.subst_floorBound]

theorem shift_stripWidth (q J H : PTm n) :
    (Syn.shift (stripWidth q J H) : PTm (n+1)) =
      stripWidth (Syn.shift q) (Syn.shift J) (Syn.shift H) := by
  simp only [Syn.shift, Line.subst_stripWidth]

theorem shift_cost (q J : PTm n) :
    (Syn.shift (PrincipalPrescribedCofinalComparison.cost q J) : PTm (n+1)) =
      PrincipalPrescribedCofinalComparison.cost (Syn.shift q) (Syn.shift J) := by
  simp only [Syn.shift, Cost.subst_cost]

/-- **The stage payment under a binder.** -/
theorem shifted_payment {Γ : List (Fm PTm n)} (q J L H : PTm n)
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*floorBound q J H)
      (unit (prescribedStage q J L))) :
    Γ.map Fm.shift ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost (Syn.shift q) (Syn.shift J)*
        floorBound (Syn.shift q) (Syn.shift J) (Syn.shift H))
      (unit (prescribedStage (Syn.shift q) (Syn.shift J) (Syn.shift L))) := by
  simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_mul, Cost.subst_cost,
    Root.subst_floorBound, subst_unit, PrimeWindowTowerScheduleUniform.subst_prescribedStage]
    using pay.shift

#print axioms shifted_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorShift
