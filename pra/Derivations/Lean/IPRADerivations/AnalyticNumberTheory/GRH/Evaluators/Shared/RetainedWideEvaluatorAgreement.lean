import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalEvaluatorAgreement

/-!
# Agreement on the wider clipped report disk

At the original report anchor A, compare both original retained names
at rational queries with displacement of norm at most A - 2 - 1/128.
The same short geometric cutoff pays the inverse-square Taylor suffix.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWideEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianNameEquivalence (crossEquivalent)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedExponentialFoldComparison (weightRows)
open RetainedLocalEvaluatorAgreement
  (centeredQuery rawData taylorData comparisonCost wideSource wideRowInputs subst_wideSource subst_wideRowInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal J a b tpos tneg den R : PTm n) : Fm PTm n :=
  wideSource q ordinal J a b tpos tneg den R

ipra_subst source [subst_wideSource]

/-- All guards for the uniform original raw row comparison at the anchor radius. -/
def rowInputs (H B M P K b den j A : PTm n) : Fm PTm n :=
  wideRowInputs H B M P K b den j A

ipra_subst rowInputs [subst_wideRowInputs]

/-- Lift the original raw row comparison to every row of the supplied prefix. -/
theorem weight_rows_at_anchor_radius (H B M P K j J a b tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] rowInputs H B M P K b den j (anchor J))
    (hz : Γ ⊢[PRAAx] bounded (centeredQuery J a b tpos tneg den) (anchor J) one) :
    Γ ⊢[PRAAx] weightRows H K P a b tpos tneg den (anchor J) j (pred M)
      (centeredQuery J a b tpos tneg den) (num 15) (unit P) :=
  RetainedLocalEvaluatorAgreement.weight_rows_at_anchor_radius H B M P K j J a b tpos tneg den h hz

/-- The actual raw and Taylor samples share the dyadic same-clock rate on
the wider clipped disk, with the same comparison cost as on the unit disk. -/
theorem same_precision (q ordinal J a b tpos tneg den R s : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (rawData q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (taylorData q ordinal J a b tpos tneg den))
      (comparisonCost q R) (unit s) :=
  RetainedLocalEvaluatorAgreement.wide_same_precision q ordinal J a b tpos tneg den R s h

/-- The two original retained evaluator names agree in iPRA at all
precisions for every admissible rational query in the wider clipped disk. -/
theorem cross_agreement (q ordinal J a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal J a b tpos tneg den R) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q ordinal J a b tpos tneg den) (rawData q ordinal a b tpos tneg den R) :=
  RetainedLocalEvaluatorAgreement.wide_cross_agreement q ordinal J a b tpos tneg den R h

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (source (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
        (rawData (var 0) (var 1) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))) :=
  closeUniv 9 (.impI (cross_agreement _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWideEvaluatorAgreement
