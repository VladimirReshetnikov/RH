import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCoefficients

/-! Apply an ambient lift to the coefficient columns and then
project to the target. The only remaining rank test is on the
composition of projection and lift, before forming any coefficient
or translate column. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_shape subst_rightMap)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open SourceCoefficientReductionSearch (searchResult)
open TerminalReferenceGram (count subst_count)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (D d L Q R v : PTm n)

def auxiliary := rightMap L (coefficients D d) R (count D d) (width D d)
def projectedAuxiliary := rightMap (rightMap Q L v R (count D d))
  (coefficients D d) v (count D d) (width D d)

ipra_subst auxiliary [subst_rightMap,subst_coefficients,subst_count,subst_width]
ipra_subst projectedAuxiliary [subst_rightMap,subst_coefficients,subst_count,subst_width]

theorem auxiliary_projection :
    Γ ⊢[PRAAx] coefficientAgreement (projectedAuxiliary D d L Q R v)
      (rightMap Q (auxiliary D d L R) v R (width D d)) v (width D d) := by
  unfold coefficientAgreement equalRow projectedAuxiliary auxiliary
  ipra_enter [hi,hj] using [subst_recode,subst_cell,subst_rightMap,subst_count,
    subst_coefficients,subst_width]
  exact recode_congr (right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj)

theorem auxiliary_span (hs : Γ ⊢[PRAAx] searchResult D d)
    (onto : Γ ⊢[PRAAx] rank (rightMap Q L v R (count D d)) v (count D d) ≐ v) :
    let s := width D d
    Γ ⊢[PRAAx] rank (transpose (projectedAuxiliary D d L Q R v) v s) s v ≐ v :=
  projected _ _ _ _ _ (right_map_shape _ _ _ _ _) onto (coefficient_span D d hs)

def supplemented (A X m : PTm n) :=
  lifted A (projectedAuxiliary D d L Q R v) X (auxiliary D d L R) R v m (width D d)

ipra_subst supplemented [subst_lifted,subst_projectedAuxiliary,subst_auxiliary,subst_width]

theorem supplemented_rank (A X m : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (onto : Γ ⊢[PRAAx] rank (rightMap Q L v R (count D d)) v (count D d) ≐ v)
    (hx : Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m) :
    Γ ⊢[PRAAx] rank (supplemented D d L Q R v A X m) R v ≐ v :=
  lifted_rank _ _ _ _ _ _ _ _ _ (auxiliary_span D d L Q R v hs onto) hx
    (auxiliary_projection D d L Q R v)

#print axioms auxiliary_projection
#print axioms auxiliary_span
#print axioms supplemented_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
