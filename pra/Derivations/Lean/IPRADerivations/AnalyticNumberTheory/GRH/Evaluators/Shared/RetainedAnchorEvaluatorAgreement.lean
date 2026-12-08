import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedWideEvaluatorAgreement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Agreement of the original raw and Taylor evaluations at the integral report anchor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAnchorEvaluatorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianNameEquivalence (crossEquivalent)
open CharacterRootPhaseCutoffs (productBudget)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (anchor_positive)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem centered_at_anchor (J : PTm n) :
    Γ ⊢[PRAAx] centeredQuery J (anchor J) one zero zero one ≐ qzero := by
  ipra_gauss_eq using [ComplexPhase.numerator, GaussianDominantPairAlgebra.radiusNumerator]

private theorem raw_source (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] RawCharacterCauchyName.source q b (anchor J) one zero zero one zero := by
  have hunit : Γ ⊢[PRAAx] le one (two*anchor J) :=
    Common.one_le_mul _ _ Common.one_le_two (anchor_positive J)
  refine .andI (Common.one_le_of_pos hq) (.andI hb (.andI (le_refl one)
    (.andI hunit (.andI (le_refl one) ?_))))
  ipra_gauss_bound using [ComplexPhase.coefficient, ComplexPhase.numerator]

private theorem source_at_anchor (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] RetainedWideEvaluatorAgreement.source q b J (anchor J) one zero zero one zero := by
  refine .andI (raw_source q b J hq hb) ?_
  ipra_gauss_bound with [centered_at_anchor J]

def taylorData (q b J : PTm n) : PTm n := RetainedTaylorEvaluationName.data q b J qzero
def rawData (q b J : PTm n) : PTm n := RawCharacterGrowingWeightName.data q b (anchor J) one zero zero one zero

ipra_subst taylorData [subst_qzero]
ipra_subst rawData [subst_anchor,one]

def comparisonCost : PTm n :=
  let R : PTm n := pw (num 3) (num 8)
  productBudget+(R+(R+productBudget))+R

/-- The original Taylor and raw evaluators give the same Gaussian name at
the report's integral center, with independent observations at every pair of precisions. -/
theorem cross_agreement (q b J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData q b J) (rawData q b J) := by
  have htaylor : Γ ⊢[PRAAx] RetainedLocalEvaluatorAgreement.taylorData q b J (anchor J) one zero zero one ≐
      taylorData q b J :=
    congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (centered_at_anchor J))
  exact GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ htaylor (.eqRefl _)
    (RetainedWideEvaluatorAgreement.cross_agreement q b J (anchor J) one zero zero one zero
      (source_at_anchor q b J hq hb))

theorem agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (((var 0) ≐ succ (pred (var 0))) ⟶ (lt (var 1) (count (var 0)) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (taylorData (var 0) (var 1) (var 2)) (rawData (var 0) (var 1) (var 2)))) :=
  closeUniv 3 (.impI (.impI (cross_agreement _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedAnchorEvaluatorAgreement
