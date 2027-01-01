import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchPolynomial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianPolynomialFillingAction

/-! # Polynomial action of the smaller matrices on the power curve -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions byGroup subst_byGroup
  coordinateCount subst_coordinateCount groupEvaluations subst_groupEvaluations operator)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialFilling
open GaussianPolynomialMatrixColumn (integralRow integralTable evaluatedTable)
open GaussianRationalHorner (subst_evaluate)
open SourceCoefficientReductionIntegralCoefficients (subst_prefixIntegral)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_dimension)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D E d M y u : PTm n} {g : PTm 2}

theorem branch_inputs (g : PTm 2) (A E d M y u : PTm n) :
    Γ ⊢[PRAAx] integralInputs A (branchPolys g A E d M y u) d (branchBound E M u) := by
  dsimp only [integralInputs,integralTable,integralRow]
  ipra_enter [hk,hi,hj] using [subst_dimension,subst_entry,subst_branchPolys,subst_branchBound,
    subst_cell,subst_length,subst_prefixIntegral]
  exact branch_poly_integral g _ _ _ _ hk hi hj

theorem branch_values (z : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hu : Γ ⊢[PRAAx] le one u) :
    let w := powerVector u z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    Γ ⊢[PRAAx] inputValues A (branchPolys g A E d M y u) (transformed A X d) d z := by
  dsimp only [inputValues,samples,sampleRow]
  ipra_enter [hk,hi,hj] with [b,c,h,hu] using [subst_branches,subst_covers,subst_assignedDimensions,
    subst_dimension,subst_entry,subst_branchPolys,subst_cell,subst_evaluate,subst_transformed,
    subst_byGroup,subst_groupEvaluations,subst_powerVector,subst_coordinateCount]
  exact branch_poly_value _ b c h hu hk hi hj

def branchAction (g : PTm 2) (A E d M y u : PTm n) :=
  action A (branchPolys g A E d M y u) d (branchBound E M u)

ipra_subst branchAction [subst_action,subst_branchPolys,subst_branchBound]

theorem branch_action_integral (g : PTm 2) (E M y u : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A d) :
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] integralTable (branchAction g A E d M y u) k k (bound A d (branchBound E M u)) :=
  action_integral ha (branch_inputs _ _ _ _ _ _ _)

theorem branch_action_value (z : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hu : Γ ⊢[PRAAx] le one u) :
    let k := retainedFillingCount A d
    let w := powerVector u z (coordinateCount E M)
    let X := byGroup g (groupEvaluations E w M) d y
    Γ ⊢[PRAAx] same (evaluatedTable (branchAction g A E d M y u) k k z)
      (operator A (transformed A X d) d) k k :=
  action_value ha (branch_inputs _ _ _ _ _ _ _) (branch_values z b c h hu)

#print axioms branch_inputs
#print axioms branch_values
#print axioms subst_branchAction
#print axioms branch_action_integral
#print axioms branch_action_value

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
