import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCopies
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCell

/-! Repeat the coefficient family independently on every class
before projecting to the target. The rank can now exceed the
number of marked coordinates of a single class. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRightMapRank (rightMap)
open GaussianTranslatedNonconstant (subst_recode)
open SourceCoefficientReductionSearch (searchResult)
open SpreadNeighborRepeatedColumns (copies)
open TerminalReferenceGram (count)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agree_self (Y R v : PTm n) : Γ ⊢[PRAAx] coefficientAgreement Y Y R v := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] using [subst_recode,subst_cell]
  exact .eqRefl _

variable (D d c : PTm n)

def classColumns := copies (coefficients D d) (count D d) (width D d) c

theorem class_span (hs : Γ ⊢[PRAAx] searchResult D d)
    (hk : Γ ⊢[PRAAx] le one (count D d)) :
    let R := count D d*c
    let s := width D d*c
    Γ ⊢[PRAAx] rank (transpose (classColumns D d c) R s) s R ≐ R :=
  copies_span _ _ _ _ hk (coefficient_span D d hs)

variable (Q v : PTm n)

def projectedClasses := rightMap Q (classColumns D d c) v (count D d*c) (width D d*c)

def classLift (A X m : PTm n) :=
  lifted A (projectedClasses D d c Q v) X (classColumns D d c) (count D d*c) v m (width D d*c)

theorem classes_project (hs : Γ ⊢[PRAAx] searchResult D d)
    (hv : Γ ⊢[PRAAx] le one v) (sq : Γ ⊢[PRAAx] shape Q v (count D d*c))
    (onto : Γ ⊢[PRAAx] rank Q v (count D d*c) ≐ v) :
    let s := width D d*c
    Γ ⊢[PRAAx] rank (transpose (projectedClasses D d c Q v) v s) s v ≐ v := by
  have rows := le_congr onto (.eqRefl _) (rank_bound _ _ _)
  exact projected _ _ _ _ _ sq onto (class_span D d c hs
    (OrderTactics.one_le_of_mul_left (le_trans hv rows)))

#print axioms agree_self
#print axioms class_span
#print axioms classes_project

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
