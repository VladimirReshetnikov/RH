import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortCopies
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianIntegerParts

/-! The entries selected from the supplementary classes inherit their
integrality and height bound. This includes the two integer parts in the
actual lifted matrix after pivot restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionIntegerReading (integerPos integerNeg integral)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalReferenceGram (count)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected (A B X Z R v m s i j H : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i R) (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v)
    (hz : ∀ p, (Γ ⊢[PRAAx] lt p s) → (Γ ⊢[PRAAx] short (cell Z i p) H)) :
    Γ ⊢[PRAAx] short (cell (lifted A B X Z R v m s) i j) H :=
  transport (lifted_secondary _ _ _ _ _ _ _ _ _ _ h hi lo hj)
    (hz _ (secondary_column A B v m s j h lo hj).andE₂)

variable (S q c r Q v A X m i j : PTm n)
variable (hc : Γ ⊢[PRAAx] lt c (tableSize S))
variable (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem lift_bound :
    let D := cellDiagram S q c
    let d := columns S
    let R := count D d*r
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] rank Q v R ≐ v) →
    (Γ ⊢[PRAAx] lt i R) → (Γ ⊢[PRAAx] le (rank A v m) j) → (Γ ⊢[PRAAx] lt j v) →
    (Γ ⊢[PRAAx] short (cell (classLift D d r Q v A X m) i j) (pw q (heightTotal S c))) := by
  intro D d R sq onto hi lo hj
  have hv := le_trans (Common.one_le_succ _) hj
  have h := classes_project D d r Q v (search_of_entry S q c hc ht) hv sq onto
  exact selected A _ X _ _ _ _ _ _ _ _ h hi lo hj (fun p => classes_bound S q c r i p hc ht hi)

theorem lift_parts :
    let D := cellDiagram S q c
    let d := columns S
    let R := count D d*r
    let z := cell (classLift D d r Q v A X m) i j
    (Γ ⊢[PRAAx] shape Q v R) → (Γ ⊢[PRAAx] rank Q v R ≐ v) →
    (Γ ⊢[PRAAx] lt i R) → (Γ ⊢[PRAAx] le (rank A v m) j) → (Γ ⊢[PRAAx] lt j v) →
    (Γ ⊢[PRAAx] integral z ⋏ le (integerPos z + integerNeg z) (pw q (heightTotal S c))) := by
  intro D d R z sq onto hi lo hj
  have h := lift_bound S q c r Q v A X m i j hc ht sq onto hi lo hj
  exact .andI h.andE₁ (parts_bound _ _ h.andE₁ h.andE₂)

#print axioms selected
#print axioms lift_bound
#print axioms lift_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
