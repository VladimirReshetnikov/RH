import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCell

/-! Choose the row indices on the original class coordinates. It is
enough to match the lifted columns after recoding, so denominators
and the choice of representatives do not enter the minor search. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowIndependence (transpose)
open TerminalReferenceGram (coordinates coordinate_shape)
open TerminalWeylCoefficientSplit (coefficientAgreement)
open SpreadColumnBasis (lifted lifted_rank_of_readings)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r u i : PTm 1)

def coordinateTable :=
  coordinates (originalCoordinates a L r u i) a.classes a.coordinates a.columns

def selectedRows :=
  SpreadColumnBasis.rows (coordinateTable a L r u i) (a.coordinates*a.classes) a.columns

theorem selected_minor (hv : Γ ⊢[PRAAx] le one a.columns)
    (h : Γ ⊢[PRAAx] rank (coordinateTable a L r u i) (a.coordinates*a.classes) a.columns ≐ a.columns) :
    Γ ⊢[PRAAx] coordinateMinor a L r u i (selectedRows a L r u i) :=
  SpreadColumnBasis.minor _ _ _ hv (coordinate_shape _ _ _ _) h

theorem minor_of_lift (A B X Z Q m s : PTm 1) (hv : Γ ⊢[PRAAx] le one a.columns) :
    let R := a.coordinates*a.classes
    let v := a.columns
    (Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) →
    (Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m) →
    (Γ ⊢[PRAAx] coefficientAgreement B (rightMap Q Z v R s) v s) →
    (Γ ⊢[PRAAx] coefficientAgreement (coordinateTable a L r u i) (lifted A B X Z R v m s) R v) →
    (Γ ⊢[PRAAx] coordinateMinor a L r u i (selectedRows a L r u i)) := by
  intro R v h hx hz hy
  exact selected_minor a L r u i hv
    (lifted_rank_of_readings _ _ _ _ _ _ _ _ _ _ (coordinate_shape _ _ _ _) h hx hz hy)

#print axioms selected_minor
#print axioms minor_of_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
