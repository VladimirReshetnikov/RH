import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorFullRank
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawRestrictedRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorInertPrimeValuation

/-! # A supported minor of the restricted source grid

The rank theorem for the restricted grid supplies the hypothesis of the
general Cauchy–Binet search for a nonzero maximal minor. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedMinor

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalPivotRowBasis (pivotRows)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap right_map_shape)
open GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalMinorInertPrimeValuation (retainedMinor)
open TerminalRowMinorSupport (minorSupportBit)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon)
open TerminalSourceRawGridGram (rawSourceGrid)
open TerminalSourceRawRestrictedRank (raw_source_grid_restricted_rank)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same restricted source grid used in the ambient Gram bound supplies a supported minor. -/
theorem raw_source_grid_restricted_minor (D U S r c : PTm n) :
    let R := length (familyAt S (succ r) c)
    let V := succ (rawCoefficientHorizon D U S r c)
    let B := rawSourceGrid D U S r c
    let N := rank B R V
    let A := rightMap B (transpose (pivotRows B R V) N V) R V N
    let j := supportedMinorIndex A R N
    Γ ⊢[PRAAx] lt j (pw R N) ⋏ (minorSupportBit A R N j ≐ one ⋏ neg (retainedMinor A R N j ≐ qzero)) :=
  supported_minor_of_full_rank _ _ _ (right_map_shape _ _ _ _ _) (raw_source_grid_restricted_rank D U S r c)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedMinor
