import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyFullRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuoteSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitSample

/-! # Install the selected basis after the global unit

Use the columns of the selected orbit for both theta tables. Their
measurement already determines the graph used in the finite tests.
Only the support price and the original packet bounds enter here. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append stores_right)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalMonicReduction (singleton)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalConstantMatrix (segment)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (greedy_full)
open RationalLocalLattice (width_le)
open TerminalLatticeSample (unitData unitEntry withUnitEntry unitArch unitChecks
  basisPrice packetTests sides_of_basis)
open TerminalRateAccount (margins)
open private selectedParam from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def unitPrefix := append w.frame.cut (singleton (unitEntry w.profile))

def twistBasis := w.profile.withBasis (w.selectedRank S t D) (length w.unitPrefix)

def twistSegment :=
  segment (w.selectedBasis S t D) w.maps.target (w.selectedRank S t D) (pred w.profile.degree)

theorem support_positive (src : Γ ⊢[PRAAx] w.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D)) :
    Γ ⊢[PRAAx] le one w.maps.target := by
  have pos := src.andE₁.andE₂.andE₂
  have h : Γ ⊢[PRAAx] fullColumns (w.selectedBasis S t D) w.maps.target (w.selectedRank S t D) :=
    greedy_full _ _ _ _ _ _ _ pos.andE₁ pos.andE₂.andE₁
  exact le_trans hr (width_le h)

variable (u K fill R W : PTm 1) (c v : ZT 1)

def twistSides :=
  let a := w.profile
  let r := w.selectedRank S t D
  let L := withUnitEntry a w.frame.cut (w.twistSegment S t D)
  let b := margins (unitArch c v) K a.columns fill
  let A := TerminalLatticeSample.pool a.generator a.degree L u
  let test := fun P => packetTests a.filling A P a.degree a.classes a.rows a.coordinates
    a.columns a.group a.support r R b.short
  TerminalGeneratorFilling.filling a.filling a.rows a.coordinates fill ⋏ sign R ⋏
    basisPrice (w.selectedBasis S t D) a.support a.classes a.group r R W b.selected ⋏
    test a.conjugate ⋏ test a.original

theorem checks_of_twist_sides (rows : Γ ⊢[PRAAx] le one w.profile.rows)
    (rank : Γ ⊢[PRAAx] le (w.selectedRank S t D) w.profile.columns)
    (h : Γ ⊢[PRAAx] w.twistSides S t D u K fill R W c v) :
    Γ ⊢[PRAAx] unitChecks (w.twistBasis S t D) w.frame.cut (w.twistSegment S t D)
      (w.selectedRank S t D) u K fill c v := by
  let a := unitData w.profile w.frame.cut
  let b := margins (unitArch c v) K a.columns fill
  let L := withUnitEntry w.profile w.frame.cut (w.twistSegment S t D)
  exact .andI h.andE₁ (sides_of_basis a L (w.selectedRank S t D) (length w.unitPrefix)
    (w.selectedBasis S t D) u R W b (stores_right w.unitPrefix (w.twistSegment S t D))
    (.andI rows (.andI rank h.andE₂)))

#print axioms support_positive
#print axioms checks_of_twist_sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
