import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileCases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramProfile
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramShape

/-! # Columns of the three diagrams at a lift

The source rank bounds the heights. The target rank supplies the
dimension of each matrix. All places have the same number of slots,
and unused slots are columns of height zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (tag groups diagram three_profiles)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchDiagramPrograms (input rows)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)}

def rowProgram := ThreeBlocks.body (rows true false) (rows false true) (rows false false)

def rowData (s : Inputs) (x t j : PTm 1) :=
  let z := data s x t one zero
  let k := z.rank
  let b := z.base
  let r := auxiliaryRank x
  let param := pairT zero (pairT j (input k r (x*b) b (offWeight x z.far b)))
  ThreeBlocks.data (totalPlaceCount x) (length z.places) param

def blockWidth (s : Inputs) (x t : PTm 1) := two*(x*(data s x t one zero).base)

def edgeRank (s : Inputs) (x t j : PTm 1) :=
  finalRank (data s x t one zero).rank j (auxiliaryRank x)

def edgeDiagram (s : Inputs) (x t j : PTm 1) :=
  diagram rowProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t j) (edgeRank s x t (succ j)) (rowData s x t j)

theorem rank_step (s : Inputs) (x t j : PTm 1) :
    Γ ⊢[PRAAx] le (edgeRank s x t j) (edgeRank s x t (succ j)) :=
  add_le_add₂ (le_refl _) (mul_le_mul_right _ (le_succ_self j))

theorem edge_profiles (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] le j (data s x t one zero).lifts) :
    let W := blockWidth s x t
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] edgeProfiles s x t j tag (edgeDiagram s x t j) (f*W) W := by
  have part := eq_add_of_le
    (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have fit (e h : Bool) := edge_decreasing e h s x t j srcF srcG six large hj
  exact three_profiles (edgeRank s x t (succ j)) part
    (fit true false) (fit false true) (fit false false)

#print axioms rank_step
#print axioms edge_profiles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
