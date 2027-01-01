import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramEdge

/-! # Identifying the two diagram quantities in the weighted grid estimate

At a single lift we list the places carrying the excess first, then
the heavy places, then the remaining places. Each block uses the row
lengths of the corresponding diagram in the edge price. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (heightSum profileBlock profile_start profile_extend profile_total)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open SpreadColumnBasis.Short (heights)
open SpreadMassFibers (covers)
open TerminalGainArchDiagramPrograms (input rows)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)} {g : PTm 2} {D d y : PTm 1}

def edgeProfiles (s : Inputs) (x t j : PTm 1) (g : PTm 2) (D d y : PTm 1) :=
  let z := data s x t one zero
  let c := totalPlaceCount x
  let u := length z.places
  let f := fullCount s.leftModulus x
  let b := z.base
  let r := auxiliaryRank x
  let N := finalRank z.rank j r
  let arg := pairT zero (pairT j (input z.rank r (x*b) b (offWeight x z.far b)))
  profileBlock g D d N y zero c (rows true false) arg ⋏
    profileBlock g D d N y c u (rows false true) arg ⋏
    profileBlock g D d N y (c+u) (monus f (c+u)) (rows false false) arg

theorem edge_of_profiles (s : Inputs) (x t j : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (hN : Γ ⊢[PRAAx] heights D d (finalRank (data s x t one zero).rank j (auxiliaryRank x)))
    (all : Γ ⊢[PRAAx] covers g d (fullCount s.leftModulus x) y)
    (p : Γ ⊢[PRAAx] edgeProfiles s x t j g D d y) :
    let N := finalRank (data s x t one zero).rank j (auxiliaryRank x)
    Γ ⊢[PRAAx] GaussianFillingAction.rowFactor g D d (fullCount s.leftModulus x) N y ≐
      edgeFactor s x t j ⋏ heightSum D d ≐ edgeDegree s x t j := by
  have partition := eq_add_of_le (TerminalGainArchPlacePartition.cofinal s x t large hq six).andE₂
  have first := profile_start hN p.andE₁
  have both := profile_extend hN first p.andE₂.andE₁
  exact profile_total all partition (profile_extend hN both p.andE₂.andE₂)

#print axioms edge_of_profiles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
