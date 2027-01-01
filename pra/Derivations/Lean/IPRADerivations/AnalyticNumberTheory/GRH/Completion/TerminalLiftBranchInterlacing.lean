import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingInterlacing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchKept
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCofinalMargin

/-! # Interlacing at the final restriction

Each row of the lower diagram contains the next row of the upper
diagram and the columns kept at that height. The same count of
kept columns works in all three blocks of places. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingBranch (interlacedBlocks)
open LeanProofs.IPRA.Combinatorics.Occupancy (interlaced subst_interlaced three_interlaced)
open LeanProofs.IPRA.Foundations
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchDiagramPrograms (rows input subst_input)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data geometry)
open TerminalRateDiagramRows (edgeRank rowProgram rowData)
open TerminalRateHeckeBudget (cofinal_rank_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def restrictedRows (f : PTm 2) : PTm 2 :=
  let z := sndT (sndT (var 1))
  let i := succ (var 0)
  inst2 f i (var 1) + kept (fstT z) (fstT (sndT z)) i

def lowerProgram := ThreeBlocks.body (restrictedRows (rows true false)) (restrictedRows (rows false true))
  (restrictedRows (rows false false))

theorem restricted_at (f : PTm 2) (i τ j k r a b w : PTm n) :
    let z := pairT τ (pairT j (input k r a b w))
    Γ ⊢[PRAAx] inst2 (restrictedRows f) i z ≐ inst2 f (succ i) z + kept k r (succ i) := by
  dsimp only [input]
  ipra_eval! [restrictedRows,subst_inst2,subst_kept]

theorem interlace_rows (e h : Bool) (j a b w : PTm n) {k r : PTm n} (hk : Γ ⊢[PRAAx] le one k)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (cap : Γ ⊢[PRAAx] le k (succ r)) :
    let z := pairT zero (pairT j (input k r a b w))
    Γ ⊢[PRAAx] interlaced (rows e h) (restrictedRows (rows e h)) (finalRank k j r) z z := by
  intro z
  dsimp only [z,interlaced]
  ipra_enter [hi] with [hk,hr,cap] using [subst_inst2,subst_input,subst_finalRank]
  ipra_scope i sh Δ shifting [j,k,r,a,b,w]
  have eq := restricted_at (Γ := Δ) (rows e h) i zero j' k' r' a' b' w'
  refine .andI ?_ (.impI (le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)).wk)
  ipra_rw [eq,TerminalGainArchDiagramPrograms.read e h (succ i) zero j' k' r' a' b' w',
    TerminalGainArchDiagramPrograms.read e h i zero j' k' r' a' b' w']
  exact size_kept _ _ hk hr cap hi

theorem interlace_blocks (M a b : PTm n) {N y : PTm n}
    (each : ∀ e h, Γ ⊢[PRAAx] interlaced (rows e h) (restrictedRows (rows e h)) N y y) :
    let z := ThreeBlocks.data a b y
    Γ ⊢[PRAAx] interlacedBlocks rowProgram lowerProgram M N z z := by
  have first := each true false
  have middle := each false true
  have last := each false false
  dsimp only [interlacedBlocks]
  ipra_enter [_hp] with [first,middle,last] using [ThreeBlocks.subst_data,subst_interlaced]
  exact three_interlaced _ _ _ first middle last

variable {Δ : List (Fm PTm 1)}

theorem interlace_places (s : Inputs) (x t j : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let z := rowData s x t j
    Δ ⊢[PRAAx] interlacedBlocks rowProgram lowerProgram (fullCount s.leftModulus x) (edgeRank s x t j) z z := by
  intro z
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl _)).andE₁
  ipra_rcases geometry s x t one zero srcF srcG large (le_refl _) as ⟨hx,_,_,cap,_,_,_,high⟩
  have hr : Δ ⊢[PRAAx] le (num 4) (auxiliaryRank x) :=
    le_trans hx (le_trans (le_base_pw (by ipra_le!)) high)
  apply interlace_blocks
  intro e h
  exact interlace_rows e h _ _ _ _ hk hr cap

#print axioms restricted_at
#print axioms interlace_rows
#print axioms interlace_blocks
#print axioms interlace_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
