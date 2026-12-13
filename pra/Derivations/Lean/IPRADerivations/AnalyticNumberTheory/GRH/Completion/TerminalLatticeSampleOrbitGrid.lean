import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRankCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePackets

/-! Choose one mesh before evaluating the translate program. Allow
an arbitrary additional precision for local tests. Neither the
eventual rank nor either list of packet addresses enters the choice. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalGramProducer (Rates)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRankRowBound (rank_le_rows)
open SpreadColumnBasis (boundary)
open SpreadGreedyStack (datum score rankBody)

variable {Γ : List (Fm PTm 1)}

theorem grid_mono (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins)
    {r v : PTm 1} (h : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] le (grid a L r z b) (grid a L v z b) := by
  have e : Γ ⊢[PRAAx] le (a.jointPrice r z (prior a L b)) (a.jointPrice v z (prior a L b)) :=
    add_le_add₂ (add_le_add₂ (demand_mono _ _ _ _ _ _ _ h) (le_refl _)) (le_refl _)
  exact mesh_mono _ _ _ (Common.succ_le_succ (charge_mono _ _ _ e))

def plannedGrid (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (E V spare : PTm 1) :=
  combinedGrid a L a.columns z b (filledLoss a b E) V + spare

theorem grid_of_rank (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (E V spare J J' : PTm 1)
    {r : PTm 1} (h : Γ ⊢[PRAAx] le r a.columns) :
    let d := packetData a J J'
    Γ ⊢[PRAAx] le (combinedGrid d L r z b (filledLoss d b E) V) (plannedGrid a L z b E V spare) :=
  le_trans (add_le_add₂ (grid_mono a L z b h) (le_refl _)) (le_add_right _ _)

theorem orbit_grid (S : Inputs) (n t M : PTm 1) (T : PTm 3) (j d m x : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (E V spare J J' : PTm 1) :
    let y := datum j d a.columns m x
    let r := SpreadGreedyScalar.rank S n t M (score T) (rankBody T) a.columns m y
    let A := packetData a J J'
    Γ ⊢[PRAAx] le (combinedGrid A L r z b (filledLoss A b E) V) (plannedGrid a L z b E V spare) := by
  intro y r A
  have data := (SpreadGreedyStack.fields (Γ := Γ) j d a.columns m x).andE₂.andE₂
  have eq := boundary S n t M T a.columns m y data.andE₁ data.andE₂
  exact grid_of_rank a L z b E V spare J J' (le_congr eq.eqSymm (.eqRefl _) (rank_le_rows _ _ _))

#print axioms grid_mono
#print axioms grid_of_rank
#print axioms orbit_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
