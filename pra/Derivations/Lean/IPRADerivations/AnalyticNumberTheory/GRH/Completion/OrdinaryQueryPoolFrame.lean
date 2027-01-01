import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrame

/-! A full-rank frame close to both sampled tables at a single label
certifies that the fixed determinant is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalRowElimination (shape)
open OrdinaryInvolutionQueryRule (Request)
open TerminalLatticeSample (aligned frameCap frameDemand frame_floor gram_nonzero inverseMesh value_detects)
open TerminalLatticeSource (integers)

theorem live_of_frame {Γ : List (Fm PTm 1)} (p : PoolPlan) (q : Request) (b Y E B R S i : PTm 1)
    (int : Γ ⊢[PRAAx] integers p.polynomial (succ p.degreeIndex))
    (valid : Γ ⊢[PRAAx] TerminalEulerRank.test p.polynomial (succ p.degreeIndex)) :
    let f := (p.input q b).field
    (Γ ⊢[PRAAx] f.fieldTest) →
    (Γ ⊢[PRAAx] shape Y f.rowCount f.columnCount) →
    (Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank Y f.rowCount f.columnCount ≐ f.columnCount) →
    (Γ ⊢[PRAAx] le (frameDemand f Y E B) R) →
    (Γ ⊢[PRAAx] le (inverseMesh f (frameCap f Y)) S) →
    (Γ ⊢[PRAAx] lt i f.degree) →
    (Γ ⊢[PRAAx] aligned f Y E B R (entry (f.sampleList S) i)) →
      (Γ ⊢[PRAAx] p.live q b) := by
  intro f dom s full hr hs hi h
  have hm : Γ ⊢[PRAAx] le one f.degree := Common.one_le_succ p.degreeIndex
  have low := frame_floor f Y E B R S i s full hr hs hi h
  exact p.live_of_gram q b int valid dom (value_detects _ _ _ (gram_nonzero f _ S i hm low))

#print axioms live_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
