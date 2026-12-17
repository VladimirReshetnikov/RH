import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCells
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankPrograms

/-! # Verify the computed ranks and determinant sizes at every retained pair -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem MotionPair.search_at {A : PTm n} (m : MotionPair n) (base t : TraceDiagram n) (r : PairRow n)
    (X q D i P L R : PTm n)
    (metric : m.G = RationalIntegralPlane.lattice r.N base.g m.blocks (two*r.f))
    (chart : m.chart = RationalIntegralPlane.coordinates P r.N base.g m.blocks (two*r.f))
    (transport : m.transport = RationalIntegralPlane.positiveAction A r.N base.g m.blocks (two*r.f))
    (size : m.u = base.g+one+(m.blocks+m.blocks))
    (values : m.hasTests base r)
    (eq : t = m.installSections (m.selectActions base L R (two*r.f)) L R (two*r.f))
    (left : let h := two*r.f
            L = (m.sourceModel m.X h).byRank (basisTraceGram base.E base.C h) base.g m.u h r.x.cut.rank)
    (right : let h := two*r.f
             R = (m.sourceModel m.Y h).byRank (basisTraceGram base.E base.C h) base.g m.u h r.y.cut.rank)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (good : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] base.fits r m.u)
    (data : Γ ⊢[PRAAx] (t.atRow true r).orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity t.E t.a t.C P r.N (two*r.f)) :
    (Γ ⊢[PRAAx] m.searchCells base r A) →
    (Γ ⊢[PRAAx] ((t.atRow true r).normalized r).rankedEntry) := by
  intro test
  subst t L R
  exact MotionPair.ranked_search metric chart transport size values good fit indices
    norm test data

#print axioms MotionPair.search_at

namespace LatticePair

def searchRows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u : PTm n) :=
  let z := v.motions d.g
  let s := z.rankSections d c K
  let p := (s.program z d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    (z.read (var 0) (Syn.shift u)).searchCells t r
      (inst2 v.positive (var 0) (Syn.shift u)))

theorem search_ranked (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :
    let z := v.motions d.g
    let d' := (z.withTests d c K).limited c K z.u
    let s := z.rankSections d' c K
    let p := (s.program z d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities true c K J u) →
    (Γ ⊢[PRAAx] p.indexRows true c K J u) →
    (Γ ⊢[PRAAx] v.searchRows d' c K J u) →
    (Γ ⊢[PRAAx] (p.output true c K).rankedTable J u) := by
  intro z d' s p pos ord sims indices checks
  let r := (p.output true c K).read (var 0) (Syn.shift u)
  let m := z.read (var 0) (Syn.shift u)
  refine .allI (.impI ?_)
  have row := checks.allOpen.wk.impE Prf.hyp0
  have norm := sims.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have good := pos.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    (z.withTests d c K) p true c K z.u (var 0) (Syn.shift u)
  let base := (d'.prepared c K).read (var 0) (Syn.shift u)
  unfold output
  rw [TraceProgram.read_raw,read_source]
  exact m.search_at base (p.read (var 0) (Syn.shift u)) r (Syn.shift X) (Syn.shift q) (Syn.shift D)
    (Syn.shift i) (inst2 storedMatrix (var 0) (Syn.shift u))
    (inst2 s.left (var 0) (Syn.shift u)) (inst2 s.right (var 0) (Syn.shift u))
    (v.read_metric true d p c K (var 0) (Syn.shift u))
    (v.read_chart true d p c K (var 0) (Syn.shift u))
    (v.read_transport true d p c K (var 0) (Syn.shift u)) (v.read_size d (var 0) (Syn.shift u))
    (z.read_tests true d p c K (var 0) (Syn.shift u))
    (z.read_selected d' s.left s.right c K (var 0) (Syn.shift u))
    (z.read_rank_sections d' p c K (var 0) (Syn.shift u)).1
    (z.read_rank_sections d' p c K (var 0) (Syn.shift u)).2
    (indices.allOpen.wk.impE Prf.hyp0) good fit data norm row

#print axioms search_ranked

end LatticePair
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
