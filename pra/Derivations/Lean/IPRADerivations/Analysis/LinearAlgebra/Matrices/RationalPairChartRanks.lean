import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairChartRange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePairedChart

/-! # Bound the observed mark range by two local rank lists -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count term_bounds subst_data subst_count)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Reference)
open RationalLatticeBox (FrameLattices RankMap coprimeLevel subst_coprimeLevel)

structure RankTarget (n : ℕ) where
  first : PTm 2
  second : PTm 2
  q : PTm n
  p : PTm n
  left : PTm n
  right : PTm n
  x : PTm n
  y : PTm n

structure ChartMaps (n : ℕ) where
  first : RankMap (n+1)
  second : RankMap (n+1)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def RankTarget.capacity (D : RankTarget n) :=
  rank D.first D.left D.x * rank D.second D.right D.y

def RankTarget.valid (D : RankTarget n) :=
  le one D.q ⋏ le one D.p ⋏ coprimeLevel D.q D.p ⋏ le one D.capacity

namespace TermTable

variable {mixed : Bool} {tag X g label d : PTm 2} {S : Reference} {H s M B z y v x N Y G b r f : PTm n}
  {C : FrameLattices} {T : TermTable} {D : RankTarget n} {A : ChartMaps n}

def reductions (T : TermTable) (C : FrameLattices) (K : PTm 2) (J a r : PTm n)
    (D : RankTarget n) (A : ChartMaps n) :=
  let E := (T.program C K).choices K (var 0) (Syn.shift a)
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    C.chartRanks E.chart E.formCode E.actionCode (Syn.shift r) D.first D.second
      (Syn.shift D.q) (Syn.shift D.p) (Syn.shift D.left) (Syn.shift D.right)
      (Syn.shift D.x) (Syn.shift D.y) A.first A.second)

theorem spanSize_le_of_reductions (valid : Γ ⊢[PRAAx] D.valid)
    (ok : Γ ⊢[PRAAx] T.checks C S mixed tag X g label d H s M B z y v x N Y G b r f)
    (maps : let K := filter mixed tag X g
            let p := payload H s z y v x
            Γ ⊢[PRAAx] T.reductions C K (count K M B p) (data M B p) r D A) :
    let K := filter mixed tag X g
    let p := payload H s z y v x
    Γ ⊢[PRAAx] le (T.spanSize C K (count K M B p) (data M B p)) D.capacity := by
  intro K p
  unfold RankTarget.valid at valid
  ipra_rcases valid as ⟨hq,hp,cop,pos⟩
  have rows := FrameProgram.marked_of_checks (program_checks zero ok (le_refl _))
  refine spanSize_le_of_charts ok pos ?_
  unfold chartBounds
  ipra_enter [hi] with [hq,hp,cop] using [subst_coprimeLevel,subst_count,subst_data,subst_payload,
    RankTarget.capacity,rank,subst_ap2]
  have dataAt := rows.allOpen.wk.impE hi
  have active := dataAt.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have cols := FrameLattices.chart_integral dataAt.andE₂.andE₂.andE₂.andE₁
    (term_bounds hi).andE₁ active
  have entry := maps.allOpen.wk.impE Prf.hyp0
  simp only [Syn.shift,subst_count,subst_data,subst_payload] at entry
  exact FrameLattices.chartCount_le_of_ranks hq hp cop cols entry

#print axioms spanSize_le_of_reductions

end TermTable

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
