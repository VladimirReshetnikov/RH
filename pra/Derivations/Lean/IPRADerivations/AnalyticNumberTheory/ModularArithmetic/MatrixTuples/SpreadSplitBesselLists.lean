import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairChartRanks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselChartBasis

/-! # Building the paired list reductions from local bases

The marked list checks already give integral columns of each
nonempty chart. Read the two bases at its actual address. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows.ChartBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (Reference)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.FilteredTriples (count term_bounds subst_count)
open LeanProofs.IPRA.Foundations.FilteredTriples renaming data → tripleData, subst_data → subst_tripleData
open RationalLatticeBox (FrameLattices)
open RationalMatrixFamilies.PairScan

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {mixed : Bool} {tag X g label d : PTm 2} {S : Reference}
  {H s M B z y v x N Y G b t j q p r k f : PTm n}
  {C : FrameLattices} {T : TermTable} {D : ChartBasis (n+1)}

def target (q p r k f : PTm n) : RankTarget n :=
  let d := k+(two*r+one)
  ⟨keep,keep,q,p,Tuple.total q d f,Tuple.total p d f,params q r k f,params p r k f⟩

def maps (D : ChartBasis (n+1)) (C : FrameLattices) (T : TermTable) (K : PTm 2)
    (a t q p r k f : PTm n) : ChartMaps n :=
  let E := (T.program C K).choices K (var 0) (Syn.shift a)
  let read := fun A m => localMap A C E.chart E.formCode E.actionCode (Syn.shift t)
    (Syn.shift m) (Syn.shift r) (Syn.shift k) (Syn.shift f)
  ⟨read D.first q,read D.second p⟩

def listTests (D : ChartBasis (n+1)) (C : FrameLattices) (T : TermTable) (K : PTm 2)
    (J a t q p r k f : PTm n) :=
  let E := (T.program C K).choices K (var 0) (Syn.shift a)
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    D.tests C E.chart E.formCode E.actionCode (Syn.shift t)
      (Syn.shift q) (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift f))

theorem reductions (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ok : Γ ⊢[PRAAx] T.checks C S mixed tag X g label d H s M B z y v x N Y G b t j)
    (bases : let K := filter mixed tag X g
             let u := payload H s z y v x
             Γ ⊢[PRAAx] D.listTests C T K (count K M B u) (tripleData M B u) t q p r k f) :
    let K := filter mixed tag X g
    let u := payload H s z y v x
    let a := tripleData M B u
    Γ ⊢[PRAAx] T.reductions C K (count K M B u) a t (target q p r k f) (D.maps C T K a t q p r k f) := by
  intro K u a
  have rows := FrameProgram.marked_of_checks (TermTable.program_checks zero ok (le_refl _))
  unfold a u K TermTable.reductions
  ipra_enter [hi] with [hq,hp] using [subst_count,subst_tripleData,subst_payload,target,Tuple.subst_total,subst_params]
  have dataAt := rows.allOpen.wk.impE hi
  have active := dataAt.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have cols := FrameLattices.chart_integral dataAt.andE₂.andE₂.andE₂.andE₁
    (term_bounds hi).andE₁ active
  have entry := bases.allOpen.wk.impE Prf.hyp0
  simp only [Syn.shift,subst_count,subst_tripleData,subst_payload] at entry
  have result := ranks hq hp cols entry
  simpa only [maps,FrameProgram.tableChoices,Syn.shift,subst_tripleData,subst_payload,one,two] using result

#print axioms reductions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows.ChartBasis
