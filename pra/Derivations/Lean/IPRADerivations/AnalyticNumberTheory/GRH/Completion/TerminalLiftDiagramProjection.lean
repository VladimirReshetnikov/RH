import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagProjection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagramProgram

/-! # Reading the incoming flag projection from a lift observation

Use the two diagram indices and the profile carried by the query.
The same reader works at every rank. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ThreeBlocks (data)
open GaussianFillingAction (flagProjection subst_flagProjection labelled subst_labelled)
open GaussianFillingBlocks (diagram groups tag subst_groups)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchDiagramPrograms (input)
open TerminalGainArchRowReserve (finalRank)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f c u : PTm n}

def flagSpace (D f r y : PTm n) :=
  flagProjection (labelled tag D (groups f r) (f*y) f y) (f*y)

def spaceAt (rows : PTm 2) (j y : PTm n) :=
  flagSpace (diagramAt rows (monus j one) j y) (count y) (rank j y) (slots y)

def projection (rows : PTm 2) : PTm 2 := spaceAt rows (var 0) (inst1 readProfile (var 1))

ipra_subst flagSpace [subst_flagProjection,subst_labelled,subst_groups]
ipra_subst spaceAt [subst_flagSpace,subst_diagramAt,subst_count,subst_rank,subst_slots]

theorem space_at (rows : PTm 2) (f c u k r a b w j : PTm n) :
    let i := monus j one
    let D := diagram rows f (two*a) (finalRank k i r) (finalRank k j r)
      (data c u (pairT zero (pairT i (input k r a b w))))
    Γ ⊢[PRAAx] spaceAt rows j (profile f c u k r a b w) ≐ flagSpace D f (finalRank k j r) (two*a) := by
  dsimp only [spaceAt]
  ipra_rw [diagram_at] using [subst_flagSpace]
  unfold count rank slots profile input
  ipra_pair_simp using [subst_flagSpace,subst_finalRank]

theorem projection_at (rows : PTm 2) (j t a' X J D k r a b w M L E V l q h U v : PTm n)
    (hcu : Γ ⊢[PRAAx] le (c+u) f) :
    let y := payload f c u k r a b w M L E V
    let i := monus j one
    let d := diagram rows f (two*a) (finalRank k i r) (finalRank k j r)
      (data c u (pairT zero (pairT i (input k r a b w))))
    Γ ⊢[PRAAx] inst2 (projection rows) j (observation t a' X J D y l q h U v) ≐
      flagSpace d f (finalRank k j r) (two*a) := by
  dsimp only
  simp only [projection,inst2,subst_spaceAt,subst_inst1,Syn.subst_var,Matrix.cons_val]
  ipra_rw [read_profile t a' X J D k r a b w M L E V l q h U v hcu] using [subst_spaceAt]
  exact space_at _ _ _ _ _ _ _ _ _ _

#print axioms subst_flagSpace
#print axioms subst_spaceAt
#print axioms space_at
#print axioms projection_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader
