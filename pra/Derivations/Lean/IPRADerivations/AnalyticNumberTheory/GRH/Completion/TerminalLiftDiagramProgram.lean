import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagramReader
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Foundations.ThreeBlocks

/-! # Computing lift dimensions from the observation

Two indices determine a diagram. The first specifies the column
heights while the second specifies the ambient dimension. At level j
the incoming space uses j minus one (truncated) and j respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingBlocks (diagram subst_diagram)
open LeanProofs.IPRA.Foundations.ThreeBlocks (data subst_data)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchDiagramPrograms (input subst_input)
open TerminalGainArchRowReserve (finalRank)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f c u : PTm n}

def count (y : PTm n) := fstT (fstT y)
def slots (y : PTm n) := two*fstT (sndT (sndT (sndT y)))
def rank (j y : PTm n) := finalRank (fstT (sndT y)) j (fstT (sndT (sndT y)))

def diagramAt (rows : PTm 2) (i j y : PTm n) :=
  let args := pairT (sndT (fstT y)) (pairT zero (pairT i (sndT y)))
  diagram rows (count y) (slots y) (rank i y) (rank j y) args

def width (rows : PTm 2) (j y : PTm n) :=
  retainedFillingCount (diagramAt rows (monus j one) j y) (count y * slots y)

def dimension (rows : PTm 2) : PTm 2 := width rows (var 0) (inst1 readProfile (var 1))

ipra_subst count
ipra_subst slots
ipra_subst rank
ipra_subst diagramAt
ipra_subst width

theorem diagram_at (rows : PTm 2) (f c u k r a b w i j : PTm n) :
    Γ ⊢[PRAAx] diagramAt rows i j (profile f c u k r a b w) ≐
      diagram rows f (two*a) (finalRank k i r) (finalRank k j r)
        (data c u (pairT zero (pairT i (input k r a b w)))) := by
  dsimp only [diagramAt,profile,count,slots,rank,input]
  ipra_pair_simp using [subst_diagram,subst_finalRank]

theorem width_at (rows : PTm 2) (f c u k r a b w j : PTm n) :
    let i := monus j one
    let D := diagram rows f (two*a) (finalRank k i r) (finalRank k j r)
      (data c u (pairT zero (pairT i (input k r a b w))))
    Γ ⊢[PRAAx] width rows j (profile f c u k r a b w) ≐ retainedFillingCount D (f*(two*a)) := by
  dsimp only
  unfold width
  ipra_rw [diagram_at] using [subst_retainedFillingCount]
  unfold count slots profile input
  ipra_pair_simp using [subst_retainedFillingCount]

theorem dimension_at (rows : PTm 2) (j t a' X J D k r a b w M L E V l q h U v : PTm n)
    (hcu : Γ ⊢[PRAAx] le (c+u) f) :
    let y := payload f c u k r a b w M L E V
    let i := monus j one
    let d := diagram rows f (two*a) (finalRank k i r) (finalRank k j r)
      (data c u (pairT zero (pairT i (input k r a b w))))
    Γ ⊢[PRAAx] inst2 (dimension rows) j (observation t a' X J D y l q h U v) ≐
      retainedFillingCount d (f*(two*a)) := by
  dsimp only
  simp only [dimension,inst2,subst_width,subst_inst1,Syn.subst_var,Matrix.cons_val]
  ipra_rw [read_profile t a' X J D k r a b w M L E V l q h U v hcu] using [subst_width]
  exact width_at _ _ _ _ _ _ _ _ _ _

#print axioms subst_count
#print axioms subst_slots
#print axioms subst_rank
#print axioms subst_diagramAt
#print axioms subst_width
#print axioms diagram_at
#print axioms width_at
#print axioms dimension_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagramReader
