import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenReadAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenMotion

/-! # Both action keys of a pair, for either scan -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)
open MomentParameters (readField)
open RationalMatrixFamilies.PairScan (contribution)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram (storedMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (K A : PTm 2) := readField K (row K) (positive A)

theorem pair_actions (mix : Bool) (d p : TraceDiagram 2) (c : Cut 2) (K X A : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C P x : PTm n) :
    let q := source N m g t f E C (pairT P y)
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let b := (computed c X).fixedIndex
    let D := diagram d K
    let Z := ((pair K X (correction K A)).motions D.g).read w u
    let r := (p.output mix b K).read w u
    let l := (D.prepared b K).read w u
    let h := two*r.f
    let T := basisTraceGram l.E l.C h
    let L := (Z.sourceModel Z.X h).byRank T l.g Z.u h r.x.cut.rank
    let R := (Z.sourceModel Z.Y h).byRank T l.g Z.u h r.y.cut.rank
    let actions := Z.selectActions l L R h
    let code := fun side => contribution (key X A b.rank) K side w u q
    Γ ⊢[PRAAx] (code (row K) ≐ actions.U) ⋏ (code (col K) ≐ actions.V) := by
  intro q u b D Z r l h T L R actions code
  let V := pair K X (correction K A)
  have eq := fun Y i => action_at_rank Z Y (inst2 (correction K A) w u) (inst2 storedMatrix w u)
    r.N l.E l.C l.g r.f i (V.read_chart mix D p b K w u) (V.read_metric mix D p b K w u)
    (V.read_transport mix D p b K w u) (V.read_size D w u)
  have read := fun side => read_action (Γ := Γ) D K side X A b.rank
    w M B H m z g t f y v cfg k level N E a C P x
  have left := eq Z.X r.x.cut.rank
  have right := eq Z.Y r.y.cut.rank
  change actions.U = _ at left
  change actions.V = _ at right
  rw [left,right]
  exact .andI (read (row K)) (read (col K))

#print axioms pair_actions

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
