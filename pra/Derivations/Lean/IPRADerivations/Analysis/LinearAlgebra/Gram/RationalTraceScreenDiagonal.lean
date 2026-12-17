import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairKeyScan

/-! # Equal actions and two positive cut terms on the diagonal mask -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col count)
open MomentParameters (readField readField_at rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload contribution)
open TraceDiagram (storeOrder)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram (MotionPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameAction (Z : MotionPair n) (l : TraceDiagram n) (r : PairRow n) :=
  let h := two*r.f
  let T := basisTraceGram l.E l.C h
  let L := (Z.sourceModel Z.X h).byRank T l.g Z.u h r.x.cut.rank
  let R := (Z.sourceModel Z.Y h).byRank T l.g Z.u h r.y.cut.rank
  let actions := Z.selectActions l L R h
  le one r.x.cut.term ⋏ le one r.y.cut.term ⋏ (actions.U ≐ actions.V)

theorem same_action (d p : TraceDiagram 2) (c : Cut 2) (X F mask A : PTm 2)
    (w M B H m g t f y v cfg k level N E a C P x : PTm n) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter false (labels c X A) (screened X F) mask
    let b := (computed c X).fixedIndex
    let D := diagram d K
    let Z := ((pair K X (correction K A)).motions D.g).read w u
    let r := (p.output false b K).read w u
    let l := (D.prepared b K).read w u
    (Γ ⊢[PRAAx] lt w (count K M B (payload H m z q v x₀))) →
    (Γ ⊢[PRAAx] sameAction Z l r) := by
  intro q z x₀ u K b D Z r l hw
  have codes := pair_actions (Γ := Γ) false d p c K X A w M B H m z g t f y v cfg k level N E a C P x
  have rule := KeyLabels.retained_diagonal (K := key X A b.rank) (W := b.term)
    (X := screened X F) (g := mask) (y := q) (H := H) (s := m) (v := v) (x := x₀) hw
  have read (side : PTm 2) : Γ ⊢[PRAAx] inst2 (readField K side b.term) w u ≐
      contribution b.term K side w u q := readField_at K side b.term w M B H m z q v x₀
  refine .andI (OrderTactics.one_le_of_ne_zero ?_) (.andI (OrderTactics.one_le_of_ne_zero ?_)
    (codes.andE₁.eqSymm.eqTrans (rule.andE₂.andE₂.eqTrans codes.andE₂)))
  · exact .impI (rule.andE₁.wk.impE ((read (row K)).wk.eqSymm.eqTrans Prf.hyp0))
  · exact .impI (rule.andE₂.andE₁.wk.impE ((read (col K)).wk.eqSymm.eqTrans Prf.hyp0))

#print axioms same_action

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
