import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairKeyScan

/-! # Equal actions on the mixed mask force a zero cut term -/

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
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem labelled_cell (d p : TraceDiagram 2) (c : Cut 2) (X F mask A : PTm 2)
    (w M B H m g t f y v cfg k level N E a C P x : PTm n) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter true (labels c X A) (screened X F) mask
    let b := (computed c X).fixedIndex
    let D := diagram d K
    let Z := ((pair K X (correction K A)).motions D.g).read w u
    let r := (p.output true b K).read w u
    let l := (D.prepared b K).read w u
    (Γ ⊢[PRAAx] lt w (count K M B (payload H m z q v x₀))) →
    (Γ ⊢[PRAAx] Z.sourceGeometry l r (inst2 (correction K A) w u)) →
    (Γ ⊢[PRAAx] geometry Z l r (inst2 (correction K A) w u)) := by
  intro q z x₀ u K b D Z r l hw src
  have codes := pair_actions (Γ := Γ) true d p c K X A w M B H m z g t f y v cfg k level N E a C P x
  have rule := KeyLabels.retained_mixed (K := key X A b.rank) (W := b.term)
    (X := screened X F) (g := mask) (y := q) (H := H) (s := m) (v := v) (x := x₀) hw
  have read (side : PTm 2) : Γ ⊢[PRAAx] inst2 (readField K side b.term) w u ≐
      contribution b.term K side w u q := readField_at K side b.term w M B H m z q v x₀
  let h := two*r.f
  let T := basisTraceGram l.E l.C h
  let L := (Z.sourceModel Z.X h).byRank T l.g Z.u h r.x.cut.rank
  let R := (Z.sourceModel Z.Y h).byRank T l.g Z.u h r.y.cut.rank
  let actions := Z.selectActions l L R h
  let e := matEq actions.U actions.V ((l.g+one)*h) ((l.g+one)*h)
  refine .andI src (.impI ?_)
  have same := equal_action_code (Γ := e :: Γ) (z := Z) (d := l) (L := L) (R := R) (h := h) Prf.hyp0
  have zeroes := rule.wk.impE (codes.andE₁.wk.eqTrans (same.eqTrans codes.andE₂.wk.eqSymm))
  change (e :: Γ) ⊢[PRAAx] (inst2 (readField K (row K) b.term) w u ≐ zero ⋎
    inst2 (readField K (col K) b.term) w u ≐ zero)
  ipra_rw [(read (row K)).wk,(read (col K)).wk]
  exact zeroes

#print axioms labelled_cell

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
