import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenDiagonalData

/-! # Install the first term's key as the common diagonal action -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row)
open MomentParameters (readField readField_at rowValues shared shared_at)
open TraceDiagram (storeOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def firstDiagram (d : TraceDiagram 2) (c : Cut 2) (K X A : PTm 2) :=
  {diagram d K with U := readField K (row K) (key X A (computed c X).rank)}

theorem read_first (d p : TraceDiagram 2) (c : Cut 2) (K X A : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C P x : PTm n) :
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let b := (computed c X).fixedIndex
    let D := firstDiagram d c K X A
    let Z := ((pair K X (correction K A)).motions D.g).read w u
    let r := (p.output false b K).read w u
    let l := (D.prepared b K).read w u
    Γ ⊢[PRAAx] l.U ≐ firstAction Z l r := by
  intro u b D Z r l
  let q := source N m g t f E C (pairT P y)
  let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
  have eq := pair_actions (Γ := Γ) false d p c K X A w M B H m z g t f y v cfg k level N E a C P x
  exact (readField_at K (row K) (key X A b.rank) w M B H m z q v x₀).eqTrans eq.andE₁

theorem read_positive (p : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (w M B H m z y v cfg k f level N x : PTm n)
    (pos : Γ ⊢[PRAAx] le one f ⋏ le one level ⋏ le one N) :
    let u := RationalMatrixFamilies.PairScan.parameters M B H m z y v cfg (rowValues k f level N x)
    Γ ⊢[PRAAx] TraceProgram.positive ((p.output mix c K).read w u) := by
  intro u
  have e := shared_at (Γ := Γ) w M B H m z y v cfg k f level N x
  change Γ ⊢[PRAAx] le one (inst2 (sndT (fstT shared)) w u) ⋏
    le one (inst2 (fstT (sndT shared)) w u) ⋏ le one (inst2 (sndT (sndT shared)) w u)
  simp only [inst2,subst_fstT,subst_sndT]
  change Γ ⊢[PRAAx] inst2 shared w u ≐ pairT (pairT k f) (pairT level N) at e
  unfold inst2 at e
  ipra_rw [e,fst_pair _ _,snd_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _]
  exact pos

#print axioms read_positive
#print axioms read_first

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
