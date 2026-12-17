import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenSameCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeDiagonal

/-! # Diagonal rows with computed action and cut data

Supply the two lattice checks and the two index bounds under the
computed cell facts. The scan proves those facts and the positivity
part of the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count subst_count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload subst_payload)
open TraceDiagram (storeOrder storedMatrix DiagonalAttachments MotionPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def remaining (Z : MotionPair n) (l : TraceDiagram n) (r : PairRow n)
    (P A W q D i b : PTm n) (s : DiagonalAttachments n) :=
  let a := Z.u*(two*r.f)
  sameCell Z l r ⟶ Z.latticeDataAt false l r P A W q D i ⋏
    s.first.check l.left.R a r.f b ⋏ s.second.check l.right.R a r.f b

theorem comparison {Z : MotionPair n} {l : TraceDiagram n} {r : PairRow n}
    {P A W q D i b : PTm n} {s : DiagonalAttachments n}
    (cell : Γ ⊢[PRAAx] sameCell Z l r)
    (test : Γ ⊢[PRAAx] remaining Z l r P A W q D i b s) :
    Γ ⊢[PRAAx] Z.latticeDataAt false l r P A W q D i ⋏ Z.originalComparison l r s b := by
  have data := test.impE cell
  exact .andI data.andE₁ (.andI cell.andE₁.andE₁ (.andI cell.andE₁.andE₂.andE₁ data.andE₂))

def diagonalRows (d : TraceDiagram 2) (c : Cut 2) (K X A : PTm 2)
    (J u b W Q R i : PTm n) (s : DiagonalAttachments (n+1)) :=
  let D := diagram d K
  let Z := (pair K X (correction K A)).motions D.g
  let cuts := (computed c X).fixedIndex
  let p := (Z.graphProgram D).prepared cuts K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output false cuts K).read (var 0) (Syn.shift u)
    let l := (D.prepared cuts K).read (var 0) (Syn.shift u)
    remaining (Z.read (var 0) (Syn.shift u)) l r (inst2 storedMatrix (var 0) (Syn.shift u))
      (inst2 (correction K A) (var 0) (Syn.shift u))
      (Syn.shift W) (Syn.shift Q) (Syn.shift R) (Syn.shift i) (Syn.shift b) s)

theorem labelled_diagonal (d : TraceDiagram 2) (c : Cut 2) (X F mask A : PTm 2)
    (M B H m g t f y v cfg k level N E a C P x b W Q R i : PTm n) (s : DiagonalAttachments (n+1)) :
    let q := source N m g t f E C (pairT P y)
    let z := pairT B q
    let x₀ := pairT cfg (rowValues k f level N (storeOrder E a C (pairT P x)))
    let u := params M B H m z g t f (pairT P y) v cfg k level N E a C (pairT P x)
    let K := PairScan.filter false (labels c X A) (screened X F) mask
    let J := count K M B (payload H m z q v x₀)
    let V := pair K X (correction K A)
    let D := diagram d K
    let Z := V.motions D.g
    let cuts := (computed c X).fixedIndex
    (Γ ⊢[PRAAx] diagonalRows d c K X A J u b W Q R i s) →
    (Γ ⊢[PRAAx] Z.sameRows (correction K A) D cuts K J u b W Q R i s) := by
  intro q z x₀ u K J V D Z cuts src
  let p := (Z.graphProgram D).prepared cuts K
  refine .allI (.impI (comparison ?_ (src.allOpen.wk.impE Prf.hyp0)))
  have hw : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift J) := Prf.hyp0
  simp only [J,x₀,u,z,q,Syn.shift,subst_params,subst_count,subst_payload,subst_source,
    TraceDiagram.subst_storeOrder,rowValues,subst_pairT] at hw ⊢
  exact diagonal_cell d p c X F mask A (var 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw

#print axioms comparison
#print axioms labelled_diagonal

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
