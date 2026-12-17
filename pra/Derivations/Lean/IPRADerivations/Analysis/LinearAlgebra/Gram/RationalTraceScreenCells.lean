import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenValues
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCells

/-! # Both cut certificates of a screened pair

The retained contributions supply the two character tests. Only the
geometry and the comparison at equal actions are left at this row. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)
open MomentParameters (rowValues)
open RationalIntegralPlane (flagCharacters)
open RationalMatrixAlgebra (matEq)
open RationalMatrixFamilies.PairScan (nonzeroPair)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram (MotionPair storeOrder keys)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem search_of_entries {p : TraceProgram n} {c : CutData n} {z : FrameModel n} {u N f X : PTm n}
    (size : u = p.g+one+(z.blocks+z.blocks))
    (values : Γ ⊢[PRAAx] entries c.rank c.term c.minor X p.E p.C p.g z.blocks f N)
    (tests : Γ ⊢[PRAAx] flagCharacters X p.g (p.g+one+(z.blocks+z.blocks)) z.blocks (two*f)) :
    Γ ⊢[PRAAx] p.searchCell c z u N f X := by
  rw [size]
  exact .andI values.andE₁ (.andI values.andE₂.andE₁ (.andI values.andE₂.andE₂ (.impI tests.wk)))

def geometry (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) (A : PTm n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let T := basisTraceGram d.E d.C h
  let L := (z.sourceModel z.X h).byRank T d.g z.u h r.x.cut.rank
  let R := (z.sourceModel z.Y h).byRank T d.g z.u h r.y.cut.rank
  let actions := z.selectActions d L R h
  z.sourceGeometry d r A ⋏
    (matEq actions.U actions.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem search_cells (d p : TraceDiagram 2) (c : Cut 2) (K X F A : PTm 2)
    (w M B H m z g t f y v cfg k level N E a C x : PTm n) :
    let u := params M B H m z g t f y v cfg k level N E a C x
    let b := (computed c X).fixedIndex
    let D := diagram d K
    let Z := ((pair K X A).motions D.g).read w u
    let r := (p.output true b K).read w u
    let l := (D.prepared b K).read w u
    (Γ ⊢[PRAAx] nonzeroPair (screened X F) K w u (source N m g t f E C y) m) →
    (Γ ⊢[PRAAx] geometry Z l r (inst2 A w u)) →
    (Γ ⊢[PRAAx] Z.searchCells l r (inst2 A w u)) := by
  intro u b D Z r l nz tests
  have size := (pair K X A).read_size D w u
  have vals := fun side => read_entries (Γ := Γ) D c K side X w M B H m z g t f y v cfg k level N E a C x
  have chars := fun side => read_character (Γ := Γ) K side X F w M B H m z (pw N (two*f)) g t f
    (tables N E C y) v cfg k level N (storeOrder E a C x)
  refine .andI tests.andE₁ (.andI ?_ (.andI ?_ tests.andE₂))
  · exact search_of_entries size (vals (row K)) (chars (row K) nz.andE₁)
  · exact search_of_entries size (vals (col K)) (chars (col K) nz.andE₂)

#print axioms search_of_entries
#print axioms search_cells

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
