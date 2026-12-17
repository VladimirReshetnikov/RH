import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFlagMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagReversal

/-! # Reading a trace cell by cancellation on its individual contribution

Only the shared branch uses the contribution. A finite sum with
sign-reversing permutations suffices for the sign law on that branch. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalGreedySubspaceSelection (matSum)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalTailSystem (reversals twists_of_reversals)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i M m t h : PTm n}

def signCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (A u N f X M m : PTm n) :=
  let h := two*f
  let d := u*h
  let R := sourceProducts X N p.g z.blocks h d
  x.rank ≐ cutRank X (p.g*h) d z.blocks h ⋏
    p.termValue x z u N f X ⋏ x.minor ≐ cutSize R z.blocks h N x.rank ⋏
    (le x.rank z.blocks ⟶ p.flagSelectedSign A X N u z.blocks h M m)

theorem twists_of_sum {F L R : PTm 2} {k y : PTm n}
    (value : Γ ⊢[PRAAx] matEq M (matSum F k y m) m m) :
    let B := inclusions (p.g*h) h (t*h)
    let G := p.flagMetric A N u t h
    (Γ ⊢[PRAAx] reversals F L R k y m p.E p.a G (matMul X B (u*h) (u*h) (t*h+h)) B u t h) →
    (Γ ⊢[PRAAx] p.flagSignTwists A X N u t h M m) := by
  intro B G laws
  exact twists_of_reversals value laws

/-- The search is run on the original two flags, before the correction.
The representation and its sample action can both use the resulting j. -/
theorem selected_of_correlations {G L R T r P Q : PTm 2} {k b d y : PTm n} :
    let F := inclusions (p.g*h) h (t*h)
    let D := matMul X F (u*h) (u*h) (t*h+h)
    let j := RationalTailSystem.failedProbe D F u t h
    let H := p.flagMetric A N u t h
    (Γ ⊢[PRAAx] lt j t ⟶ matEq M (RationalTailSystem.amplitude G L R k b d m y) m m) →
    (Γ ⊢[PRAAx] lt j t ⟶ RationalTailSystem.sampleAction G L R T r P Q k b d m y
      p.E p.a H D F u j h) →
    (Γ ⊢[PRAAx] p.flagSelectedSign A X N u t h M m) := by
  intro F D j H value action
  exact RationalTailSystem.selected_of_samples value action

theorem CellSource.search_of_signs (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (kept : Γ ⊢[PRAAx] neg (matEq M (zeroMat m m) m m))
    (ok : Γ ⊢[PRAAx] p.signCell x z A u N f X M m) :
    Γ ⊢[PRAAx] p.searchCell x z u N f X := by
  dsimp only [signCell] at ok
  ipra_rcases ok as ⟨rank,value,size,laws⟩
  refine .andI rank (.andI value (.andI size (.impI ?_)))
  exact a.wk.characters_of_selected_sign lin.wk kept.wk (laws.wk.impE Prf.hyp0)

#print axioms twists_of_sum
#print axioms selected_of_correlations
#print axioms CellSource.search_of_signs

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
