import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameMoves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrames

/-! # The remaining span and index checks for one change of frame -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra

open RationalBlockTriangular (matAdd)
open RationalCommonIndex (frameIndex)
open RationalFrameTransport (family)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalSplitColumn (transition)

structure FrameSpan (n : ℕ) where
  inclusion : PTm n
  columns : PTm n
  width : PTm n
  values : PTm n
  coords : PTm n
  image : PTm n
  correction : PTm n

namespace FrameSpan

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {u v : FrameLift n} {x y : Side n} {R E P j t d M I : PTm n}

def build (s : FrameSpan n) (u v : FrameLift n) (d : PTm n) : Side.Frame n :=
  ⟨transition v.matrix u.matrix d, v.quotient u d, s.inclusion, s.columns, s.width,
    s.values, s.coords, s.image, s.correction⟩

def checks (s : FrameSpan n) (x y : Side n) (E F H Q j t d I : PTm n) :=
  let m := x.generators
  let k := y.generators
  let a := m+x.cut.p
  let w := s.width
  let A := family E x.columns s.inclusion d j m x.cut.p
  integerRect s.inclusion d m ⋏ matEq (matMul F s.inclusion t d m) x.target t m ⋏
    integerRect s.columns d w ⋏ integerRect s.values k w ⋏
    matEq (matMul H s.columns t d w) (matMul y.target s.values t k w) t w ⋏
    matEq s.inclusion (matMul s.columns s.coords d w m) d m ⋏
    matEq (matMul Q A d d a) (matAdd (matMul s.columns s.image d w a)
      (matMul s.correction (matMul F A t d a) d t a) d a) d a ⋏
    le (frameIndex s.columns d w) I

theorem valid {s : FrameSpan n} (hu : Γ ⊢[PRAAx] u.reduced R M d)
    (hv : Γ ⊢[PRAAx] v.reduced R M d) (ie : Γ ⊢[PRAAx] integerRect E d j)
    (ex : Γ ⊢[PRAAx] matEq (matMul (u.project P t d) E t d j) x.map t j)
    (ey : Γ ⊢[PRAAx] matEq (matMul (v.project P t d) E t d j) y.map t j)
    (ok : Γ ⊢[PRAAx] s.checks x y E (u.project P t d) (v.project P t d) (v.quotient u d) j t d I) :
    Γ ⊢[PRAAx] (s.build u v d).valid x y E (u.project P t d) (v.project P t d) j t d M I := by
  have move := FrameLift.change P t hv hu
  exact .andI ie (.andI ok.andE₁ (.andI move.andE₁ (.andI ex (.andI ok.andE₂.andE₁
    (.andI ey (.andI move.andE₂.andE₁ (.andI move.andE₂.andE₂ ok.andE₂.andE₂)))))))

#print axioms valid

end FrameSpan

end LeanProofs.IPRA.Analysis.PairedDiscriminants
