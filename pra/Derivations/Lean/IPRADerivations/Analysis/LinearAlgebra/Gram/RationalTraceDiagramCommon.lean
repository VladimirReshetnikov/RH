import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramLatticeRows

/-! # Build a mixed comparison using a single frame chart -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)

structure CommonFrame (n : ℕ) where
  u : PTm n
  G : PTm n
  pair : FramePair n
  base : FrameModel n
  motion : PTm n
  coords : PTm n
  left : TraceLift.Corrections n
  right : TraceLift.Corrections n

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

def CommonFrame.witness (z : CommonFrame n) (X q D i : PTm n) : Witness n :=
  ⟨z.u, X, q, D, i, z.pair, z.base, z.base.changeMotion z.motion z.coords, z.left, z.right⟩

def CommonFrame.build (z : CommonFrame n) (d : TraceDiagram n) (r : PairRow n)
    (X q D i : PTm n) : Mixed n :=
  let h := two*r.f
  let H := (d.atRow true r).metric r.N h
  let t := z.base.changeMotion z.motion z.coords
  let p := d.g*h
  let a := z.u*h
  ⟨z.witness X q D i, z.base.blocks+z.base.blocks, z.G,
    z.base.firstCorrection t H p h a, z.base.secondCorrection t H p h a⟩

def commonComparison (d : TraceDiagram n) (r : PairRow n) (z : CommonFrame n) (X q D i : PTm n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let a := z.u*h
  let w := z.witness X q D i
  let g := z.base.blocks+z.base.blocks
  let G := traceForm (basisTraceGram d.E d.C h) z.G z.u h
  let T := (d.frames true r w).back.move
  d.left.m+d.left.k ≐ a ⋏ d.right.m+d.right.k ≐ a ⋏ d.left.a ≐ g*h ⋏ d.right.a ≐ g*h ⋏
    isBlockAlgMat d.E d.a z.u z.u h z.G ⋏ integerMatrix z.G a ⋏
    matEq (matMul z.base.motion T a a a) z.motion a a ⋏ matEq z.base.metric G a a ⋏
    TraceProgram.chartMaps z.base d.g z.u h (d.left.image b) d.left.kernel ⋏
    TraceProgram.chartMaps w.secondModel d.g z.u h (d.right.image b) d.right.kernel ⋏
    (matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem resize_left {G H U V P Q J K R S L T a b r s r' : PTm n}
    (eq : Γ ⊢[PRAAx] r ≐ r')
    (ok : Γ ⊢[PRAAx] differenceIdentity G H U V P Q J K R S L T a b r' s) :
    Γ ⊢[PRAAx] differenceIdentity G H U V P Q J K R S L T a b r s := by
  ipra_rw [eq] using [subst_differenceIdentity]
  exact ok

theorem comparison_of_common {z : CommonFrame n} {X q D i : PTm n}
    (hn : Γ ⊢[PRAAx] le one r.N)
    (ord : Γ ⊢[PRAAx] (d.atRow true r).orderData r.f X q D i)
    (geo : Γ ⊢[PRAAx] d.latticeData true r (z.witness X q D i))
    (ok : Γ ⊢[PRAAx] d.commonComparison r z X q D i) :
    Γ ⊢[PRAAx] d.mixedComparison r (z.build d r X q D i) := by
  have field := (TraceProgram.of_order r.N ord).andE₁
  dsimp only [commonComparison] at ok
  ipra_rcases ok as ⟨dl,dr,kl,kr,hg,ig,step,metric,a,b,off⟩
  have calcData := TraceProgram.chart_comparison (z := z.base) (F := z.motion)
    (coords := z.coords) hn field geo.andE₁ geo.andE₂.andE₁ step metric a b
  ipra_rcases calcData as ⟨im,tr,ker,link⟩
  refine .andI dl (.andI dr (.andI kr (.andI hg (.andI ig (.andI im (.andI tr
    (.andI ker (.andI ?_ off))))))))
  exact resize_left kl link

#print axioms comparison_of_common

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
