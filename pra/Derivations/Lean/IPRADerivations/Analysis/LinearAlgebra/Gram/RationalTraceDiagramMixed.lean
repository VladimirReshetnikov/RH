import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramLifts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMixedChecks

/-! # Compute the constraint and image matrices of the mixed comparison -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open TraceProgram (positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : TraceDiagram n} {r : PairRow n}

structure Mixed (n : ℕ) extends Witness n where
  g : PTm n
  G : PTm n
  L : PTm n
  W : PTm n

def matrices (d : TraceDiagram n) (r : PairRow n) (z : Mixed n) : TraceProgram.Lifts n :=
  let b := (d.g+one)*(two*r.f)
  ⟨d.frames true r z.toWitness, d.V, z.u, z.g, d.left.a, z.G, d.left.image b, d.right.image b,
    d.left.kernel, d.right.kernel, z.L, z.W⟩

def mixedComparison (d : TraceDiagram n) (r : PairRow n) (z : Mixed n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let a := z.u*h
  let p := d.atRow true r
  let G := traceForm (basisTraceGram d.E d.C h) z.G z.u h
  let T := (d.frames true r z.toWitness).back.move
  d.left.m+d.left.k ≐ a ⋏ d.right.m+d.right.k ≐ a ⋏ d.right.a ≐ z.g*h ⋏
    isBlockAlgMat d.E d.a z.u z.u h z.G ⋏ integerMatrix z.G a ⋏
    isBlockAlgMat d.E d.a (d.g+one) z.u h (d.right.image b) ⋏
    isBlockAlgMat d.E d.a z.u z.u h T ⋏ isBlockAlgMat d.E d.a z.g z.u h d.right.kernel ⋏
    differenceIdentity (p.target r.N h) (p.metric r.N h) d.U d.V (d.left.image b) (d.right.image b)
      G T d.left.kernel d.right.kernel z.L z.W a b d.left.a (z.g*h) ⋏
    (matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

def mixed (d : TraceDiagram n) (r : PairRow n) (z : Mixed n) :=
  d.geometry true r z.toWitness ⋏ d.mixedComparison r z

theorem mixed_of_lifts {z : Mixed n} (calcData : Γ ⊢[PRAAx] d.bothLifted true r z.toWitness)
    (ok : Γ ⊢[PRAAx] d.mixedComparison r z) :
    Γ ⊢[PRAAx] (d.atRow true r).mixed r (d.matrices r z) := by
  dsimp only [mixedComparison] at ok
  ipra_rcases ok as ⟨dl,dr,kr,hg,ig,hB,hw,hs,link,off⟩
  have second := calcData.andE₁
  have both := calcData.andE₂
  have x := TraceLift.change_dimensions both.andE₂.andE₁ (.eqRefl _) dl
  have y := TraceLift.change_dimensions both.andE₂.andE₂ kr dr
  refine .andI both.andE₁ (.andI second (.andI hg (.andI ig (.andI hB (.andI hw
    (.andI hs (.andI x (.andI y (.andI link ?_)))))))))
  change Γ ⊢[PRAAx] matEq d.U d.V _ _ ⟶
    (r.x.cut.term*d.left.scale ≐ zero ⋎ r.y.cut.term*d.right.scale ≐ zero)
  ipra_enter [eq] with [off]
  ipra_rcases off.impE eq as hx | hy
  · exact .orI₁ ((congrMul hx (.eqRefl _)).eqTrans (zero_mul _))
  · exact .orI₂ ((congrMul hy (.eqRefl _)).eqTrans (zero_mul _))

theorem mixed_checks {z : Mixed n} (pos : Γ ⊢[PRAAx] positive r)
    (ok : Γ ⊢[PRAAx] d.mixed r z) :
    Γ ⊢[PRAAx] (d.atRow true r).mixed r (d.matrices r z) :=
  mixed_of_lifts (lifts pos ok.andE₁) ok.andE₂

#print axioms mixed_of_lifts
#print axioms mixed_checks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
