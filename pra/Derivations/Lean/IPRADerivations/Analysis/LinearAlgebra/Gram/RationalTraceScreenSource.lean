import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPair

/-! # Source geometry from individual terms in one residue class

The correction and residue depend on the output. The motion may
depend on the term as well. No pairwise assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralPlane (positiveAction lattice subst_positiveAction subst_lattice)
open RationalLatticeBox (rectKey subst_rectKey)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSplitColumn (unitVolume)
open RationalStarAlgebraTraceForm (traceForm basisTraceGram subst_traceForm subst_basisTraceGram)

namespace RationalSplitColumn

ipra_subst unitVolume [RationalArgmin.subst_rationalEq,GaussianRationalL1.subst_scalarAbs,
  RationalScalarDeterminantGaussianEmbedding.subst_determinant,GaussianRationalSyntheticBounds.subst_natCode]

end RationalSplitColumn

namespace PairedDiscriminants.TraceScreen

variable {n : ℕ} {Γ : List (Fm PTm n)}

def single (X A R g t f N E a C M : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let d := u*h
  let W := traceForm (basisTraceGram E C h) (lattice N g t h) u h
  let T := positiveAction A N g t h
  le one g ⋏ isBlockAlgMat E a g g h A ⋏ unitVolume A (g*h) ⋏
    isBlockAlgMat E a u u h X ⋏ integerMatrix X d ⋏ rectKey X d d M ≐ R ⋏
    matEq (metricGram (metricGram W T d d) X d d) W d d

ipra_subst single [subst_isBlockAlgMat,RationalSplitColumn.subst_unitVolume,subst_integerMatrix,
  subst_rectKey,subst_matEq,subst_metricGram,subst_traceForm,subst_basisTraceGram,subst_lattice,
  subst_positiveAction]

theorem pair_of_single {z : TraceDiagram.MotionPair n} {l : TraceDiagram n} {r : PairRow n}
    {A R : PTm n}
    (metric : z.G = lattice r.N l.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N l.g z.blocks (two*r.f))
    (size : z.u = l.g+one+(z.blocks+z.blocks))
    (left : Γ ⊢[PRAAx] single z.X A R l.g z.blocks r.f r.N l.E l.a l.C r.M)
    (right : Γ ⊢[PRAAx] single z.Y A R l.g z.blocks r.f r.N l.E l.a l.C r.M) :
    Γ ⊢[PRAAx] z.sourceGeometry l r A := by
  dsimp only [TraceDiagram.MotionPair.sourceGeometry,sourceForms]
  rw [metric,transport,size]
  dsimp only [single] at left right
  ipra_rcases left as ⟨pos,lin,vol,hx,ix,rx,gx⟩
  ipra_rcases right as ⟨_,_,_,hy,iy,ry,gy⟩
  exact .andI pos (.andI lin (.andI hx (.andI hy (.andI vol
    (.andI ix (.andI iy (.andI (rx.eqTrans ry.eqSymm) (.andI gx gy))))))))

#print axioms subst_single
#print axioms pair_of_single

end PairedDiscriminants.TraceScreen
end LeanProofs.IPRA.Analysis
