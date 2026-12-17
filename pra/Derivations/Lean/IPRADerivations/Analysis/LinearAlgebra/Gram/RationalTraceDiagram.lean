import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgram

/-! # Build both trace sides from two lattice presentations -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalBlockMatrices (subst_blockDiagMat subst_hcatMat)
open RationalBorderScale (subst_border)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (subst_identityMat subst_matMul)
open RationalMetricGraph (movingTests inverseLast subst_inclusion)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram subst_blockMetric)

structure TraceInputs (n : ℕ) where
  left : CutData n
  right : CutData n
  M : PTm n
  N : PTm n
  f : PTm n

structure TraceDiagram (n : ℕ) where
  E : PTm n
  a : PTm n
  C : PTm n
  g : PTm n
  U : PTm n
  V : PTm n
  left : TraceLift n
  right : TraceLift n
  form : PTm n
  blocks : PTm n
  width : PTm n

variable {n : ℕ}

def TraceInputs.read (x : TraceInputs 2) (w u : PTm n) : TraceInputs n :=
  ⟨x.left.read w u, x.right.read w u, inst2 x.M w u, inst2 x.N w u, inst2 x.f w u⟩

namespace TraceDiagram

def program (d : TraceDiagram n) (mix : Bool) (x : TraceInputs n) : TraceProgram n :=
  let h := two*x.f
  let V := if mix then d.V else d.U
  let H := TracePair.bordered (basisTraceGram d.E d.C h) x.N d.g h
  let s := TracePair.moving d.E d.a d.C d.U x.N d.g h
  let t := TracePair.moving d.E d.a d.C V x.N d.g h
  let j := d.blocks*h
  ⟨d.E, d.a, d.C, d.g, d.U,
    d.left.side x.left s H d.U V x.M x.f j, d.right.side x.right t H d.U V x.M x.f j,
    d.form, d.blocks, d.width⟩

def read (d : TraceDiagram 2) (w u : PTm n) : TraceDiagram n :=
  let get := fun a => inst2 a w u
  ⟨get d.E, get d.a, get d.C, get d.g, get d.U, get d.V, d.left.read w u, d.right.read w u,
    get d.form, get d.blocks, get d.width⟩

theorem read_program (d : TraceDiagram 2) (mix : Bool) (x : TraceInputs 2) (w u : PTm n) :
    (d.program mix x).read w u = (d.read w u).program mix (x.read w u) := by
  cases mix <;>
    simp [program,TraceProgram.read,read,TraceInputs.read,TraceLift.read_side,TracePair.read,
      TracePair.bordered,TracePair.moving,movingTests,inverseLast,inst2,one,two,subst_blockDiagMat,
      subst_hcatMat,subst_border,subst_scaleMat,subst_identityMat,subst_matMul,subst_inclusion,
      subst_ratInv,subst_basisTraceGram,subst_blockMetric,subst_natCode]

#print axioms read_program

end TraceDiagram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
