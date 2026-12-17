import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryRead

/-! # Evaluate the level basis and the two splittings under a row lookup -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open GaussianRationalSyntheticBounds (subst_natCode)
open RationalBlockMatrices (subst_vcatMat subst_hcatMat)
open RationalImageLattice (subst_basis subst_preimage)
open RationalIntegralProjection (subst_rank subst_sectionOf)
open RationalIntegralSplitting (Adapted subst_coords subst_nullity subst_head)
open RationalIntegralSplitting.Adapted (subst_extraCoords)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra (subst_matMul)
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalSelectedTests (forms subst_dualTests)
open RationalSplitRefinement (subst_rectangularBlock subst_refineMap)
open RationalStarAlgebraTraceForm (subst_basisTraceGram)

variable {n : ℕ}

def CutData.read (x : CutData 2) (w u : PTm n) : CutData n :=
  let get := fun a => inst2 a w u
  ⟨get x.rank, get x.term, get x.minor, get x.index, get x.weight⟩

namespace TraceLift

def read (l : TraceLift 2) (w u : PTm n) : TraceLift n :=
  let get := fun a => inst2 a w u
  ⟨get l.A, get l.B, get l.C, get l.D, get l.X, get l.Z, get l.L, get l.F,
    get l.R, get l.W, get l.G, get l.Y, get l.a, get l.m, get l.k, get l.scale, get l.weight⟩

theorem read_side (l : TraceLift 2) (x : CutData 2) (s : TracePair 2)
    (H U V M f j : PTm 2) (w u : PTm n) :
    let get := fun a => inst2 a w u
    (l.side x s H U V M f j).read w u =
      (l.read w u).side (x.read w u) (s.read w u) (get H) (get U) (get V) (get M) (get f) (get j) := by
  simp [side,integral,read,CutData.read,TracePair.read,Side.read,Cut.read,TracePair.tests,
    TracePair.trace,CutData.computeSide,CutData.assemble,Cut.width,Cut.commonPart,Cut.tailPart,
    Cut.tailLift,Cut.projectedColumns,Adapted.choose,Adapted.forward,Adapted.restore,forms,inst2,
    two,one,subst_transpose,subst_natCode,subst_vcatMat,subst_hcatMat,subst_basis,subst_preimage,
    subst_rank,subst_sectionOf,subst_coords,subst_nullity,subst_head,subst_extraCoords,
    RationalIntegralProjection.subst_map,subst_scaleMat,subst_matMul,subst_matSub,subst_ratInv,
    subst_dualTests,subst_rectangularBlock,subst_refineMap,subst_basisTraceGram,
    Cut.subst_commonSelector,Cut.subst_tailSelector]

#print axioms read_side

end TraceLift

end LeanProofs.IPRA.Analysis.PairedDiscriminants
