import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointRelation
import IPRADerivations.Foundations.GeneratedModels.FirstCoverLabels

/-! # Bounding first occurrences using the labels from each point table

The comparison and row mask stay fixed. The labeling program may depend
on the number of rows, the common cutoff and the model parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {N y B : PTm 1}

def activeRow (M : PRAModel) (x : M.V) (mask : PTm 2) (y i : PTm 1) :=
  neg (inst2 mask i y ≐ zero) ∈ theory M x

theorem point_labels (F : TransportLevel) (L V : PTm 2) (E a C U h K c w : PTm 1)
    (index : PTm 2) (z : PTm 1)
    (b : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (table : ∀ i j, lt i N ∈ theory M x → lt j N ∈ theory M x →
      activeRow M x (isometricMask L V E a C U h) y i →
      activeRow M x (isometricMask L V E a C U h) y j →
      (lt (inst2 index i z) B ⋏ Fm.iff (inst2 index i z ≐ inst2 index j z)
        (familyEquivalent F L V N (inst1 E y) (inst1 a y) (inst1 C y) (inst1 U y) (inst1 h y)
          (inst1 K y) (inst1 c y) i j y)) ∈ theory M x) :
    FirstCover.Labels M x (pointRelation F L V E a C U h K c w) N y B
      (activeRow M x (isometricMask L V E a C U h) y) := by
  constructor
  · intro i j _ _ hit
    unfold FirstCover.Matches at hit
    exact mem_and_iff.mp (ipra_fact [hit] => pointRelation_active hit)
  refine ⟨index,z,?_⟩
  intro i j hi hj ai aj
  obtain ⟨low,eq⟩ := mem_and_iff.mp (table i j hi hj ai aj)
  unfold activeRow at ai aj
  have cmp := ipra_fact [b,tr,hi,hj,ai,aj] => pointRelation_table F K c w b tr hi hj ai aj
  exact ⟨low,(mem_iff_iff.mp eq).trans (mem_iff_iff.mp cmp).symm⟩

#print axioms point_labels

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
