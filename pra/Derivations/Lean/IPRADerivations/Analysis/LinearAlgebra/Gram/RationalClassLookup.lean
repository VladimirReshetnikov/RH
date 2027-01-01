import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCodedComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointLabels

/-! # Looking up arbitrary rational points in a complete class list

Use a common input program and a common support for the two points.
Their codes can exceed the list cutoff. The index computation still
tests exactly whether one rational isometry transports the points. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches Labels Stable code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {F : TransportLevel} {L : PTm 2}
variable {E a C U h K c w B b y D t u : PTm 1}

def pointAt (L : PTm 2) (E a C U h y D t : PTm 1) :=
  isometricPoint L (inst1 E y) (inst1 a y) (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y))
    (inst1 U y) (inst1 h y) D t

theorem point_active (f : pointAt L E a C U h y D t ∈ theory M x) :
    activeRow M x (isometricMask codeRows codeIndex E a C U h) y (pointCode L D t) := by
  unfold activeRow
  ipra_derive [f]
  exact (pointCode_mask_iff L E a C U h D t y).iffMpr f

theorem point_matches {R : PTm 3}
    (labels : ∀ N, Labels M x R N y B (activeRow M x (isometricMask codeRows codeIndex E a C U h) y))
    (f : pointAt L E a C U h y D t ∈ theory M x) :
    Matches M x R y (pointCode L D t) (pointCode L D t) := by
  refine ((labels (succ (pointCode L D t))).self_iff ?_).mpr (point_active f)
  ipra_derive []
  exact Order.lt_succ_of_le (le_refl _)

theorem point_matches_iff
    (basis : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (f : pointAt L E a C U h y D t ∈ theory M x)
    (g : pointAt L E a C U h y D u ∈ theory M x) :
    let R := pointRelation F codeRows codeIndex E a C U h K c w
    Matches M x R y (pointCode L D t) (pointCode L D u) ↔
      equivalentAt F L (inst1 E y) (inst1 a y) (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y))
        (inst1 U y) (inst1 h y) D (inst1 c y) t u ∈ theory M x := by
  dsimp only
  unfold Matches
  rw [pointRelation_at]
  unfold pointAt at f g
  apply mem_iff_iff.mp
  ipra_derive [basis,tr,f,g]
  exact coded_comparison F (inst1 K y) (inst1 c y) y basis tr f g

theorem lookup_iff
    (s : Stable M x (pointRelation F codeRows codeIndex E a C U h K c w) b y)
    (labels : ∀ N, Labels M x (pointRelation F codeRows codeIndex E a C U h K c w) N y B
      (activeRow M x (isometricMask codeRows codeIndex E a C U h) y))
    (basis : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (f : pointAt L E a C U h y D t ∈ theory M x)
    (g : pointAt L E a C U h y D u ∈ theory M x) :
    let R := pointRelation F codeRows codeIndex E a C U h K c w
    let idx := fun v => code R b y (pointCode L D v)
    (idx t ≐ idx u) ∈ theory M x ↔
      equivalentAt F L (inst1 E y) (inst1 a y) (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y))
        (inst1 U y) (inst1 h y) D (inst1 c y) t u ∈ theory M x := by
  refine (s.code_iff (Labels.symmetricOnSelf labels) (point_matches labels f)
    (point_matches labels g)).symm.trans ?_
  exact point_matches_iff basis tr f g

/-- With different support bounds the two points are compared at their joint cutoff. -/
theorem pair_matches_iff {A : PTm 1} {P : PTm 2}
    (basis : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (f : pointAt L E a C U h y D t ∈ theory M x)
    (g : pointAt P E a C U h y A u ∈ theory M x) :
    let R := pointRelation F codeRows codeIndex E a C U h K c w
    let i := pointCode L D t
    let j := pointCode P A u
    Matches M x R y i j ↔
      pairEquivalent F codeRows codeIndex (inst1 E y) (inst1 a y)
        (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 C y) (inst1 U y)
        (inst1 h y) (inst1 K y) (inst1 c y) i j y ∈ theory M x := by
  dsimp only
  unfold Matches
  rw [pointRelation_at]
  unfold pointAt at f g
  apply mem_iff_iff.mp
  ipra_derive [basis,tr,f,g]
  exact pairTest_iff F (inst1 K y) (inst1 c y) basis tr (coded_test y f) (coded_test y g)

theorem pair_lookup_iff {A : PTm 1} {P : PTm 2}
    (s : Stable M x (pointRelation F codeRows codeIndex E a C U h K c w) b y)
    (labels : ∀ N, Labels M x (pointRelation F codeRows codeIndex E a C U h K c w) N y B
      (activeRow M x (isometricMask codeRows codeIndex E a C U h) y))
    (basis : traceBasis (inst1 E y) (inst1 a y) (inst1 C y) (inst1 h y) ∈ theory M x)
    (tr : (matTrace (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 h y)
      ≐ natCode (inst1 w y)) ∈ theory M x)
    (f : pointAt L E a C U h y D t ∈ theory M x)
    (g : pointAt P E a C U h y A u ∈ theory M x) :
    let R := pointRelation F codeRows codeIndex E a C U h K c w
    let i := pointCode L D t
    let j := pointCode P A u
    (code R b y i ≐ code R b y j) ∈ theory M x ↔
      pairEquivalent F codeRows codeIndex (inst1 E y) (inst1 a y)
        (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) (inst1 C y) (inst1 U y)
        (inst1 h y) (inst1 K y) (inst1 c y) i j y ∈ theory M x := by
  refine (s.code_iff (Labels.symmetricOnSelf labels) (point_matches labels f)
    (point_matches labels g)).symm.trans ?_
  exact pair_matches_iff basis tr f g

#print axioms pair_matches_iff
#print axioms pair_lookup_iff
#print axioms point_matches_iff
#print axioms point_active
#print axioms point_matches
#print axioms lookup_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
