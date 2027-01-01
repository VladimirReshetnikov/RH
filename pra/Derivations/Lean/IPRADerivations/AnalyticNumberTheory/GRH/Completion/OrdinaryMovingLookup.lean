import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLabels

/-! # Classifying arbitrary finite-support points of the moving order

Use one list of codes regardless of the program that supplied a
point. Queries to the index program may exceed the cutoff used
to build the representative list. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Stable code)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open RationalDoubleCoset (TransportLevel codeRows codeIndex pointCode pointAt isometricPoint
  equivalentAt point_matches point_matches_iff pairEquivalent pair_matches_iff)
open RationalStarAlgebraTraceForm (basisTraceGram)

def movingPoint (L : PTm 2) (d X U D t : PTm 1) :=
  let T := atLevel d X
  let h := two*fullCount (num 18480) X
  isometricPoint L T.E T.a (basisTraceGram T.E T.C h) U h D t

variable {M : PRAModel} {x : M.V} {F : TransportLevel} {L : PTm 2}
variable {d X U c K y b D t u : PTm 1}

private theorem read_point
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x) :
    let T := atLevel d X
    pointAt L T.E T.a T.C U (two*fullCount (num 18480) X) y D t ∈ theory M x := by
  dsimp only [pointAt]
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension]
  exact f

theorem moving_active
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x) :
    RationalDoubleCoset.activeRow M x (movingMask codeRows codeIndex d X U) y (pointCode L D t) :=
  RationalDoubleCoset.point_active (read_point f)

theorem moving_lookup
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x)
    (s : Stable M x (movingRelation F codeRows codeIndex d X U c) b y)
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d X U c
    let i := pointCode L D t
    let j := code R b y i
    lt j (FirstCover.length R b y) ∈ theory M x ∧
      FirstCover.Matches M x R y (FirstCover.entry R b y j) i :=
  s.code_spec (point_matches (moving_labels codeRows codeIndex bounds) (read_point f))

theorem moving_matches_iff
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x)
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x)
    (g : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D u ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d X U c
    let T := atLevel (inst1 d y) (inst1 X y)
    let h := two*fullCount (num 18480) (inst1 X y)
    FirstCover.Matches M x R y (pointCode L D t) (pointCode L D u) ↔
      equivalentAt F L T.E T.a (basisTraceGram T.E T.C h) (inst1 U y) h D (inst1 c y) t u ∈ theory M x := by
  let m := fullCount (num 18480) X
  have test := point_matches_iff (F := F) (K := (atLevel d X).scale) (c := c)
    (w := m*m*(two+two*OrdinaryTwistParameter.coefficient d)) (by
    rw [inst1_E,inst1_a,inst1_C,inst1_dimension]
    ipra_derive [bounds]
    exact trace_basis_at_level _ _ bounds.andE₁) (by
    unfold m
    rw [inst1_E,inst1_C,inst1_dimension,inst1_weight]
    ipra_derive []
    exact metric_weight _ _) (read_point f) (read_point g)
  dsimp only at test
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension] at test
  exact test

theorem moving_lookup_iff
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x)
    (s : Stable M x (movingRelation F codeRows codeIndex d X U c) b y)
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x)
    (g : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D u ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d X U c
    let idx := fun v => code R b y (pointCode L D v)
    let T := atLevel (inst1 d y) (inst1 X y)
    let h := two*fullCount (num 18480) (inst1 X y)
    (idx t ≐ idx u) ∈ theory M x ↔
      equivalentAt F L T.E T.a (basisTraceGram T.E T.C h) (inst1 U y) h D (inst1 c y) t u ∈ theory M x := by
  have labels := moving_labels codeRows codeIndex bounds
  exact (s.code_iff (FirstCover.Labels.symmetricOnSelf labels)
    (point_matches labels (read_point f)) (point_matches labels (read_point g))).symm.trans
    (moving_matches_iff bounds f g)

theorem moving_pair_matches_iff {P : PTm 2} {A : PTm 1}
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x)
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x)
    (g : movingPoint P (inst1 d y) (inst1 X y) (inst1 U y) A u ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d X U c
    let T := atLevel (inst1 d y) (inst1 X y)
    let h := two*fullCount (num 18480) (inst1 X y)
    let i := pointCode L D t
    let j := pointCode P A u
    FirstCover.Matches M x R y i j ↔
      pairEquivalent F codeRows codeIndex T.E T.a (basisTraceGram T.E T.C h)
        T.C (inst1 U y) h T.scale (inst1 c y) i j y ∈ theory M x := by
  let m := fullCount (num 18480) X
  have test := pair_matches_iff (F := F) (K := (atLevel d X).scale) (c := c)
    (w := m*m*(two+two*OrdinaryTwistParameter.coefficient d)) (by
    rw [inst1_E,inst1_a,inst1_C,inst1_dimension]
    ipra_derive [bounds]
    exact trace_basis_at_level _ _ bounds.andE₁) (by
    unfold m
    rw [inst1_E,inst1_C,inst1_dimension,inst1_weight]
    ipra_derive []
    exact metric_weight _ _) (read_point f) (read_point g)
  dsimp only at test
  rw [inst1_E,inst1_a,inst1_C,inst1_dimension,inst1_scale] at test
  exact test

theorem moving_pair_lookup_iff {P : PTm 2} {A : PTm 1}
    (bounds : labelBounds F (inst1 d y) (inst1 X y) (inst1 U y) K (inst1 c y) ∈ theory M x)
    (s : Stable M x (movingRelation F codeRows codeIndex d X U c) b y)
    (f : movingPoint L (inst1 d y) (inst1 X y) (inst1 U y) D t ∈ theory M x)
    (g : movingPoint P (inst1 d y) (inst1 X y) (inst1 U y) A u ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d X U c
    let T := atLevel (inst1 d y) (inst1 X y)
    let h := two*fullCount (num 18480) (inst1 X y)
    let i := pointCode L D t
    let j := pointCode P A u
    (code R b y i ≐ code R b y j) ∈ theory M x ↔
      pairEquivalent F codeRows codeIndex T.E T.a (basisTraceGram T.E T.C h)
        T.C (inst1 U y) h T.scale (inst1 c y) i j y ∈ theory M x := by
  have labels := moving_labels codeRows codeIndex bounds
  exact (s.code_iff (FirstCover.Labels.symmetricOnSelf labels)
    (point_matches labels (read_point f)) (point_matches labels (read_point g))).symm.trans
    (moving_pair_matches_iff bounds f g)

#print axioms moving_pair_matches_iff
#print axioms moving_pair_lookup_iff
#print axioms moving_matches_iff
#print axioms moving_active
#print axioms moving_lookup
#print axioms moving_lookup_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
