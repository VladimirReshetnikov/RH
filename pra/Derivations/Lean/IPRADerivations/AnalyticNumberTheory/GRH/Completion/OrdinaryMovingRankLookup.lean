import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankBounds

/-! # Comparing class indices at a common rank tag

Read the order from the original input and the rank from its tag.
A transport at that rank is recognized
by the actual comparison test, independently of the list cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.ClockedDescent (inst1_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open RationalDoubleCoset (TransportLevel codeRows codeIndex pointCode point_at_rank
  accepts equivalentAt equivalent_of_accepts subst_equivalentAt)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {M : PRAModel} {z : M.V} {F : TransportLevel} {L : PTm 2}
  {d X c N x t U D t₁ t₂ γ : PTm 1}

theorem moving_point_at_tag
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z)
    (point : movingPoint L (inst1 d x) (inst1 X x) U D t₁ ∈ theory M z) :
    movingPoint L (inst1 (rankInput d) (pairT t x)) (inst1 (rankInput X) (pairT t x))
      (inst1 rankValue (pairT t x)) D t₁ ∈ theory M z := by
  dsimp only [movingPoint] at point ⊢
  rw [← inst1_E,← inst1_a,← inst1_C,← inst1_dimension] at point
  rw [rankInput_at,rankInput_at,← inst1_E,← inst1_a,← inst1_C,← inst1_dimension]
  have arg : (x ≐ sndT (pairT t x)) ∈ theory M z := by
    ipra_derive []
    exact (snd_pair t x).eqSymm
  exact point_at_rank point arg (ipra_fact [r] => r.eqSymm)

theorem rank_equivalent_at_tag (F : TransportLevel) (L : PTm 2) (d X c D t₁ t₂ : PTm 1)
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z) :
    let y := pairT t x
    let eqv := fun l W u =>
      let T := atLevel l W
      let h := two*fullCount (num 18480) W
      equivalentAt F L T.E T.a (basisTraceGram T.E T.C h) u h D (inst1 c y) t₁ t₂ ∈ theory M z
    eqv (inst1 (rankInput d) y) (inst1 (rankInput X) y) (inst1 rankValue y) ↔
      eqv (inst1 d x) (inst1 X x) U := by
  dsimp only
  simp only [rankInput_at,← inst1_E,← inst1_a,← inst1_C,← inst1_dimension]
  apply mem_iff_iff.mp
  ipra_derive [r]
  have arg := snd_pair (Γ := [inst1 rankValue (pairT t x) ≐ U]) t x
  ipra_rw [inst1_congr (atLevel d X).E arg,inst1_congr (atLevel d X).a arg,
    inst1_congr (atLevel d X).C arg,inst1_congr (two*fullCount (num 18480) X) arg,r]
    using [Fm.iff,subst_equivalentAt,subst_basisTraceGram]
  exact .iffI (.impI .hyp0) (.impI .hyp0)

theorem FamilyBounds.rank_lookup_iff {b : PTm 1}
    (bounds : FamilyBounds M z F (rankInput d) (rankInput X) rankValue c N x)
    (s : FirstCover.Simultaneous M z
      (movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c) N b x)
    (ht : lt t N ∈ theory M z)
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z)
    (f : movingPoint L (inst1 d x) (inst1 X x) U D t₁ ∈ theory M z)
    (g : movingPoint L (inst1 d x) (inst1 X x) U D t₂ ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    let idx := fun v => FirstCover.code R b (pairT t x) (pointCode L D v)
    let T := atLevel (inst1 d x) (inst1 X x)
    let h := two*fullCount (num 18480) (inst1 X x)
    (idx t₁ ≐ idx t₂) ∈ theory M z ↔
      equivalentAt F L T.E T.a (basisTraceGram T.E T.C h) U h D
        (inst1 c (pairT t x)) t₁ t₂ ∈ theory M z := by
  obtain ⟨_,labels⟩ := bounds t ht
  exact (moving_lookup_iff labels (s t ht) (moving_point_at_tag r f)
    (moving_point_at_tag r g)).trans (rank_equivalent_at_tag F L d X c D t₁ t₂ r)

theorem FamilyBounds.rank_match_of_accepts
    (bounds : FamilyBounds M z F (rankInput d) (rankInput X) rankValue c N x)
    (ht : lt t N ∈ theory M z)
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z)
    (f : movingPoint L (inst1 d x) (inst1 X x) U D t₁ ∈ theory M z)
    (g : movingPoint L (inst1 d x) (inst1 X x) U D t₂ ∈ theory M z)
    (accepted : let T := atLevel (inst1 d x) (inst1 X x)
                let h := two*fullCount (num 18480) (inst1 X x)
                accepts F L T.E T.a (basisTraceGram T.E T.C h) U h D
                  (inst1 c (pairT t x)) γ t₁ t₂ ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    FirstCover.Matches M z R (pairT t x) (pointCode L D t₁) (pointCode L D t₂) := by
  obtain ⟨_,labels⟩ := bounds t ht
  refine (moving_matches_iff labels (moving_point_at_tag r f)
    (moving_point_at_tag r g)).mpr ?_
  apply (rank_equivalent_at_tag F L d X c D t₁ t₂ r).mpr
  ipra_derive [accepted]
  exact equivalent_of_accepts accepted

#print axioms rank_equivalent_at_tag
#print axioms FamilyBounds.rank_lookup_iff
#print axioms moving_point_at_tag
#print axioms FamilyBounds.rank_match_of_accepts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
