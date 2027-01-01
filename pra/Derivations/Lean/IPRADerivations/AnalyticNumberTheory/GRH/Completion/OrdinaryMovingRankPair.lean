import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankLookup

/-! # Class comparison at a rank tag for different support bounds

The pair comparison keeps both original point codes. At the joint
cutoff it reads the scale and the trace form of the selected order. -/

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
open RationalDoubleCoset (TransportLevel codeRows codeIndex pointCode pairEquivalent
  subst_pairEquivalent)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {M : PRAModel} {z : M.V} {F : TransportLevel} {L : PTm 2}
  {d X c N x t U D A t₁ t₂ : PTm 1}

theorem rank_pair_at_tag (F : TransportLevel) (d X c i j : PTm 1)
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z) :
    let y := pairT t x
    let eqv := fun l W u =>
      let T := atLevel l W
      let h := two*fullCount (num 18480) W
      pairEquivalent F codeRows codeIndex T.E T.a (basisTraceGram T.E T.C h) T.C u h
        T.scale (inst1 c y) i j y ∈ theory M z
    eqv (inst1 (rankInput d) y) (inst1 (rankInput X) y) (inst1 rankValue y) ↔
      eqv (inst1 d x) (inst1 X x) U := by
  dsimp only
  simp only [rankInput_at,← inst1_E,← inst1_a,← inst1_C,← inst1_scale,← inst1_dimension]
  apply mem_iff_iff.mp
  ipra_derive [r]
  have arg := snd_pair (Γ := [inst1 rankValue (pairT t x) ≐ U]) t x
  ipra_rw [inst1_congr (atLevel d X).E arg,inst1_congr (atLevel d X).a arg,
    inst1_congr (atLevel d X).C arg,inst1_congr (atLevel d X).scale arg,
    inst1_congr (two*fullCount (num 18480) X) arg,r]
    using [Fm.iff,subst_pairEquivalent,subst_basisTraceGram]
  exact .iffI (.impI .hyp0) (.impI .hyp0)

theorem FamilyBounds.rank_pair_matches_iff {P : PTm 2}
    (bounds : FamilyBounds M z F (rankInput d) (rankInput X) rankValue c N x)
    (ht : lt t N ∈ theory M z)
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z)
    (f : movingPoint L (inst1 d x) (inst1 X x) U D t₁ ∈ theory M z)
    (g : movingPoint P (inst1 d x) (inst1 X x) U A t₂ ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    let y := pairT t x
    let i := pointCode L D t₁
    let j := pointCode P A t₂
    let T := atLevel (inst1 d x) (inst1 X x)
    let h := two*fullCount (num 18480) (inst1 X x)
    FirstCover.Matches M z R y i j ↔
      pairEquivalent F codeRows codeIndex T.E T.a (basisTraceGram T.E T.C h) T.C U h
        T.scale (inst1 c y) i j y ∈ theory M z := by
  obtain ⟨_,labels⟩ := bounds t ht
  exact (moving_pair_matches_iff labels (moving_point_at_tag r f)
    (moving_point_at_tag r g)).trans (rank_pair_at_tag F d X c _ _ r)

theorem FamilyBounds.rank_pair_lookup_iff {P : PTm 2} {b : PTm 1}
    (bounds : FamilyBounds M z F (rankInput d) (rankInput X) rankValue c N x)
    (s : FirstCover.Simultaneous M z
      (movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c) N b x)
    (ht : lt t N ∈ theory M z)
    (r : (inst1 rankValue (pairT t x) ≐ U) ∈ theory M z)
    (f : movingPoint L (inst1 d x) (inst1 X x) U D t₁ ∈ theory M z)
    (g : movingPoint P (inst1 d x) (inst1 X x) U A t₂ ∈ theory M z) :
    let R := movingRelation F codeRows codeIndex (rankInput d) (rankInput X) rankValue c
    let y := pairT t x
    let i := pointCode L D t₁
    let j := pointCode P A t₂
    let T := atLevel (inst1 d x) (inst1 X x)
    let h := two*fullCount (num 18480) (inst1 X x)
    (FirstCover.code R b y i ≐ FirstCover.code R b y j) ∈ theory M z ↔
      pairEquivalent F codeRows codeIndex T.E T.a (basisTraceGram T.E T.C h) T.C U h
        T.scale (inst1 c y) i j y ∈ theory M z := by
  obtain ⟨_,labels⟩ := bounds t ht
  exact (moving_pair_lookup_iff labels (s t ht) (moving_point_at_tag r f)
    (moving_point_at_tag r g)).trans (rank_pair_at_tag F d X c _ _ r)

#print axioms rank_pair_at_tag
#print axioms FamilyBounds.rank_pair_matches_iff
#print axioms FamilyBounds.rank_pair_lookup_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
