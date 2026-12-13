import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSuffix

/-! Only original library entries need partners. The entire
appended interval, including the repeated final address,
is handled uniformly by the identity choice. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open TerminalContext (Uses Consistent close)
open TerminalGeneratorProjection (approx)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem partners_of_prefix {Ω : Set (Fm PTm n)} (max : Maximal Consistent Ω)
    (F m L N u i E R : PTm n) (hi : lt i m ∈ Ω) (rank : TerminalEulerRank.test F m ∈ Ω)
    (hR : le one R ∈ Ω) :
    let C := library L m N
    let W := pool F m C u
    (∀ j : PTm n, lt j (length L) ∈ Ω →
      ∃ k : PTm n, lt k (succ (fstT W)) ∈ Ω ∧
        distanceBounded (point (evaluation W m i k)) (evaluation W m i j) E R ∈ Ω) →
    ∀ j : PTm n, lt j (succ (fstT W)) ∈ Ω →
      ∃ k : PTm n, lt k (succ (fstT W)) ∈ Ω ∧
        approx (point (evaluation W m i k)) (evaluation W m i j) E (limit F m C) R ∈ Ω := by
  intro C W h
  refine partners_of_distances max F m C u i E R hi rank ?_
  intro j hj
  change lt j (succ (fstT W)) ∈ Ω at hj
  rcases TerminalContext.split max
    (close max (Γ := []) (by simp [Uses]) (lt_or_le j (length L))) with early | late
  · exact h j early
  · exact ⟨j,hj,close max (Γ := [lt i m, le (length L) j, le one R, lt j (succ (fstT W))])
      (by simp [Uses,hi,late,hR,hj]) (suffix_distance F m L N u i j E R
        Prf.hyp0 Prf.hyp1 Prf.hyp2 Prf.hyp3)⟩

#print axioms partners_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
