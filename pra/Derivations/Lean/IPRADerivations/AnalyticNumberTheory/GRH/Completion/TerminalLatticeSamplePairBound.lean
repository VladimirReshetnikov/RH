import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairPartners

/-! The height of the finite library bounds every scalar evaluation.
With this choice of radius the only input to the pairing search
is the existence of a nearby conjugate in the same pool. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalConjugation (point)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open TerminalGeneratorProjection (approx)
open TerminalContext (Uses Consistent close and_mem)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluation_bound (F m L u i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] bounded (evaluation (pool F m L u) m i j) (limit F m L) one := by
  have hm := le_trans (Common.one_le_succ i) hi
  have hz := (div_mod_at (Γ := Γ) (x := j) (.eqRefl (succ (length L)))).andE₂
  exact bound_congr (target_congr m i (pool_at F m L u j)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one (limit_at F m L _ hz) (height_at _ _ _ _ _ hm rank hi))

theorem partners_of_distances {Ω : Set (Fm PTm n)} (max : Maximal Consistent Ω)
    (F m L u i E R : PTm n) (hi : lt i m ∈ Ω) (rank : TerminalEulerRank.test F m ∈ Ω) :
    let W := pool F m L u
    (∀ j : PTm n, lt j (succ (fstT W)) ∈ Ω →
      ∃ k : PTm n, lt k (succ (fstT W)) ∈ Ω ∧
        distanceBounded (point (evaluation W m i k)) (evaluation W m i j) E R ∈ Ω) →
    ∀ j : PTm n, lt j (succ (fstT W)) ∈ Ω →
      ∃ k : PTm n, lt k (succ (fstT W)) ∈ Ω ∧
        approx (point (evaluation W m i k)) (evaluation W m i j) E (limit F m L) R ∈ Ω := by
  intro W h j hj
  obtain ⟨k,hk,dist⟩ := h j hj
  exact ⟨k,hk,and_mem max dist (close max (Γ := [lt i m, TerminalEulerRank.test F m])
    (by simp [Uses,hi,rank]) (evaluation_bound F m L u i j Prf.hyp0 Prf.hyp1))⟩

#print axioms evaluation_bound
#print axioms partners_of_distances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
