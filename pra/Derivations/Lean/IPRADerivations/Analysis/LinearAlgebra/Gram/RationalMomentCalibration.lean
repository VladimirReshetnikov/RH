import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentWitness

/-! # Calibrating pair witnesses to common moment parameters

Read the two size estimates at the original row. Only the configuration,
parity and the target power need the common parameter values. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates
  (mixedData sameData subst_mixedData subst_sameData)
open RationalMatrixFamilies.PairData (subst_matchesPair)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H P b W I L R k f M : PTm n}
variable {cfg : PTm 1} {out piece left right : PTm 2}
variable {N w u z A B s i j l a : PTm n}

private theorem even_of_eq {q : PTm n} (h : Γ ⊢[PRAAx] q ≐ k)
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two) : Γ ⊢[PRAAx] q ≐ two*quo q two :=
  h.eqTrans (even.eqTrans (congrMul (.eqRefl _) (congrAp2 quoF h.eqSymm (.eqRefl _))))

theorem mixed_calibrated (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.mixedTable N u) (hw : Γ ⊢[PRAAx] lt w N)
    (ho : Γ ⊢[PRAAx] inst2 out w u ≐ i) (hp : Γ ⊢[PRAAx] inst2 piece w u ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 left w u ≐ l) (hr : Γ ⊢[PRAAx] inst2 right w u ≐ a)
    (config : Γ ⊢[PRAAx] inst1 cfg u ≐
      mixedData b (k*f) M (W*I) (W*(pw M (k*f)*I)) (pw (pw b (num 5)) (k*f)))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two) :
    let r := p.read w u
    (Γ ⊢[PRAAx] r.k ≐ k) → (Γ ⊢[PRAAx] r.f ≐ f) → (Γ ⊢[PRAAx] r.M ≐ M) →
    (Γ ⊢[PRAAx] r.rank ≐ zero ⟶ (r.x.cut.term ≐ zero ⋏ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] r.pairSize r.x.cut H A s P b W I R L) →
    (Γ ⊢[PRAAx] r.pairSize r.y.cut H B s P b W I R L) →
    (Γ ⊢[PRAAx] (p.programs cfg out piece left right).mixed.matchesPair H A B s P
      (pw b (k*f)) N u i j l a w) := by
  intro r hk hf hm vanish hx hy
  ipra_rw [←hk,←hf] using [subst_matchesPair]
  refine p.mixed_witness h hw ho hp hl hr (config.eqTrans ?_) ?_ vanish hx hy
  · ipra_rw* [←hk,←hf,←hm] using [subst_mixedData]
  · exact even_of_eq hk even

theorem diagonal_calibrated (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.sameTable N u z) (hw : Γ ⊢[PRAAx] lt w N)
    (ho : Γ ⊢[PRAAx] inst2 out w u ≐ i) (hp : Γ ⊢[PRAAx] inst2 piece w u ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 left w u ≐ l) (hr : Γ ⊢[PRAAx] inst2 right w u ≐ a)
    (config : Γ ⊢[PRAAx] inst1 cfg u ≐ sameData (pw z k) L (W*(R*(s*s))))
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two) :
    let r := p.read w u
    (Γ ⊢[PRAAx] r.k ≐ k) → (Γ ⊢[PRAAx] r.f ≐ f) →
    (Γ ⊢[PRAAx] r.pairSize r.x.cut H A s P b W I R L) →
    (Γ ⊢[PRAAx] r.pairSize r.y.cut H B s P b W I R L) →
    (Γ ⊢[PRAAx] (p.programs cfg out piece left right).diagonal.matchesPair H A B s P
      (pw b (k*f)) N u i j l a w) := by
  intro r hk hf hx hy
  ipra_rw [←hk,←hf] using [subst_matchesPair]
  refine p.diagonal_witness h hw ho hp hl hr (config.eqTrans ?_) ?_ hx hy
  · ipra_rw [←hk] using [subst_sameData]
  · exact even_of_eq hk even

#print axioms mixed_calibrated
#print axioms diagonal_calibrated

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
