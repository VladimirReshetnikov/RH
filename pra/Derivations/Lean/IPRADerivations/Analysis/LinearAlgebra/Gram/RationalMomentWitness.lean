import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentSplit

/-! # Read pair witnesses from two local moment comparisons

A diagonal row uses only the second conclusion. A mixed row also
uses simultaneous vanishing at rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalMatrixFamilies (PairData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H Z m P b W I L R C D X : PTm n}

open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Rates (mixedData sameData)

variable {cfg : PTm 1} {out piece left right : PTm 2}
variable {N w u z A B s i j l a : PTm n}

theorem mixed_witness (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.mixedTable N u) (hw : Γ ⊢[PRAAx] lt w N)
    (ho : Γ ⊢[PRAAx] inst2 out w u ≐ i) (hp : Γ ⊢[PRAAx] inst2 piece w u ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 left w u ≐ l) (hr : Γ ⊢[PRAAx] inst2 right w u ≐ a) :
    let r := p.read w u
    let t := r.k*r.f
    (Γ ⊢[PRAAx] inst1 cfg u ≐ mixedData b t r.M (W*I) (W*(pw r.M t*I)) (pw (pw b (num 5)) t)) →
    (Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) →
    (Γ ⊢[PRAAx] r.rank ≐ zero ⟶ (r.x.cut.term ≐ zero ⋏ r.y.cut.term ≐ zero)) →
    (Γ ⊢[PRAAx] r.pairSize r.x.cut H A s P b W I R L) →
    (Γ ⊢[PRAAx] r.pairSize r.y.cut H B s P b W I R L) →
    (Γ ⊢[PRAAx] (p.programs cfg out piece left right).mixed.matchesPair H A B s P (pw b t)
      N u i j l a w) := by
  intro r t config hk vanish hx hy
  refine p.mixed_match h hw ho hp hl hr config hk (hx.andE₁.impE ?_) (hy.andE₁.impE ?_)
  · exact .impI (vanish.wk.impE .hyp0).andE₁
  · exact .impI (vanish.wk.impE .hyp0).andE₂

theorem diagonal_witness (p : PairRow 2)
    (h : Γ ⊢[PRAAx] p.sameTable N u z) (hw : Γ ⊢[PRAAx] lt w N)
    (ho : Γ ⊢[PRAAx] inst2 out w u ≐ i) (hp : Γ ⊢[PRAAx] inst2 piece w u ≐ j)
    (hl : Γ ⊢[PRAAx] inst2 left w u ≐ l) (hr : Γ ⊢[PRAAx] inst2 right w u ≐ a) :
    let r := p.read w u
    (Γ ⊢[PRAAx] inst1 cfg u ≐ sameData (pw z r.k) L (W*(R*(s*s)))) →
    (Γ ⊢[PRAAx] r.k ≐ two*quo r.k two) →
    (Γ ⊢[PRAAx] r.pairSize r.x.cut H A s P b W I R L) →
    (Γ ⊢[PRAAx] r.pairSize r.y.cut H B s P b W I R L) →
    (Γ ⊢[PRAAx] (p.programs cfg out piece left right).diagonal.matchesPair H A B s P
      (pw b (r.k*r.f)) N u i j l a w) := by
  intro r config hk hx hy
  exact p.same_match h hw ho hp hl hr config hk hx.andE₂ hy.andE₂

#print axioms mixed_witness
#print axioms diagonal_witness

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
