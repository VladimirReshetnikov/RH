import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotTranslate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorStandardColumn

/-! # Reading all columns through a marked slot

Convert the simultaneous rank to tensor order, then split the tensor
index into prefix, marked coordinate and suffix. All choices are
explicit terms in the current context, so testing the resulting cells
requires no new object-language quantifiers. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 28800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalMatrixAlgebra (cell_congr)
open RationalPermutationSum (blocks_permutes subst_permutes)
open RationalProjectedEnergy.Regular (leftSlotIndex subst_leftSlotIndex slotSection_total)
open RationalTensorPower (tensorIndex_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j l i k S T x : PTm n} {P : Fm PTm n}

private theorem inSlotOrder (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f))
    (test : ∀ u : PTm n, (Γ ⊢[PRAAx] lt u (Simultaneous.total q p d f)) →
      (Γ ⊢[PRAAx] i ≐ leftSlotIndex q p d f u) → (Γ ⊢[PRAAx] P)) :
    Γ ⊢[PRAAx] P := by
  have prod := Simultaneous.permutes_product d f hq hp
  have blocks := blocks_permutes (Tuple.total_pos d f hp) (Tuple.permutes_power d f hq)
  ipra_rw [(Simultaneous.total_product d f hq hp).eqSymm] at blocks using [subst_permutes]
  have ht := range_at _ _ _ _ prod.andE₁ hi
  refine test _ (range_at _ _ _ _ blocks.andE₁ ht) ?_
  have undo := inverse_at _ _ _ _ _ blocks.andE₂.andE₂.andE₁ ht
  exact ((congrInst2 Simultaneous.ofProduct undo (.eqRefl (Simultaneous.args q p d f))).eqTrans
    (inverse_at _ _ _ _ _ prod.andE₂.andE₂.andE₁ hi)).eqSymm

private theorem slotOrder_congr (q p d f : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] leftSlotIndex q p d f u ≐ leftSlotIndex q p d f v := by
  ipra_rw [e] using [subst_leftSlotIndex]

theorem slotColumn.cases (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f) (hk : Γ ⊢[PRAAx] lt k (l*Simultaneous.total q p d f))
    (test : ∀ b r t w : PTm n, (Γ ⊢[PRAAx] lt b l) →
      (Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j)) →
      (Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) →
      (Γ ⊢[PRAAx] lt w (Tuple.total q d one)) →
      (Γ ⊢[PRAAx] k ≐ slotColumn q p d f j r t b w) → (Γ ⊢[PRAAx] P)) :
    Γ ⊢[PRAAx] P := by
  ipra_obtain ⟨hb,hi,ek⟩ := tensorIndex_parts hk
  refine inSlotOrder hq hp hi ?_
  intro u hu eu
  have bound := lt_congr (.eqRefl _) (slotSection_total (d := d) hq hp hj) hu
  ipra_obtain ⟨hr,hv,er⟩ := tensorIndex_parts bound
  ipra_obtain ⟨hw,ht,ew⟩ := tensorIndex_parts hv
  have split := er.eqTrans (congrAdd (.eqRefl _) ew)
  have rank := eu.eqTrans (slotOrder_congr q p d f split)
  exact test _ _ _ _ hb hr ht hw (ek.eqTrans (congrAdd (.eqRefl _) rank))

theorem slotColumn.cells (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f) (hk : Γ ⊢[PRAAx] lt k (l*Simultaneous.total q p d f))
    (test : ∀ b r t w : PTm n, (Γ ⊢[PRAAx] lt b l) →
      (Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j)) →
      (Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) →
      (Γ ⊢[PRAAx] lt w (Tuple.total q d one)) →
      (Γ ⊢[PRAAx] rationalEq (cell S x (slotColumn q p d f j r t b w))
        (cell T x (slotColumn q p d f j r t b w)))) :
    Γ ⊢[PRAAx] rationalEq (cell S x k) (cell T x k) := by
  refine slotColumn.cases hq hp hj hk ?_
  intro b r t w hb hr ht hw e
  exact rationalEq_congr (cell_congr (.eqRefl S) (.eqRefl x) e.eqSymm)
    (cell_congr (.eqRefl T) (.eqRefl x) e.eqSymm) (test b r t w hb hr ht hw)

#print axioms slotColumn.cases
#print axioms slotColumn.cells

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
