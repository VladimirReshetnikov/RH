import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# The top layer of a bordered filling polynomial is a combination of bordered rows

The per-row statement of `SourceCoefficientReductionExpansionRows` asks that every increasing
filling polynomial of a cell of the family table is a combination of the polynomials of the family
members. The family of the cell `(r + 1, c)` consists of the borders, by the row `r`, of the
families of the child cells `(r, childAddress p w)`, one branch for each interlacing word `w` of
the profile `p`. This module proves the part of the induction on the row count that the product
recurrence of `SourceCoefficientReductionPivotProduct` gives.

Setting. `A` is a filling and `A'` a child filling in border layout for the word `w`
(`borderLayout A A' R p w u N`), the radix is `succ T` with `heightPrefix p (columnCount p) ≤ T`,
`Top = topPrefix (succ T) p w u (columnCount p)`, and `ω e = rowProjection p u N T e` is the row
projection of a degree. `Fs`, `Fs'`, `Rs` are sequences of `K` fillings, child fillings and bound
words with `borderLayout Fs[t] Fs'[t] Rs[t] p w u N` for every `t < K` (`borderLayouts`), and `a`
is a sequence of Gaussian rational codes. `combination a Fs b d e K` is the term
`Σ_{t < K} a[t] · prefixCoefficient Fs[t] b d e`.

Proved, for arbitrary terms in an arbitrary context:

* `top_layer_low`: a coefficient of `A` at a degree `e < Top` with `ω e = upperRowCode p w` is
  zero;
* `combination_top_shift`: at a degree `e' + Top` with `ω (e' + Top) = upperRowCode p w`, the
  combination of the rows `Fs` is the combination of the child rows `Fs'` at `e'`, with the same
  coefficients;
* `combination_above_zero`, `combination_low_zero`: the combination of the rows `Fs` vanishes at
  every degree with `upperRowCode p w < ω e`, and at every degree `e < Top` with
  `ω e = upperRowCode p w`;
* `bordered_layer_combination`: let `e` be a degree with `upperRowCode p w ≤ ω e`. If the child
  coefficient of `A'` at `e - Top` is the combination of the child rows `Fs'` there, then the
  coefficient of `A` at `e` is the combination of the rows `Fs` at `e`, with the same coefficients.

So if the polynomial of `A'` is the combination `Σ_t a[t] · Fs'[t]`, the difference of the
polynomial of `A` and `Σ_t a[t] · Fs[t]` has no coefficient at a degree whose row projection is at
least `upperRowCode p w`: the expansion of the child settles the top layer of the parent.

What is not proved. The difference above is in general not zero, and it is not the polynomial of
a filling: it is a combination of filling polynomials whose top layers cancel. To continue the
descent on the row projection one needs the same statement for such combinations:

  (layer statement) if `Q` is a combination of increasing filling polynomials of the cell
  `(r + 1, c)` without coefficients at degrees with row projection above `ω₀`, then the
  coefficients of `Q` at the degrees with row projection `ω₀` vanish unless `ω₀` is the upper row
  code of an interlacing word `w`, and then they are, shifted by `Top`, the coefficients of a
  combination of increasing filling polynomials of the child cell `(r, childAddress p w)`.

For one filling this is `product_top_coefficient`. For a combination it is not a consequence of
the product recurrence. Example with one colour, heights `(2, 1)`, rows `a < b < r`: the fillings
`([a, r] | [b])` and `([b, r] | [a])` have the same top layer `x_{r,1} · x_{a,0} · x_{b,0}`; their
difference is `x_{r,0} · (x_{a,0} x_{b,1} - x_{a,1} x_{b,0})`, the polynomial of
`([a, b] | [r])`. The second layer of each of the two fillings is a product with the minor
`x_{a,1}` or `x_{b,1}`, which uses the column `1` alone and is not a minor on initial columns; that
the two recombine into the initial minor on the rows `a, b` is a Plücker relation. The product
recurrence compares one parent with one child and gives no relation between two parents.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionLayer

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionPivotDigits (projection_congr)
open SourceCoefficientReductionPivotLayout (borderLayout subst_borderLayout)
open SourceCoefficientReductionPivotPrefix
  (topPrefix subst_topPrefix heightPrefix subst_heightPrefix upper_prefix_full)
open SourceCoefficientReductionPivotProduct
  (prefixCoefficient subst_prefixCoefficient prefix_coefficient_congr rowProjection subst_rowProjection
    parent_top_coefficient product_top_coefficient product_above_zero)
open TerminalBorderingColumns (columnCount subst_columnCount exponentRadix)
open TerminalBorderingProjectedExponent (upperRowCode subst_upperRowCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## A list of bordered fillings -/

/-- For every `t < K`, the filling `Fs[t]` and the child filling `Fs'[t]` are in border layout for
the word `w`, with the bound word `Rs[t]`. -/
def borderLayouts (Fs Fs' Rs p w u N K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶
    borderLayout (entry (Syn.shift Fs) (var 0)) (entry (Syn.shift Fs') (var 0)) (entry (Syn.shift Rs) (var 0))
      (Syn.shift p) (Syn.shift w) (Syn.shift u) (Syn.shift N))

ipra_subst borderLayouts [subst_up_shift', subst_lt, subst_borderLayout, subst_entry]

theorem border_layouts_at (Fs Fs' Rs p w u N K t : PTm n)
    (h : Γ ⊢[PRAAx] borderLayouts Fs Fs' Rs p w u N K) (ht : Γ ⊢[PRAAx] lt t K) :
    Γ ⊢[PRAAx] borderLayout (entry Fs t) (entry Fs' t) (entry Rs t) p w u N := by
  ipra_elim h at t with [ht] using [borderLayouts, subst_borderLayout]

/-! ## The combination of the coefficients of a list of fillings -/

/-- The data of `combination`. -/
def combinationData (a Fs b d e : PTm n) : PTm n := pairT a (pairT Fs (pairT b (pairT d e)))

ipra_subst combinationData [subst_pairT]

/-- The term program of `combination`. -/
def combinationBody : PTm 2 :=
  qmul (entry (fstT (var 1)) (var 0))
    (prefixCoefficient (entry (fstT (sndT (var 1))) (var 0)) (fstT (sndT (sndT (var 1))))
      (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))))

/-- `Σ_{t < K} a[t] · c_t`, where `c_t` is the coefficient of degree `e` of the fold of the first
`d` columns of the filling `Fs[t]` at the radix `b`. -/
def combination (a Fs b d e K : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum combinationBody K (combinationData a Fs b d e)

ipra_subst combination [subst_combinationData]

theorem combination_body_at (a Fs b d e t : PTm n) :
    Γ ⊢[PRAAx] inst2 combinationBody t (combinationData a Fs b d e) ≐
      qmul (entry a t) (prefixCoefficient (entry Fs t) b d e) := by
  simp only [combinationBody, combinationData, inst2, GaussianRationalHorner.subst_qmul, subst_prefixCoefficient,
    subst_entry, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) a (pairT Fs (pairT b (pairT d e)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (qmul (entry (var 0) (var 5)) (prefixCoefficient (entry (var 1) (var 5)) (var 2) (var 3) (var 4)) :
      PTm 6)
    with [fst_pair a (pairT Fs (pairT b (pairT d e))), t1.fstE, t2.fstE, t3.fstE, t3.sndE, .eqRefl t]
    using [GaussianRationalHorner.subst_qmul, subst_prefixCoefficient, subst_entry]

theorem combination_congr (a Fs b d K : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] combination a Fs b d e K ≐ combination a Fs b d e' K := by
  ipra_congr (combination (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl a, .eqRefl Fs, .eqRefl b, .eqRefl d, h, .eqRefl K] using [subst_combination]

private theorem zero_term (a Fs b d e t : PTm n)
    (h : Γ ⊢[PRAAx] prefixCoefficient (entry Fs t) b d e ≐ qzero) :
    Γ ⊢[PRAAx] inst2 combinationBody t (combinationData a Fs b d e) ≐ qzero :=
  (combination_body_at a Fs b d e t).eqTrans ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))

/-! ## One bordered filling below the top exponent -/

/-- A coefficient of a bordered filling at a degree below the top exponent whose row projection is
the upper row code is zero. -/
theorem top_layer_low (A A' R p w u N T e : PTm n) (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (top : Γ ⊢[PRAAx] rowProjection p u N T e ≐ upperRowCode p w)
    (low : Γ ⊢[PRAAx] lt e (topPrefix (succ T) p w u (columnCount p))) :
    Γ ⊢[PRAAx] prefixCoefficient A (succ T) (columnCount p) e ≐ qzero := by
  refine .orE (eq_or_ne (prefixCoefficient A (succ T) (columnCount p) e) qzero) Prf.hyp0 ?_
  have split := parent_top_coefficient A A' R p w u N T (columnCount p) e layout.wk radix.wk (le_refl _) Prf.hyp0
    (top.wk.eqTrans (upper_prefix_full p w).eqSymm)
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le low.wk split.andE₁))

/-! ## The combination of a list of bordered fillings on and above the top layer -/

private theorem shift_term (a Fs Fs' Rs p w u N T K e' t : PTm n)
    (layouts : Γ ⊢[PRAAx] borderLayouts Fs Fs' Rs p w u N K)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (ht : Γ ⊢[PRAAx] lt t K)
    (top : Γ ⊢[PRAAx] rowProjection p u N T (e' + topPrefix (succ T) p w u (columnCount p)) ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] inst2 combinationBody t
        (combinationData a Fs (succ T) (columnCount p) (e' + topPrefix (succ T) p w u (columnCount p))) ≐
      inst2 combinationBody t (combinationData a Fs' (succ T) (columnCount p) e') :=
  (combination_body_at a Fs _ _ _ t).eqTrans
    ((qmul_congr (.eqRefl _) (product_top_coefficient (entry Fs t) (entry Fs' t) (entry Rs t) p w u N T e'
      (border_layouts_at Fs Fs' Rs p w u N K t layouts ht) radix top)).eqTrans
      (combination_body_at a Fs' _ _ _ t).eqSymm)

/-- At a degree `e' + Top` whose row projection is the upper row code, the combination of the
bordered rows is the combination of the child rows at `e'`, with the same coefficients. -/
theorem combination_top_shift (a Fs Fs' Rs p w u N T K e' : PTm n)
    (layouts : Γ ⊢[PRAAx] borderLayouts Fs Fs' Rs p w u N K)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (top : Γ ⊢[PRAAx] rowProjection p u N T (e' + topPrefix (succ T) p w u (columnCount p)) ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] combination a Fs (succ T) (columnCount p) (e' + topPrefix (succ T) p w u (columnCount p)) K ≐
      combination a Fs' (succ T) (columnCount p) e' K := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [ht] with [layouts, radix, top] using [subst_borderLayouts, subst_le, subst_heightPrefix,
    subst_columnCount, subst_rowProjection, subst_topPrefix, subst_upperRowCode, subst_combinationData,
    ConciseIPRA.PTm.subst_succ, PTm.subst_add]
  exact shift_term _ _ _ _ _ _ _ _ _ _ _ (var 0) layouts radix ht top

/-- The combination of the bordered rows vanishes at every degree whose row projection exceeds the
upper row code. -/
theorem combination_above_zero (a Fs Fs' Rs p w u N T K e : PTm n)
    (layouts : Γ ⊢[PRAAx] borderLayouts Fs Fs' Rs p w u N K)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (above : Γ ⊢[PRAAx] lt (upperRowCode p w) (rowProjection p u N T e)) :
    Γ ⊢[PRAAx] combination a Fs (succ T) (columnCount p) e K ≐ qzero := by
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
  unfold GaussianRationalMatrixFiniteSums.zeroTerms
  ipra_enter [ht] with [layouts, radix, above] using [subst_borderLayouts, subst_le, subst_lt, subst_heightPrefix,
    subst_columnCount, subst_rowProjection, subst_upperRowCode, subst_combinationData,
    ConciseIPRA.PTm.subst_succ]
  exact zero_term _ _ _ _ _ (var 0) (product_above_zero _ _ _ _ _ _ _ _ _
    (border_layouts_at _ _ _ _ _ _ _ _ (var 0) layouts ht) radix above)

/-- The combination of the bordered rows vanishes at every degree below the top exponent whose row
projection is the upper row code. -/
theorem combination_low_zero (a Fs Fs' Rs p w u N T K e : PTm n)
    (layouts : Γ ⊢[PRAAx] borderLayouts Fs Fs' Rs p w u N K)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (top : Γ ⊢[PRAAx] rowProjection p u N T e ≐ upperRowCode p w)
    (low : Γ ⊢[PRAAx] lt e (topPrefix (succ T) p w u (columnCount p))) :
    Γ ⊢[PRAAx] combination a Fs (succ T) (columnCount p) e K ≐ qzero := by
  refine GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_
  unfold GaussianRationalMatrixFiniteSums.zeroTerms
  ipra_enter [ht] with [layouts, radix, top, low] using [subst_borderLayouts, subst_le, subst_lt,
    subst_heightPrefix, subst_columnCount, subst_rowProjection, subst_upperRowCode, subst_topPrefix,
    subst_combinationData, ConciseIPRA.PTm.subst_succ]
  exact zero_term _ _ _ _ _ (var 0) (top_layer_low _ _ _ _ _ _ _ _ _
    (border_layouts_at _ _ _ _ _ _ _ _ (var 0) layouts ht) radix top low)

/-! ## The top layer of a bordered filling as a combination of bordered rows -/

/-- Let `A`, `A'` and every pair `Fs[t]`, `Fs'[t]` be in border layout for the word `w`, and let
`e` be a degree whose row projection is at least the upper row code of `w`. If the coefficient of
the child `A'` at `e - Top` is the combination of the coefficients of the children `Fs'[t]` there,
then the coefficient of `A` at `e` is the combination of the coefficients of the fillings `Fs[t]`
at `e`, with the same coefficients `a[t]`. -/
theorem bordered_layer_combination (A A' R a Fs Fs' Rs p w u N T K e : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (layouts : Γ ⊢[PRAAx] borderLayouts Fs Fs' Rs p w u N K)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (layer : Γ ⊢[PRAAx] le (upperRowCode p w) (rowProjection p u N T e))
    (child : Γ ⊢[PRAAx]
      prefixCoefficient A' (succ T) (columnCount p) (monus e (topPrefix (succ T) p w u (columnCount p))) ≐
        combination a Fs' (succ T) (columnCount p) (monus e (topPrefix (succ T) p w u (columnCount p))) K) :
    Γ ⊢[PRAAx] prefixCoefficient A (succ T) (columnCount p) e ≐ combination a Fs (succ T) (columnCount p) e K := by
  let d := columnCount p
  let top := topPrefix (succ T) p w u d
  refine .orE (lt_or_eq_of_le layer) ?_ ?_
  · exact (product_above_zero A A' R p w u N T e layout.wk radix.wk Prf.hyp0).eqTrans
      (combination_above_zero a Fs Fs' Rs p w u N T K e layouts.wk radix.wk Prf.hyp0).eqSymm
  · let Δ₁ := (upperRowCode p w ≐ rowProjection p u N T e) :: Γ
    have code : Δ₁ ⊢[PRAAx] rowProjection p u N T e ≐ upperRowCode p w := Prf.hyp0.eqSymm
    refine .orE (lt_or_le e top) ?_ ?_
    · exact (top_layer_low A A' R p w u N T e layout.wk.wk radix.wk.wk code.wk Prf.hyp0).eqTrans
        (combination_low_zero a Fs Fs' Rs p w u N T K e layouts.wk.wk radix.wk.wk code.wk Prf.hyp0).eqSymm
    · let Δ₂ := le top e :: Δ₁
      have ge : Δ₂ ⊢[PRAAx] le top e := Prf.hyp0
      have degree : Δ₂ ⊢[PRAAx] e ≐ monus e top + top := (eq_add_of_le ge).eqTrans (add_comm _ _)
      have top' : Δ₂ ⊢[PRAAx] rowProjection p u N T (monus e top + top) ≐ upperRowCode p w :=
        (projection_congr (succ T) N u (exponentRadix p) degree.eqSymm).eqTrans code.wk
      exact (prefix_coefficient_congr A (succ T) d degree).eqTrans
        ((product_top_coefficient A A' R p w u N T (monus e top) layout.wk.wk radix.wk.wk top').eqTrans
          (child.wk.wk.eqTrans
            ((combination_top_shift a Fs Fs' Rs p w u N T K (monus e top) layouts.wk.wk radix.wk.wk top').eqSymm.eqTrans
              (combination_congr a Fs (succ T) d K degree.eqSymm))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionLayer
