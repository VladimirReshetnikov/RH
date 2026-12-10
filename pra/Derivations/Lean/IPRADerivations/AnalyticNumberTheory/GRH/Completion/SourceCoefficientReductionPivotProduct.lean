import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotSeed

/-!
# The top coefficients of a bordered filling polynomial

Let a parent filling `A` and a child filling `A'` be in border layout
(`SourceCoefficientReductionPivotLayout.borderLayout A A' R p w u N`) and let the radix be `succ T`
with `heightPrefix p (columnCount p) ≤ T` (the total number of boxes of the parent). Write

* `prefixCoefficient F b d e` for the coefficient of degree `e` of the fold of the first `d`
  columns of a filling `F`;
* `ω e` for the row projection `degreeRowProjection (succ T) e N u (exponentRadix p)`;
* `U d` for `upperPrefix p w d` and `Top d` for `topPrefix (succ T) p w u d`.

Statements, for arbitrary terms in an arbitrary context and every `d ≤ columnCount p`:

* `parent_projection_le`: a degree with a nonzero parent coefficient has `ω e ≤ U d`;
* `parent_top_coefficient`: if moreover `ω e = U d`, then `Top d ≤ e` and the parent coefficient at
  `e` is the child coefficient at `e - Top d`;
* `child_top_coefficient`: for a degree `e'` with a nonzero child coefficient, the parent
  coefficient at `e' + Top d` is that coefficient and `ω (e' + Top d) = U d`;
* `product_top_coefficient`: at the column count, if `ω (e' + Top) = upperRowCode p w`, the parent
  coefficient at `e' + Top` is the child coefficient at `e'`;
* `product_above_zero`: at the column count, the parent coefficient vanishes at every degree whose
  row projection exceeds `upperRowCode p w`.

The first three statements are proved together by a bounded induction on `d` (`invariant`). The
step compares the two Cauchy sums of the folds through
`SourceCoefficientReductionPivotConvolution.convolution_shift`; the comparison of the splits uses
the single-column statements of `SourceCoefficientReductionPivotColumn` and the additivity of the
row projection on degrees represented by label histograms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotProduct

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution
  (degreeConvolution degreeSplit degree_split_supported)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SourceCoefficientReductionPivotBranchOrder (upperPrefix)
open SourceCoefficientReductionPivotColumn
  (columnCounts column_support_counts column_projection_le column_top_split column_top_lift)
open SourceCoefficientReductionPivotConvolution
  (filling_coefficient_convolution parentSplits childSplits convolution_shift)
open SourceCoefficientReductionPivotDigits
  (projection_congr projection_of_counts projection_add supported_counts trace_labels_bound_of_columns)
open SourceCoefficientReductionPivotLayout
  (borderLayout border_column_at border_parent_height border_columns_label_range)
open SourceCoefficientReductionPivotPrefix
  (topAtom topPrefix top_prefix_zero top_prefix_succ upper_prefix_zero upper_prefix_succ upper_prefix_full
    heightPrefix height_body_at height_prefix_succ height_prefix_mono columnMinor columnDegree columnCoefficient)
open SourceCoefficientReductionPivotSeed (zeroHeights zero_height_coefficient)
open TerminalBorderingColumns (columnCount heightAt exponentRadix)
open TerminalBorderingProjectedExponent (upperAtom upperRowCode)
open TerminalFillingKronecker
  (totalDegree zeroCounts zero_counts_exponent zero_counts_total_degree weighted_counts_zero)
open TerminalFillingPolynomialProduct
  (fillingPolynomial fillingHorizon filling_horizon_succ empty_filling_supported_degree)
open TerminalFillingRowProjection (degreeRowProjection rowWeight)
open TerminalFillingTraceLabelCounts
  (traceCounts traceHeightSum full_trace_height_sum forwardHeightBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The coefficient reader and the row projection -/

/-- The coefficient of degree `e` of the fold of the first `d` columns of the filling `F`. -/
def prefixCoefficient (F b d e : PTm n) : PTm n :=
  exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e

/-- The row projection of a degree at the radix `succ T`, for the row `u` and the column radix of
the profile `p`. -/
def rowProjection (p u N T e : PTm n) : PTm n := degreeRowProjection (succ T) e N u (exponentRadix p)

ipra_subst prefixCoefficient
ipra_subst rowProjection [degreeRowProjection]

theorem prefix_coefficient_congr (F b d : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] prefixCoefficient F b d e ≐ prefixCoefficient F b d e' := by
  ipra_congr (prefixCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl F, .eqRefl b, .eqRefl d, h]

private theorem row_projection_congr (p u N T : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] rowProjection p u N T e ≐ rowProjection p u N T e' :=
  projection_congr (succ T) N u (exponentRadix p) h

private theorem projection_zero (p u N T : PTm n) : Γ ⊢[PRAAx] rowProjection p u N T zero ≐ zero :=
  (projection_of_counts (zeroCounts N) T N u (exponentRadix p) zero (zero_counts_exponent (succ T) N)
    (le_congr (zero_counts_total_degree N).eqSymm (.eqRefl T) (zero_le T))).eqTrans
    (weighted_counts_zero rowWeight (pairT u (exponentRadix p)) N)

/-! ## Horizons -/

private theorem horizon_congr (F b : PTm n) {d d' : PTm n} (h : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] fillingHorizon F b d ≐ fillingHorizon F b d' := by
  ipra_congr (fillingHorizon (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl F, .eqRefl b, h]

private theorem horizon_add (F b d k : PTm n) :
    Γ ⊢[PRAAx] le (fillingHorizon F b d) (fillingHorizon F b (d + k)) := by
  ipra_qfind_at k with (le (fillingHorizon (Syn.shift F) (Syn.shift b) (Syn.shift d))
      (fillingHorizon (Syn.shift F) (Syn.shift b) (Syn.shift d + var 0))) (le_QF _ _)
  · exact le_congr (.eqRefl _) (horizon_congr F b (add_zero d).eqSymm) (le_refl _)
  · ipra_step [ih]
    exact le_trans ih (le_congr (.eqRefl _)
      ((filling_horizon_succ _ _ _).eqSymm.eqTrans (horizon_congr _ _ (add_succ _ _).eqSymm)) (le_add_right _ _))

private theorem horizon_mono (F b d D : PTm n) (h : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] le (fillingHorizon F b d) (fillingHorizon F b D) :=
  le_congr (.eqRefl _) (horizon_congr F b (eq_add_of_le h).eqSymm) (horizon_add F b d (monus D d))

/-- A degree with a nonzero coefficient in the fold of `d ≤ D` columns is at most the horizon of
the fold of `D` columns. -/
theorem supported_below (F b d D e : PTm n) (hd : Γ ⊢[PRAAx] le d D)
    (support : Γ ⊢[PRAAx] neg (prefixCoefficient F b d e ≐ qzero)) :
    Γ ⊢[PRAAx] lt e (succ (fillingHorizon F b D)) :=
  Order.lt_succ_of_le (le_trans (.orE (lt_or_le (fillingHorizon F b d) e)
    (.botE _ (.impE support.wk (exponent_outside _ _ _ Prf.hyp0))) Prf.hyp0) (horizon_mono F b d D hd))

/-! ## The two laws and the invariant -/

/-- The law of the parent at the prefix `d` and the degree `e`: a nonzero coefficient has row
projection at most the upper prefix, and at the upper prefix it is the child coefficient at the
degree with the top prefix removed. -/
def parentLaw (A A' p w u N T d e : PTm n) : Fm PTm n :=
  neg (prefixCoefficient A (succ T) d e ≐ qzero) ⟶
    (le (rowProjection p u N T e) (upperPrefix p w d) ⋏
      ((rowProjection p u N T e ≐ upperPrefix p w d) ⟶
        (le (topPrefix (succ T) p w u d) e ⋏
          (prefixCoefficient A (succ T) d e ≐
            prefixCoefficient A' (succ T) d (monus e (topPrefix (succ T) p w u d))))))

/-- The law of the child at the prefix `d` and the degree `e`: a nonzero child coefficient is the
parent coefficient at the degree with the top prefix added, and that degree has the upper prefix as
its row projection. -/
def childLaw (A A' p w u N T d e : PTm n) : Fm PTm n :=
  neg (prefixCoefficient A' (succ T) d e ≐ qzero) ⟶
    ((prefixCoefficient A (succ T) d (e + topPrefix (succ T) p w u d) ≐ prefixCoefficient A' (succ T) d e) ⋏
      (rowProjection p u N T (e + topPrefix (succ T) p w u d) ≐ upperPrefix p w d))

ipra_subst parentLaw
ipra_subst childLaw

/-- The parent law at every degree below `H`. -/
def parentLaws (A A' p w u N T H d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift H) ⟶ parentLaw (Syn.shift A) (Syn.shift A') (Syn.shift p) (Syn.shift w)
    (Syn.shift u) (Syn.shift N) (Syn.shift T) (Syn.shift d) (var 0))

/-- The child law at every degree below `H`. -/
def childLaws (A A' p w u N T H d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift H) ⟶ childLaw (Syn.shift A) (Syn.shift A') (Syn.shift p) (Syn.shift w)
    (Syn.shift u) (Syn.shift N) (Syn.shift T) (Syn.shift d) (var 0))

ipra_subst parentLaws [subst_up_shift']
ipra_subst childLaws [subst_up_shift']

/-- The induction invariant at the prefix `d`: if `d` is at most the column count, the parent law
holds at every degree up to the parent horizon and the child law at every degree up to the child
horizon. -/
def invariant (A A' p w u N T d : PTm n) : Fm PTm n :=
  le d (columnCount p) ⟶
    (parentLaws A A' p w u N T (succ (fillingHorizon A (succ T) (columnCount p))) d ⋏
      childLaws A A' p w u N T (succ (fillingHorizon A' (succ T) (columnCount p))) d)

ipra_subst invariant

private def parentLawSyntax (A A' p w u N T d e : PTm n) : BFm n :=
  .imp (.not (.eq (prefixCoefficient A (succ T) d e) qzero))
    (.and (.le (rowProjection p u N T e) (upperPrefix p w d))
      (.imp (.eq (rowProjection p u N T e) (upperPrefix p w d))
        (.and (.le (topPrefix (succ T) p w u d) e)
          (.eq (prefixCoefficient A (succ T) d e)
            (prefixCoefficient A' (succ T) d (monus e (topPrefix (succ T) p w u d)))))))

private def childLawSyntax (A A' p w u N T d e : PTm n) : BFm n :=
  .imp (.not (.eq (prefixCoefficient A' (succ T) d e) qzero))
    (.and (.eq (prefixCoefficient A (succ T) d (e + topPrefix (succ T) p w u d)) (prefixCoefficient A' (succ T) d e))
      (.eq (rowProjection p u N T (e + topPrefix (succ T) p w u d)) (upperPrefix p w d)))

private def invariantSyntax (A A' p w u N T d : PTm n) : BFm n :=
  .imp (.le d (columnCount p))
    (.and
      (.all (succ (fillingHorizon A (succ T) (columnCount p)))
        (parentLawSyntax (Syn.shift A) (Syn.shift A') (Syn.shift p) (Syn.shift w) (Syn.shift u) (Syn.shift N)
          (Syn.shift T) (Syn.shift d) (var 0)))
      (.all (succ (fillingHorizon A' (succ T) (columnCount p)))
        (childLawSyntax (Syn.shift A) (Syn.shift A') (Syn.shift p) (Syn.shift w) (Syn.shift u) (Syn.shift N)
          (Syn.shift T) (Syn.shift d) (var 0))))

/-- Read the parent law from the invariant at an arbitrary degree. -/
private theorem parent_law_of_invariant (A A' p w u N T d e : PTm n)
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d) (hd : Γ ⊢[PRAAx] le d (columnCount p))
    (support : Γ ⊢[PRAAx] neg (prefixCoefficient A (succ T) d e ≐ qzero)) :
    Γ ⊢[PRAAx] le (rowProjection p u N T e) (upperPrefix p w d) ⋏
      ((rowProjection p u N T e ≐ upperPrefix p w d) ⟶
        (le (topPrefix (succ T) p w u d) e ⋏
          (prefixCoefficient A (succ T) d e ≐
            prefixCoefficient A' (succ T) d (monus e (topPrefix (succ T) p w u d))))) := by
  have laws := (Prf.impE inv hd).andE₁
  have law : Γ ⊢[PRAAx] parentLaw A A' p w u N T d e := by
    ipra_elim laws at e with [supported_below A (succ T) d (columnCount p) e hd support] using [parentLaws]
  exact Prf.impE law support

/-- Read the child law from the invariant at an arbitrary degree. -/
private theorem child_law_of_invariant (A A' p w u N T d e : PTm n)
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d) (hd : Γ ⊢[PRAAx] le d (columnCount p))
    (support : Γ ⊢[PRAAx] neg (prefixCoefficient A' (succ T) d e ≐ qzero)) :
    Γ ⊢[PRAAx] (prefixCoefficient A (succ T) d (e + topPrefix (succ T) p w u d) ≐
        prefixCoefficient A' (succ T) d e) ⋏
      (rowProjection p u N T (e + topPrefix (succ T) p w u d) ≐ upperPrefix p w d) := by
  have laws := (Prf.impE inv hd).andE₂
  have law : Γ ⊢[PRAAx] childLaw A A' p w u N T d e := by
    ipra_elim laws at e with [supported_below A' (succ T) d (columnCount p) e hd support] using [childLaws]
  exact Prf.impE law support

/-! ## Representation by label histograms and additivity of the row projection -/

private theorem trace_height_prefix (A A' R p w u N d : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N) (hd : Γ ⊢[PRAAx] le d (columnCount p)) :
    Γ ⊢[PRAAx] traceHeightSum A d d ≐ heightPrefix p d := by
  refine (full_trace_height_sum A d).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] with [layout, hd]
  rw [height_body_at]
  simpa [forwardHeightBody, inst2] using
    border_parent_height _ _ _ _ _ _ _ _ (border_column_at _ _ _ _ _ _ _ (var 0) layout (lt_of_lt_of_le hj hd))

private theorem column_radix (p d T : PTm n) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) :
    Γ ⊢[PRAAx] le (heightPrefix p d + heightAt p d) T :=
  le_trans (le_congr (height_prefix_succ p d) (.eqRefl _) (height_prefix_mono p (succ d) (columnCount p) hd)) radix

/-- The row projection is additive on a supported prefix degree and a supported degree of the next
column. -/
private theorem projection_split (A A' R p w u N T d i x : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (hi : Γ ⊢[PRAAx] neg (prefixCoefficient A (succ T) d i ≐ qzero))
    (hx : Γ ⊢[PRAAx] neg (columnCoefficient (entry A d) (succ T) x ≐ qzero)) :
    Γ ⊢[PRAAx] rowProjection p u N T (i + x) ≐ rowProjection p u N T i + rowProjection p u N T x :=
  let hd' := le_of_lt hd
  let rep₁ := supported_counts A d i N T hi
    (trace_labels_bound_of_columns A (succ T) d i N (border_columns_label_range A A' R p w u N d layout hd'))
  let rep₂ := column_support_counts A A' R p w u N T d x (border_column_at A A' R p w u N d layout hd) hx
  projection_add _ _ T N u (exponentRadix p) i x rep₁.andE₁ rep₂.andE₁
    (le_congr (congrAdd (rep₁.andE₂.eqTrans (trace_height_prefix A A' R p w u N d layout hd')) rep₂.andE₂).eqSymm
      (.eqRefl _) (column_radix p d T hd radix))

private theorem split_extremal (x y U V : PTm n) (sum : Γ ⊢[PRAAx] x + y ≐ U + V)
    (hx : Γ ⊢[PRAAx] le x U) (hy : Γ ⊢[PRAAx] le y V) : Γ ⊢[PRAAx] (x ≐ U) ⋏ (y ≐ V) :=
  (le_antisymm hx (le_of_add_le_add_right (le_congr sum (.eqRefl _) (Common.add_le_add (le_refl x) hy)))).andI
    (le_antisymm hy (le_of_add_le_add_right (le_congr (sum.eqTrans (add_comm U V)) (add_comm U y)
      (Common.add_le_add hx (le_refl y)))))

/-! ## Splits of a degree of the next fold -/

/-- A split of a parent degree with two nonzero factors: the projection of the degree is the sum of
the two projections, and each is at most its upper bound. -/
private theorem split_facts (A A' R p w u N T d e i : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d) (hi : Γ ⊢[PRAAx] le i e)
    (hP : Γ ⊢[PRAAx] neg (prefixCoefficient A (succ T) d i ≐ qzero))
    (hQ : Γ ⊢[PRAAx] neg (columnCoefficient (entry A d) (succ T) (monus e i) ≐ qzero)) :
    Γ ⊢[PRAAx] (rowProjection p u N T e ≐ rowProjection p u N T i + rowProjection p u N T (monus e i)) ⋏
      (le (rowProjection p u N T i) (upperPrefix p w d) ⋏
        le (rowProjection p u N T (monus e i)) (upperAtom p w d)) :=
  let col := border_column_at A A' R p w u N d layout hd
  let colRadix := le_trans (le_add_left _ _) (column_radix p d T hd radix)
  let sum := (row_projection_congr p u N T (eq_add_of_le hi)).eqTrans
    (projection_split A A' R p w u N T d i (monus e i) layout radix hd hP hQ)
  sum.andI ((parent_law_of_invariant A A' p w u N T d i inv (le_of_lt hd) hP).andE₁.andI
    (column_projection_le A A' R p w u N T d (monus e i) col colRadix hQ))

/-- A split of a parent degree whose projection is the next upper prefix, with two nonzero factors:
both factors are shifts of child factors with the same coefficients. -/
private theorem parent_split_at (A A' R p w u N T d e i : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d)
    (top : Γ ⊢[PRAAx] rowProjection p u N T e ≐ upperPrefix p w d + upperAtom p w d)
    (hi : Γ ⊢[PRAAx] le i e)
    (hP : Γ ⊢[PRAAx] neg (prefixCoefficient A (succ T) d i ≐ qzero))
    (hQ : Γ ⊢[PRAAx] neg (columnCoefficient (entry A d) (succ T) (monus e i) ≐ qzero)) :
    Γ ⊢[PRAAx] (le (topPrefix (succ T) p w u d) i ⋏
        (prefixCoefficient A (succ T) d i ≐
          prefixCoefficient A' (succ T) d (monus i (topPrefix (succ T) p w u d)))) ⋏
      (le (topAtom (succ T) p w u d) (monus e i) ⋏
        (columnCoefficient (entry A d) (succ T) (monus e i) ≐
          columnCoefficient (entry A' d) (succ T) (monus (monus e i) (topAtom (succ T) p w u d)))) :=
  let col := border_column_at A A' R p w u N d layout hd
  let colRadix := le_trans (le_add_left _ _) (column_radix p d T hd radix)
  let facts := split_facts A A' R p w u N T d e i layout radix hd inv hi hP hQ
  let ext := split_extremal _ _ _ _ (facts.andE₁.eqSymm.eqTrans top) facts.andE₂.andE₁ facts.andE₂.andE₂
  (Prf.impE (parent_law_of_invariant A A' p w u N T d i inv (le_of_lt hd) hP).andE₂ ext.andE₁).andI
    (column_top_split A A' R p w u N T d (monus e i) col colRadix hQ ext.andE₂)

/-- A nonzero child prefix coefficient and a nonzero child column coefficient lift to the parent. -/
private theorem child_split_at (A A' R p w u N T d i x : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d)
    (hP : Γ ⊢[PRAAx] neg (prefixCoefficient A' (succ T) d i ≐ qzero))
    (hQ : Γ ⊢[PRAAx] neg (columnCoefficient (entry A' d) (succ T) x ≐ qzero)) :
    Γ ⊢[PRAAx] ((prefixCoefficient A (succ T) d (i + topPrefix (succ T) p w u d) ≐
          prefixCoefficient A' (succ T) d i) ⋏
        (rowProjection p u N T (i + topPrefix (succ T) p w u d) ≐ upperPrefix p w d)) ⋏
      ((columnCoefficient (entry A d) (succ T) (x + topAtom (succ T) p w u d) ≐
          columnCoefficient (entry A' d) (succ T) x) ⋏
        (rowProjection p u N T (x + topAtom (succ T) p w u d) ≐ upperAtom p w d)) :=
  let col := border_column_at A A' R p w u N d layout hd
  let colRadix := le_trans (le_add_left _ _) (column_radix p d T hd radix)
  (child_law_of_invariant A A' p w u N T d i inv (le_of_lt hd) hP).andI
    (column_top_lift A A' R p w u N T d x col colRadix hQ)

/-- The Cauchy sums of the parent and the child folds agree across the shift by the next top
prefix, at a degree whose row projection is the next upper prefix. -/
private theorem convolution_step (A A' R p w u N T d e' : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d)
    (top : Γ ⊢[PRAAx] rowProjection p u N T (e' + (topPrefix (succ T) p w u d + topAtom (succ T) p w u d)) ≐
      upperPrefix p w d + upperAtom p w d) :
    Γ ⊢[PRAAx] degreeConvolution (fillingPolynomial A (succ T) d) (columnMinor (entry A d) (succ T))
        (fillingHorizon A (succ T) d) (columnDegree (entry A d) (succ T))
        (e' + (topPrefix (succ T) p w u d + topAtom (succ T) p w u d)) ≐
      degreeConvolution (fillingPolynomial A' (succ T) d) (columnMinor (entry A' d) (succ T))
        (fillingHorizon A' (succ T) d) (columnDegree (entry A' d) (succ T)) e' := by
  refine convolution_shift _ _ _ _ _ _ _ _ e' _ _ ?_ ?_
  · unfold parentSplits; ipra_enter [hi, hP, hQ] with [layout, radix, hd, inv, top]
    have f := parent_split_at _ _ _ _ _ _ _ _ _ _ (var 0) layout radix hd inv top (Order.le_of_lt_succ hi) hP hQ
    exact f.andE₁.andE₁.andI (f.andE₂.andE₁.andI (f.andE₁.andE₂.andI f.andE₂.andE₂))
  · unfold childSplits; ipra_enter [hi, hP, hQ] with [layout, radix, hd, inv]
    have f := child_split_at _ _ _ _ _ _ _ _ _ (var 0) (monus _ (var 0)) layout radix hd inv hP hQ
    exact f.andE₁.andE₁.andI f.andE₂.andE₁

/-! ## The step of the induction -/

private theorem next_parent_law (A A' R p w u N T d e : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d) :
    Γ ⊢[PRAAx] parentLaw A A' p w u N T (succ d) e := by
  let b := succ T; let a := topPrefix b p w u d; let c := topAtom b p w u d
  let P := fillingPolynomial A b d; let Q := columnMinor (entry A d) b
  let H := fillingHorizon A b d; let M := columnDegree (entry A d) b
  let i := degreeSplit P Q H M e
  unfold parentLaw; refine .impI ?_
  have split := degree_split_supported P Q H M e
    (.impI (.impE (Prf.hyp1 (Γ := Γ)) ((filling_coefficient_convolution A b d e).eqTrans Prf.hyp0)))
  have hi := split.andE₂.andE₁
  have hP := split.andE₂.andE₂.andE₂.andE₁; have hQ := split.andE₂.andE₂.andE₂.andE₂
  have facts := split_facts A A' R p w u N T d e i layout.wk radix.wk hd.wk inv.wk hi hP hQ
  refine .andI (le_congr facts.andE₁.eqSymm (upper_prefix_succ p w d).eqSymm
    (Common.add_le_add facts.andE₂.andE₁ facts.andE₂.andE₂)) (.impI ?_)
  have top := (Prf.hyp0 (φ := rowProjection p u N T e ≐ _)
    (Γ := neg (prefixCoefficient A b (succ d) e ≐ qzero) :: Γ)).eqTrans (upper_prefix_succ p w d)
  have parts := parent_split_at A A' R p w u N T d e i layout.wk.wk radix.wk.wk hd.wk.wk inv.wk.wk top hi.wk hP.wk hQ.wk
  have ge := le_congr (.eqRefl _) (eq_add_of_le hi.wk).eqSymm (Common.add_le_add parts.andE₁.andE₁ parts.andE₂.andE₁)
  let e' := monus e (a + c)
  have degree := (eq_add_of_le ge).eqTrans (add_comm _ _)
  have shift := convolution_step A A' R p w u N T d e' layout.wk.wk radix.wk.wk hd.wk.wk inv.wk.wk
    ((row_projection_congr p u N T degree.eqSymm).eqTrans top)
  refine .andI (le_congr (top_prefix_succ b p w u d).eqSymm (.eqRefl _) ge) ?_
  exact (prefix_coefficient_congr A b (succ d) degree).eqTrans
    ((filling_coefficient_convolution A b d (e' + (a + c))).eqTrans (shift.eqTrans
      ((filling_coefficient_convolution A' b d e').eqSymm.eqTrans
        (prefix_coefficient_congr A' b (succ d) (congrMonus (.eqRefl e) (top_prefix_succ b p w u d).eqSymm)))))

private theorem next_child_law (A A' R p w u N T d e' : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] lt d (columnCount p))
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d) :
    Γ ⊢[PRAAx] childLaw A A' p w u N T (succ d) e' := by
  let b := succ T; let a := topPrefix b p w u d; let c := topAtom b p w u d
  let P := fillingPolynomial A' b d; let Q := columnMinor (entry A' d) b
  let H := fillingHorizon A' b d; let M := columnDegree (entry A' d) b
  let i := degreeSplit P Q H M e'; let x := monus e' i
  unfold childLaw; refine .impI ?_
  have split := degree_split_supported P Q H M e'
    (.impI (.impE (Prf.hyp1 (Γ := Γ)) ((filling_coefficient_convolution A' b d e').eqTrans Prf.hyp0)))
  have hi := split.andE₂.andE₁
  have hP := split.andE₂.andE₂.andE₂.andE₁; have hQ := split.andE₂.andE₂.andE₂.andE₂
  have lifts := child_split_at A A' R p w u N T d i x layout.wk radix.wk hd.wk inv.wk hP hQ
  have hPp : _ ⊢[PRAAx] neg (prefixCoefficient A b d (i + a) ≐ qzero) :=
    .impI (.impE hP.wk (lifts.andE₁.andE₁.wk.eqSymm.eqTrans Prf.hyp0))
  have hQp : _ ⊢[PRAAx] neg (columnCoefficient (entry A d) b (x + c) ≐ qzero) :=
    .impI (.impE hQ.wk (lifts.andE₂.andE₁.wk.eqSymm.eqTrans Prf.hyp0))
  have add := projection_split A A' R p w u N T d (i + a) (x + c) layout.wk radix.wk hd.wk hPp hQp
  have top := (row_projection_congr p u N T ((congrAdd (eq_add_of_le hi) (.eqRefl (a + c))).eqTrans
    (by ipra_ring))).eqTrans (add.eqTrans (congrAdd lifts.andE₁.andE₂ lifts.andE₂.andE₂))
  have shift := convolution_step A A' R p w u N T d e' layout.wk radix.wk hd.wk inv.wk top
  exact .andI
    ((prefix_coefficient_congr A b (succ d) (congrAdd (.eqRefl e') (top_prefix_succ b p w u d))).eqTrans
      ((filling_coefficient_convolution A b d (e' + (a + c))).eqTrans
        (shift.eqTrans (filling_coefficient_convolution A' b d e').eqSymm)))
    ((row_projection_congr p u N T (congrAdd (.eqRefl e') (top_prefix_succ b p w u d))).eqTrans
      (top.eqTrans (upper_prefix_succ p w d).eqSymm))

private theorem next_invariant (A A' R p w u N T d : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (inv : Γ ⊢[PRAAx] invariant A A' p w u N T d) : Γ ⊢[PRAAx] invariant A A' p w u N T (succ d) := by
  unfold invariant; refine .impI ?_
  have hd : le (succ d) (columnCount p) :: Γ ⊢[PRAAx] lt d (columnCount p) := Prf.hyp0
  refine .andI ?_ ?_
  · unfold parentLaws
    ipra_enter [he] with [layout := layout.wk, radix := radix.wk, hd, inv := inv.wk]
    exact next_parent_law _ _ _ _ _ _ _ _ _ (var 0) layout radix hd inv
  · unfold childLaws
    ipra_enter [he] with [layout := layout.wk, radix := radix.wk, hd, inv := inv.wk]
    exact next_child_law _ _ _ _ _ _ _ _ _ (var 0) layout radix hd inv

/-! ## The base of the induction -/

private theorem empty_coefficient (F b : PTm n) : Γ ⊢[PRAAx] prefixCoefficient F b zero zero ≐ qone := by
  refine zero_height_coefficient F b zero ?_
  unfold zeroHeights; ipra_enter [hj]; exact lt_zero_absurd _ hj

private theorem base_parent_law (A A' p w u N T e : PTm n) : Γ ⊢[PRAAx] parentLaw A A' p w u N T zero e := by
  unfold parentLaw; refine .impI ?_
  have he := empty_filling_supported_degree A (succ T) e (Prf.hyp0 (Γ := Γ))
  have ω0 := (row_projection_congr p u N T he).eqTrans (projection_zero p u N T)
  refine .andI (le_congr ω0.eqSymm (upper_prefix_zero p w).eqSymm (le_refl zero)) (.impI (.andI ?_ ?_))
  · exact le_congr (top_prefix_zero (succ T) p w u).eqSymm (.eqRefl e) (zero_le e)
  · have right := (congrMonus he.wk (top_prefix_zero (Γ := (rowProjection p u N T e ≐ upperPrefix p w zero) ::
        neg (prefixCoefficient A (succ T) zero e ≐ qzero) :: Γ) (succ T) p w u)).eqTrans (monus_zero zero)
    exact (prefix_coefficient_congr A (succ T) zero he.wk).eqTrans ((empty_coefficient A (succ T)).eqTrans
      ((empty_coefficient A' (succ T)).eqSymm.eqTrans (prefix_coefficient_congr A' (succ T) zero right.eqSymm)))

private theorem base_child_law (A A' p w u N T e : PTm n) : Γ ⊢[PRAAx] childLaw A A' p w u N T zero e := by
  unfold childLaw; refine .impI ?_
  have he := empty_filling_supported_degree A' (succ T) e (Prf.hyp0 (Γ := Γ))
  have degree := (congrAdd he (top_prefix_zero (succ T) p w u)).eqTrans (add_zero zero)
  exact .andI
    ((prefix_coefficient_congr A (succ T) zero degree).eqTrans ((empty_coefficient A (succ T)).eqTrans
      ((empty_coefficient A' (succ T)).eqSymm.eqTrans (prefix_coefficient_congr A' (succ T) zero he.eqSymm))))
    ((row_projection_congr p u N T degree).eqTrans ((projection_zero p u N T).eqTrans (upper_prefix_zero p w).eqSymm))

private theorem base_invariant (A A' p w u N T : PTm n) : Γ ⊢[PRAAx] invariant A A' p w u N T zero := by
  unfold invariant; refine .impI (.andI ?_ ?_)
  · unfold parentLaws; ipra_enter [he]; exact base_parent_law _ _ _ _ _ _ _ (var 0)
  · unfold childLaws; ipra_enter [he]; exact base_child_law _ _ _ _ _ _ _ (var 0)

/-! ## The induction -/

/-- The invariant holds at every prefix of the columns. -/
theorem invariant_holds (A A' R p w u N T d : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) : Γ ⊢[PRAAx] invariant A A' p w u N T d := by
  have all : Γ ⊢[PRAAx] .all (invariant (Syn.shift A) (Syn.shift A') (Syn.shift p) (Syn.shift w)
      (Syn.shift u) (Syn.shift N) (Syn.shift T) (var 0)) :=
    induction_of_formula (invariantSyntax (Syn.shift A) (Syn.shift A') (Syn.shift p) (Syn.shift w) (Syn.shift u)
        (Syn.shift N) (Syn.shift T) (var 0)) (P := invariant (Syn.shift A) (Syn.shift A') (Syn.shift p)
        (Syn.shift w) (Syn.shift u) (Syn.shift N) (Syn.shift T) (var 0)) rfl
      (by simpa [Syn.inst_zero, Syn.subst_inst_shift] using base_invariant (Γ := Γ) A A' p w u N T)
      (by
        simpa [Syn.repl_zero, subst_repl_shift] using
          next_invariant (Syn.shift A) (Syn.shift A') (Syn.shift R) (Syn.shift p) (Syn.shift w) (Syn.shift u)
            (Syn.shift N) (Syn.shift T) (var 0)
            (by simpa [Fm.shift, Syn.shift] using layout.shift.wk)
            (by simpa [Fm.shift, Syn.shift] using radix.shift.wk) Prf.hyp0)
  ipra_elim all at d

/-! ## The statements -/

/-- A degree with a nonzero coefficient in the fold of the first `d` parent columns has row
projection at most the upper prefix. -/
theorem parent_projection_le (A A' R p w u N T d e : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] le d (columnCount p))
    (support : Γ ⊢[PRAAx] neg (prefixCoefficient A (succ T) d e ≐ qzero)) :
    Γ ⊢[PRAAx] le (degreeRowProjection (succ T) e N u (exponentRadix p)) (upperPrefix p w d) :=
  (parent_law_of_invariant A A' p w u N T d e (invariant_holds A A' R p w u N T d layout radix) hd support).andE₁

/-- At a degree whose row projection is the upper prefix, a nonzero parent coefficient is the child
coefficient at the degree with the top prefix removed. -/
theorem parent_top_coefficient (A A' R p w u N T d e : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] le d (columnCount p))
    (support : Γ ⊢[PRAAx] neg (prefixCoefficient A (succ T) d e ≐ qzero))
    (top : Γ ⊢[PRAAx] degreeRowProjection (succ T) e N u (exponentRadix p) ≐ upperPrefix p w d) :
    Γ ⊢[PRAAx] le (topPrefix (succ T) p w u d) e ⋏
      (prefixCoefficient A (succ T) d e ≐
        prefixCoefficient A' (succ T) d (monus e (topPrefix (succ T) p w u d))) :=
  Prf.impE
    (parent_law_of_invariant A A' p w u N T d e (invariant_holds A A' R p w u N T d layout radix) hd support).andE₂
    top

/-- A nonzero child coefficient is the parent coefficient at the degree with the top prefix added,
and that degree has the upper prefix as its row projection. -/
theorem child_top_coefficient (A A' R p w u N T d e' : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T) (hd : Γ ⊢[PRAAx] le d (columnCount p))
    (support : Γ ⊢[PRAAx] neg (prefixCoefficient A' (succ T) d e' ≐ qzero)) :
    Γ ⊢[PRAAx] (prefixCoefficient A (succ T) d (e' + topPrefix (succ T) p w u d) ≐
        prefixCoefficient A' (succ T) d e') ⋏
      (degreeRowProjection (succ T) (e' + topPrefix (succ T) p w u d) N u (exponentRadix p) ≐
        upperPrefix p w d) :=
  child_law_of_invariant A A' p w u N T d e' (invariant_holds A A' R p w u N T d layout radix) hd support

/-- The top coefficient recurrence: at a degree `e' + Top` whose row projection is the upper row
code of the interlacing word, the coefficient of the parent filling polynomial is the coefficient
of the child filling polynomial at `e'`. -/
theorem product_top_coefficient (A A' R p w u N T e' : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (top : Γ ⊢[PRAAx] degreeRowProjection (succ T) (e' + topPrefix (succ T) p w u (columnCount p)) N u
      (exponentRadix p) ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] prefixCoefficient A (succ T) (columnCount p) (e' + topPrefix (succ T) p w u (columnCount p)) ≐
      prefixCoefficient A' (succ T) (columnCount p) e' :=
  let D := columnCount p; let t := topPrefix (succ T) p w u D
  .orE (eq_or_ne (prefixCoefficient A (succ T) D (e' + t)) qzero)
    (.orE (eq_or_ne (prefixCoefficient A' (succ T) D e') qzero)
      (Prf.hyp1.eqTrans Prf.hyp0.eqSymm)
      ((child_top_coefficient A A' R p w u N T D e' layout.wk.wk radix.wk.wk (le_refl D) Prf.hyp0).andE₁))
    ((parent_top_coefficient A A' R p w u N T D (e' + t) layout.wk radix.wk (le_refl D) Prf.hyp0
        (top.wk.eqTrans (upper_prefix_full p w).eqSymm)).andE₂.eqTrans
      (prefix_coefficient_congr A' (succ T) D (add_monus e' t)))

/-- The coefficient of the parent filling polynomial vanishes at every degree whose row projection
exceeds the upper row code of the interlacing word. -/
theorem product_above_zero (A A' R p w u N T e : PTm n)
    (layout : Γ ⊢[PRAAx] borderLayout A A' R p w u N)
    (radix : Γ ⊢[PRAAx] le (heightPrefix p (columnCount p)) T)
    (above : Γ ⊢[PRAAx] lt (upperRowCode p w) (degreeRowProjection (succ T) e N u (exponentRadix p))) :
    Γ ⊢[PRAAx] prefixCoefficient A (succ T) (columnCount p) e ≐ qzero :=
  .orE (eq_or_ne (prefixCoefficient A (succ T) (columnCount p) e) qzero) Prf.hyp0
    (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le above.wk (le_congr (.eqRefl _) (upper_prefix_full p w)
      (parent_projection_le A A' R p w u N T (columnCount p) e layout.wk radix.wk (le_refl _) Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotProduct
