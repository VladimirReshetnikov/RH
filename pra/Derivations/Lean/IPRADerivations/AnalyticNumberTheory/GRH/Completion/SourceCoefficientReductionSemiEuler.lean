import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSignedScalar
import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalRowElimination

/-!
# Semi-invariant coefficient rows: the statements, and the Euler operator of one variable

This module states the route from the per-row statement
`SourceCoefficientReductionExpansionRows.expansionRows` to a class of coefficient rows defined by
column-raising derivations, records which of its statements hold for the diagrams of the family
table, and proves the first object-level ingredient: the product rule for the Euler operator
`x_l ∂/∂x_l` on Kronecker-coded coefficient buffers.

## Setting

In the cell `(q, c)` of the family table of a packed shape `S`, the row `a < q` has the colour
`ρ(a)`, the column `j` has the colour `κ(j)` and the height `h_j`. The variable `x_{a,k}` has the
label `pairT a k`; at a radix `b` above the total degree, the monomial `∏ x_l ^ n_l` is the degree
`Σ n_l · b ^ l`, and `n_l` is the digit `dg b l e` of that degree. A filling chooses for every column
`j` a set `I_j` of `h_j` rows of the colour `κ(j)`; its polynomial is `∏_j det (x_{a,k})`, `a ∈ I_j`,
`k < h_j`. The weight of the cell is `λ(τ, k) = #{j : κ(j) = τ, k < h_j}`.

## The class

`𝒞(q, c)` is the set of coefficient rows `Q` (functions of the degree) with

* (W) every degree `e` with `Q[e] ≠ 0` is the degree of a monomial in the variables `x_{a,k}`,
  `a < q`, and for every colour `τ` and every `k` the digits of `e` at the labels `(a, k)` with
  `ρ(a) = τ` add up to `λ(τ, k)`;
* (R) for every colour `τ` and every `k`, the row `E^τ_k Q` is zero, where
  `E^τ_k = Σ_{a < q, ρ(a) = τ} x_{a,k} ∂/∂x_{a,k+1}`: for every degree `d`,
  `Σ_a dg b (a, k+1) (d_a) · Q[d_a] = 0` with `d_a = d + b ^ (a, k+1) - b ^ (a, k)`.

The operators `E^τ_{k',k}` with `k' < k` are iterated commutators of the adjacent ones, so (R) for
adjacent columns is the whole condition. Both conditions are bounded formulas in `Q`.

## Statements

1. Every filling polynomial is in the class. `E^τ_k` is a derivation; applied to a minor on the
   columns `0, …, h - 1` it gives the determinant in which the column `k + 1` is replaced by the
   column `k`, which has two equal columns if `k + 1 < h` and has no variable to differentiate
   otherwise.
2. The class is closed under Gaussian rational combinations.
3. Base. For `q = 0` the class is the constants if all heights are zero and is zero otherwise; the
   family has one member, the empty filling, exactly in the first case.
4. Layer statement. Let `u = q` be the last row of the cell `(q + 1, c)`, `τ = ρ(u)`, `p` the
   profile, and `ω(e) = Σ_k dg b (u, k) e · B ^ k` the row projection (`B = exponentRadix p`). Let
   `Q ∈ 𝒞(q + 1, c)` and let `ω₀ = Σ_k γ_k B ^ k` be such that `Q[e] = 0` whenever `ω(e) > ω₀`.
   * (a) If `Q[e] ≠ 0` for some `e` with `ω(e) = ω₀`, then `γ_k ≤ λ(τ, k) - λ(τ, k + 1)` for every
     `k`: `ω₀ = upperRowCode p w` for the interlacing word `w` with the digits `γ_k`.
   * (b) The row `G[e'] = Q[e' + Top_w]`, on the degrees `e'` without a variable of the row `u`, is
     in `𝒞(q, childAddress p w)`. Here `Top_w = Σ_k γ_k · b ^ (u, k)` is `topPrefix`.
5. Uniqueness. A row of `𝒞(q, c)` that vanishes at the pivot degrees of all members of the family
   `familyAt S q c` is zero.
6. Conclusion. For an increasing filling `i`, the row `M[i] - (M[i] · Û) · B` is in the class by 1
   and 2 and vanishes at the pivot degrees because `B · Û` is the identity; by 5 it is zero. This is
   `expansionIdentity`, hence `expansionRows`.

## What holds and what the proofs need

The statements 1 to 6 are true for these diagrams, with the colours treated separately: the
variables of different colours are disjoint, and over a field of characteristic zero `𝒞(q, c)` is the
space of Borel semi-invariants of weight `λ` in the rows below `q`, which is spanned by the family
(`TerminalSourceBorelFiniteRows.compiled_family_span_eq_finite_nabla`, over every commutative
ring). Its dimension is the product over the colours of the dimensions of the Schur modules of the
conjugate partitions of the column heights, the number of chains of interlacing words.

Checked by exact linear algebra over the rationals (kernel of (R) on the monomials of (W), span of
all filling polynomials, family built by the recurrence of the table, leading monomials for the
order that compares the last row first and in a row the highest column first):

* heights `(1)`, three rows: class 3, fillings 3, family 3;
* heights `(1, 1)`, three rows: class 6, fillings 9 of rank 6, family 6;
* heights `(2, 1)`, three rows: class 8, fillings 9 of rank 8, family 8; the one relation is
  `([a, r] | [b]) - ([b, r] | [a]) = ([a, b] | [r])`. Four rows: 20, 24 of rank 20, 20;
* heights `(2, 2)` and `(3, 1)`, four rows: 20 and 15; heights `(2, 1, 1)`, four rows: 45;
* two colours, row colours `(0, 1, 0)`, columns of colours `(0, 1)` and heights `(1, 1)`: 2, 2, 2;
  row colours `(1, 0, 0, 1, 0)`, column colours `(0, 1, 0)`, heights `(2, 2, 1)`: 8, 9 of rank 8, 8.

In every case the set of leading monomials of the class is the set of leading monomials of the
family members, and these are pairwise distinct. So the class is never larger than the span of the
fillings, and 5 holds.

Two points of the proofs differ from a descent that produces coefficients.

* Form of the induction. The object theory has induction for quantifier-free formulas only. The
  statement "every row of the class is a combination of the family rows" quantifies over the row and
  asserts the existence of a coefficient code; an induction on the row count for it is not
  available. Statement 5 is a bounded formula in `q`, `c` and `Q`. Its proof passes from `Q` in the
  cell `(q + 1, c)` to one row in one child cell: the top layer `G` of 4 (b) for the largest row
  projection `ω₀` in the support of `Q`, which is not zero and vanishes at the pivot degrees of the
  child (`product_top_coefficient`). So it is an induction on `q` in which the parameters `(c, Q)`
  are replaced by terms in `(c, Q)`; this is derivable from quantifier-free induction by iterating
  the replacement.
* The interlacing bound 4 (a) is not a consequence of the weights and of the comparison of
  coefficients at the top layer. That comparison proves 4 (b): the coefficient of `E^τ_k Q` at
  `d + Top_w` is the coefficient of `E^τ_k G` at `d`, because the term of the row `u` reads `Q` at a
  degree whose row projection is `ω₀ + B ^ (k + 1) - B ^ k > ω₀`. The weights then give only
  `γ_k - γ_{k+1} ≤ λ(τ, k) - λ(τ, k + 1)`. Example: one column of height 2, `Q = x_{u,0} x_{u,1}`.
  Here `γ = (1, 1)`, the top coefficient is the constant one, which is in the class of the heights
  `(0)`, and the weights agree, but `γ_0 = 1 > λ_0 - λ_1 = 0`; `Q` is not in the class because
  `E_0 Q = x_{u,0}²`, a coefficient of `E_0 Q` below the top layer. The bound needs the lowering
  operator `F = Σ_a x_{a,k+1} ∂/∂x_{a,k}`: with `m = λ(τ, k) - λ(τ, k + 1)`,
  `E F^n Q = n (m - n + 1) F^(n-1) Q` for `Q` in the class, and `F^n Q = 0` for `n > λ(τ, k)` by
  (W); descending on `n` gives `F^(m+1) Q = 0`, and the coefficient of `F^(m+1) Q` at the degree
  `e + (m + 1)(b ^ (u, k+1) - b ^ (u, k))` for a top degree `e` is
  `γ_k (γ_k - 1) ⋯ (γ_k - m) · Q[e]`, so `γ_k ≤ m`.

## Proved in this module

For arbitrary terms in an arbitrary context:

* `digitScalar b l e` is the Gaussian scalar of the digit `dg b l e`; `eulerRow C N b l` is the
  buffer of horizon `N` whose coefficient of degree `e` is `digitScalar b l e` times the coefficient
  of `C` (`euler_row_coefficient`): the coefficients of `x_l ∂/∂x_l` applied to `C`;
* `sum_pair_add`: the Gaussian sum of two finite sums of the same length with different data is one
  finite sum;
* `euler_convolution`: the product rule. If at every split `i` of the degree `e` with two nonzero
  factor coefficients the digit of `e` is the sum of the digits of `i` and `e - i`
  (`digitSplits P Q N M b l e`), then `digitScalar b l e` times the Cauchy sum of `P` and `Q` at `e`
  is the sum of the Cauchy sums of `eulerRow P`, `Q` and of `P`, `eulerRow Q` at `e`;
* `digit_split_of_counts`: the digit equation of `digitSplits` at a split of two degrees that are
  represented by label multiplicities of total at most `T`, at the radix `succ T`.

## The object-level development after this module

`SourceCoefficientReductionSemiRaising` (one derivation `x_{l'} ∂/∂x_l`),
`SourceCoefficientReductionSemiDerivation` (a finite sum of such derivations and its Leibniz rule),
`SourceCoefficientReductionSemiColumn` (the operator `E^τ_k` and condition (R) as the formula
`rowVanishes (columnDerived C N b Rc τ k q) N`), `SourceCoefficientReductionSemiLinear` (linearity,
which is statement 2 for condition (R)) and `SourceCoefficientReductionSemiFold` (the step from a
prefix of a filling to the next column) are proved for arbitrary terms. Statement 1 for a filling
`F` of a cell is reduced by them to two statements, which later modules prove:

* the minor of every column is killed (`SourceCoefficientReductionSemiMinor.column_raising_kills_column`);
* the digit hypothesis `SourceCoefficientReductionSemiFold.foldSplits` for every prefix
  (`SourceCoefficientReductionSemiFillingSplits.fold_splits_of_layout`).

The induction on the number of columns is `SourceCoefficientReductionSemiFilling.
column_raising_kills_filling`, and `SourceCoefficientReductionSemiPivotReduction.
search_result_of_pivot_uniqueness` is the conclusion 6 from uniqueness on the pivot degrees. That
uniqueness, with the statements 4 (a) and 4 (b) it needs, is not proved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiEuler

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qadd qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qadd_congr qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside data)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (distribute_right)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual multiply_body_at)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_congr_parts)
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum)

open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The scalar of a digit -/

/-- The Gaussian scalar of the digit of the degree `e` at the label `l`, at the radix `b`. -/
def digitScalar (b l e : PTm n) : PTm n := signed (dg b l e) zero

ipra_subst digitScalar [dg]

/-- The digit respects equality of the degree. -/
theorem digit_congr (b l : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] dg b l e ≐ dg b l e' :=
  congrAp2 remF (congrAp2 quoF h (.eqRefl _)) (.eqRefl _)

theorem digit_scalar_congr (b l : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] digitScalar b l e ≐ digitScalar b l e' :=
  signed_congr_parts (digit_congr b l h) (.eqRefl _)

/-- If the digit of `e` is the sum of the digits of `i` and `j`, the scalars add. -/
theorem digit_scalar_add (b l e i j : PTm n) (h : Γ ⊢[PRAAx] dg b l e ≐ dg b l i + dg b l j) :
    Γ ⊢[PRAAx] digitScalar b l e ≐ qadd (digitScalar b l i) (digitScalar b l j) :=
  (signed_congr_parts h (add_zero (zero : PTm n)).eqSymm).eqTrans (signed_add _ _ _ _).eqSymm

/-! ## The Euler operator of one variable on a coefficient buffer -/

/-- The coefficient of degree `e` of `x_l ∂/∂x_l` applied to the buffer `C` of horizon `N`. -/
def eulerCoefficient (C N b l e : PTm n) : PTm n :=
  qmul (digitScalar b l e) (exponentCoefficient C N e)

ipra_subst eulerCoefficient

theorem euler_coefficient_congr (C N b l : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] eulerCoefficient C N b l e ≐ eulerCoefficient C N b l e' := by
  ipra_congr (eulerCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl C, .eqRefl N, .eqRefl b, .eqRefl l, h]

/-- The data of `eulerRow`. -/
def eulerData (C N b l : PTm n) : PTm n := pairT C (pairT N (pairT b l))

ipra_subst eulerData

/-- The entry program of `eulerRow`: the entry `j` is the coefficient of degree `N - j`. -/
def eulerBody : PTm 2 :=
  eulerCoefficient (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (monus (fstT (sndT (var 1))) (var 0))

/-- The buffer of horizon `N` of `x_l ∂/∂x_l` applied to the buffer `C` of horizon `N`. -/
def eulerRow (C N b l : PTm n) : PTm n := sequence eulerBody (succ N) (eulerData C N b l)

ipra_subst eulerRow

theorem euler_body_at (C N b l j : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerBody j (eulerData C N b l) ≐ eulerCoefficient C N b l (monus N j) := by
  simp [eulerBody, eulerData, inst2]
  have t1 := snd_pair (Γ := Γ) C (pairT N (pairT b l))
  have t2 := t1.sndE
  ipra_congr (eulerCoefficient (var 0) (var 1) (var 2) (var 3) (monus (var 1) (var 4)) : PTm 5)
    with [fst_pair C (pairT N (pairT b l)), t1.fstE, t2.fstE, t2.sndE, .eqRefl j]

/-- The entry of the buffer at the position of a degree inside the horizon. -/
theorem euler_row_entry (C N b l i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (eulerRow C N b l) (monus N i) ≐ eulerCoefficient C N b l i :=
  (sequence_decode eulerBody (Order.lt_succ_of_le (Common.monus_le_self N i)) (x := eulerData C N b l)).eqTrans
    ((euler_body_at C N b l _).eqTrans (euler_coefficient_congr C N b l (Common.monus_monus_of_le hi)))

/-- The coefficient of degree `e` of `eulerRow C N b l` is the digit scalar of `e` times the
coefficient of `C`, at every degree. -/
theorem euler_row_coefficient (C N b l e : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (eulerRow C N b l) N e ≐ eulerCoefficient C N b l e :=
  .orE (lt_or_le N e)
    ((exponent_outside _ _ _ Prf.hyp0).eqTrans
      ((qmul_congr (.eqRefl _) (exponent_outside C N e Prf.hyp0)).eqTrans (qmul_zero_right _)).eqSymm)
    ((exponent_inside _ _ _ Prf.hyp0).eqTrans (euler_row_entry C N b l e Prf.hyp0))

/-! ## Two finite sums with different data -/

/-- The body `t` reading its data from the first component of a pair. -/
def leftData (t : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] t

/-- The body `t` reading its data from the second component of a pair. -/
def rightData (t : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] t

theorem left_data_at (t : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftData t) i (pairT x y) ≐ inst2 t i x := by
  have bind : inst2 (leftData t) i (pairT x y) = inst2 t i (fstT (pairT x y)) := by
    simp only [leftData, inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
  exact bind ▸ congrInst2 t (.eqRefl i) (fst_pair x y)

theorem right_data_at (t : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightData t) i (pairT x y) ≐ inst2 t i y := by
  have bind : inst2 (rightData t) i (pairT x y) = inst2 t i (sndT (pairT x y)) := by
    simp only [rightData, inst2, Syn.subst_subst]; congr 1; funext j; fin_cases j <;> simp
  exact bind ▸ congrInst2 t (.eqRefl i) (snd_pair x y)

/-- The Gaussian sum of two finite sums of the same length, with the data `x` and `y`, is the
finite sum of the termwise sums, with the data `pairT x y`. -/
theorem sum_pair_add (t u : PTm 2) (m x y : PTm n) :
    Γ ⊢[PRAAx] qadd (GaussianRationalFiniteSum.sum t m x) (GaussianRationalFiniteSum.sum u m y) ≐
      GaussianRationalFiniteSum.sum (GaussianRationalFiniteSum.addBody (leftData t) (rightData u)) m (pairT x y) := by
  refine (qadd_congr ?_ ?_).eqTrans (GaussianRationalFiniteSum.sum_add _ _ _ _).eqSymm
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    unfold termsEqual
    ipra_enter [hi]
    exact (left_data_at t _ _ (var 0)).eqSymm
  · refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    unfold termsEqual
    ipra_enter [hi]
    exact (right_data_at u _ _ (var 0)).eqSymm

/-! ## The product rule for one split -/

private theorem zero_sum : Γ ⊢[PRAAx] qadd (qzero : PTm n) qzero ≐ qzero := qzero_add _ qzero_canonical

/-- `(a + c) (p q) = (a p) q + p (c q)`, where the scalar `s` is `a + c` unless `p` or `q` is zero. -/
private theorem scalar_leibniz (s a c p q : PTm n)
    (h : Γ ⊢[PRAAx] neg (p ≐ qzero) ⟶ neg (q ≐ qzero) ⟶ s ≐ qadd a c) :
    Γ ⊢[PRAAx] qmul s (qmul p q) ≐ qadd (qmul (qmul a p) q) (qmul p (qmul c q)) :=
  .orE (eq_or_ne p qzero)
    (((qmul_congr (.eqRefl _) ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
        (qmul_zero_right _)).eqTrans
      ((qadd_congr
          ((qmul_congr ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans
            (qmul_zero_left _))
          ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans zero_sum).eqSymm)
    (.orE (eq_or_ne q qzero)
      (((qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))).eqTrans
          (qmul_zero_right _)).eqTrans
        ((qadd_congr
            ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))
            ((qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))).eqTrans
              (qmul_zero_right _))).eqTrans zero_sum).eqSymm)
      ((qmul_congr ((h.wk.wk.impE Prf.hyp1).impE Prf.hyp0) (.eqRefl _)).eqTrans
        ((distribute_right a c (qmul p q)).eqTrans
          (qadd_congr (qmul_associative a p q).eqSymm
            ((qmul_associative c p q).eqSymm.eqTrans
              ((qmul_congr (qmul_commutative c p) (.eqRefl _)).eqTrans (qmul_associative p c q)))))))

/-- At every split `i ≤ e` of the degree `e` with two nonzero factor coefficients, the digit of `e`
at the label `l` is the sum of the digits of `i` and of `e - i`. -/
def digitSplits (P Q N M b l e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift e)) ⟶
    neg (exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0) ≐ qzero) ⟶
    neg (exponentCoefficient (Syn.shift Q) (Syn.shift M) (monus (Syn.shift e) (var 0)) ≐ qzero) ⟶
    (dg (Syn.shift b) (Syn.shift l) (Syn.shift e) ≐
      dg (Syn.shift b) (Syn.shift l) (var 0) + dg (Syn.shift b) (Syn.shift l) (monus (Syn.shift e) (var 0))))

ipra_subst digitSplits [subst_up_shift', dg]

/-- Read `digitSplits` at one split. -/
theorem digit_splits_at (P Q N M b l e i : PTm n) (h : Γ ⊢[PRAAx] digitSplits P Q N M b l e)
    (hi : Γ ⊢[PRAAx] lt i (succ e))
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient P N i ≐ qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient Q M (monus e i) ≐ qzero)) :
    Γ ⊢[PRAAx] dg b l e ≐ dg b l i + dg b l (monus e i) := by
  ipra_elim h at i with [hi, hP, hQ] using [digitSplits, dg]

/-- A summand whose split fits the degree is the product of the two factor coefficients. -/
private theorem term_factor (P Q N M e i : PTm n) (hi : Γ ⊢[PRAAx] le i N) (he : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] degreeTerm P Q N M e i ≐
      qmul (exponentCoefficient P N i) (exponentCoefficient Q M (monus e i)) :=
  (term_inside P Q N M e i he).eqTrans (qmul_congr (exponent_inside P N i hi).eqSymm (.eqRefl _))

/-- The product rule for one summand of the Cauchy sum. -/
private theorem term_leibniz (P Q N M b l e i : PTm n) (splits : Γ ⊢[PRAAx] digitSplits P Q N M b l e)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] qmul (digitScalar b l e) (degreeTerm P Q N M e i) ≐
      qadd (degreeTerm (eulerRow P N b l) Q N M e i) (degreeTerm P (eulerRow Q M b l) N M e i) := by
  refine .orE (lt_or_le e i) ?_ ?_
  · exact ((qmul_congr (.eqRefl _) (term_after P Q N M e i Prf.hyp0)).eqTrans (qmul_zero_right _)).eqTrans
      ((qadd_congr (term_after (eulerRow P N b l) Q N M e i Prf.hyp0)
        (term_after P (eulerRow Q M b l) N M e i Prf.hyp0)).eqTrans zero_sum).eqSymm
  · exact (qmul_congr (.eqRefl _) (term_factor P Q N M e i hi.wk Prf.hyp0)).eqTrans
      ((scalar_leibniz _ _ _ _ _
          (.impI (.impI (digit_scalar_add b l e i (monus e i)
            (digit_splits_at P Q N M b l e i splits.wk.wk.wk (Order.lt_succ_of_le Prf.hyp0.wk.wk)
              Prf.hyp1 Prf.hyp0))))).eqTrans
        (qadd_congr
          ((term_factor (eulerRow P N b l) Q N M e i hi.wk Prf.hyp0).eqTrans
            (qmul_congr (euler_row_coefficient P N b l i) (.eqRefl _))).eqSymm
          ((term_factor P (eulerRow Q M b l) N M e i hi.wk Prf.hyp0).eqTrans
            (qmul_congr (.eqRefl _) (euler_row_coefficient Q M b l (monus e i)))).eqSymm))

/-! ## The product rule for the Cauchy sum -/

/-- The product rule for the Euler operator of the label `l`. If at every split of the degree `e`
with two nonzero factor coefficients the digit of `e` at `l` is the sum of the digits of the two
parts, then the digit scalar of `e` times the Cauchy sum of `P` and `Q` at `e` is the Cauchy sum of
`eulerRow P` and `Q` plus the Cauchy sum of `P` and `eulerRow Q`, at `e`. -/
theorem euler_convolution (P Q N M b l e : PTm n) (splits : Γ ⊢[PRAAx] digitSplits P Q N M b l e) :
    Γ ⊢[PRAAx] qmul (digitScalar b l e) (degreeConvolution P Q N M e) ≐
      qadd (degreeConvolution (eulerRow P N b l) Q N M e) (degreeConvolution P (eulerRow Q M b l) N M e) := by
  refine (GaussianRationalFiniteSum.sum_multiply degreeBody (digitScalar b l e) (succ N)
      (data P Q N M e)).eqSymm.eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans
      (sum_pair_add degreeBody degreeBody (succ N) (data (eulerRow P N b l) Q N M e)
        (data P (eulerRow Q M b l) N M e)).eqSymm)
  unfold termsEqual
  ipra_enter [hi] with [splits]
  exact ((multiply_body_at degreeBody _ (var 0) _).eqTrans
      (qmul_congr (.eqRefl _) (degree_body_at _ _ _ _ _ (var 0)))).eqTrans
    ((term_leibniz _ _ _ _ _ _ _ (var 0) splits (Order.le_of_lt_succ hi)).eqTrans
      (qadd_congr ((left_data_at degreeBody _ _ (var 0)).eqTrans (degree_body_at _ _ _ _ _ (var 0)))
        ((right_data_at degreeBody _ _ (var 0)).eqTrans (degree_body_at _ _ _ _ _ (var 0)))).eqSymm)

/-! ## The digit equation from label multiplicities -/

/-- If the two parts `i` and `e - i` of a split `i ≤ e` are represented at the radix `succ T` by the
label multiplicities `A` and `B`, of total at most `T`, the digit of `e` at a label `l` below the
label bound is the sum of the digits of the two parts. -/
theorem digit_split_of_counts (A B T Nl l e i : PTm n) (hi : Γ ⊢[PRAAx] le i e)
    (repA : Γ ⊢[PRAAx] substitutedExponent A (succ T) Nl ≐ i)
    (repB : Γ ⊢[PRAAx] substitutedExponent B (succ T) Nl ≐ monus e i)
    (total : Γ ⊢[PRAAx] le (totalDegree A Nl + totalDegree B Nl) T) (hl : Γ ⊢[PRAAx] lt l Nl) :
    Γ ⊢[PRAAx] dg (succ T) l e ≐ dg (succ T) l i + dg (succ T) l (monus e i) :=
  (digit_congr (succ T) l ((eq_add_of_le hi).eqTrans (congrAdd repA.eqSymm repB.eqSymm))).eqTrans
    ((digit_of_exponent_sum A B T Nl l total hl).eqTrans
      (congrAdd (digit_congr (succ T) l repA) (digit_congr (succ T) l repB)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiEuler
