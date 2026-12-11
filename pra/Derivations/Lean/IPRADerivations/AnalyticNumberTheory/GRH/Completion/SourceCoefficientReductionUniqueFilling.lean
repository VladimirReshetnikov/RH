import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFilling

/-!
# The weight condition for the monomials of a coloured filling

Let `F` be a filling with `D` columns that is coloured by the row lists `Rw`, the row colours `Rc`,
the column colours `κs` and the row count `q`
(`SourceCoefficientReductionSemiFillingSplits.colouredFilling`), and let the heights of its columns
add up to at most `T`. At the radix `succ T`, for every prefix `d ≤ D`, every colour `τ`, every
column ordinal `k` and every degree `e` at which the polynomial of the first `d` columns has a
nonzero coefficient,

    colourDigits (succ T) Rc τ k q e ≐ weightPrefix F κs τ k d,

that is

    Σ_{a < q} eqb Rc[a] τ · dg (succ T) (pairT a k) e = Σ_{j < d} eqb κs[j] τ · [k < sndT F[j]]

(`filling_weight`). This is condition (W) of the class of `SourceCoefficientReductionSemiEuler` for
the monomials of a filling polynomial. The statement is unconditional, for arbitrary terms in an
arbitrary context.

`weightedBelow X N Hb b Rc τ k q w` is the bounded formula "every degree below `Hb` with a nonzero
coefficient of the buffer `X` of horizon `N` has the multiplicity `w`"; `weighted_at` reads it at a
degree with a nonzero coefficient when `Hb` is `succ N`.

The proof is an induction on `d` for a bounded formula. The polynomial of no columns has its only
coefficient at the degree zero. In the step, a degree `x` whose multiplicity is not the weight of
the longer prefix has a zero coefficient: every summand of the Cauchy sum of the prefix and the
minor of the next column at `x` is zero, because at a split with two nonzero factor coefficients the
digits add (`SourceCoefficientReductionUniqueDigits.split_digit_at`), the first part has the weight
of the prefix by the induction hypothesis and the second part has the weight of the column
(`SourceCoefficientReductionUniqueWeight.minor_weight`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueFilling

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SourceCoefficientReductionPivotConvolution (filling_coefficient_convolution)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open SourceCoefficientReductionSemiFillingSplits
  (colouredFilling coloured_column_at heightSum column_height_le)
open SourceCoefficientReductionUniqueDigits (split_digit_at)
open SourceCoefficientReductionUniqueWeight
  (colourDigits colour_digits_congr colour_digits_zero colour_digits_add digitsSplit
    minor_weight weightPrefix weight_prefix_zero weight_prefix_succ)
open TerminalFillingPolynomialProduct
  (fillingPolynomial fillingHorizon empty_filling_supported_degree)

open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The weight condition for a buffer -/

/-- Every degree below `Hb` at which the buffer `X` of horizon `N` has a nonzero coefficient has the
multiplicity `w` of the variables of the colour `τ` and the column `k`. -/
def weightedBelow (X N Hb b Rc τ k q w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Hb) ⟶
    neg (exponentCoefficient (Syn.shift X) (Syn.shift N) (var 0) ≐ qzero) ⟶
    colourDigits (Syn.shift b) (Syn.shift Rc) (Syn.shift τ) (Syn.shift k) (Syn.shift q) (var 0) ≐ Syn.shift w)

ipra_subst weightedBelow [subst_up_shift']

/-- Read the weight condition at a degree with a nonzero coefficient. -/
theorem weighted_at (X N b Rc τ k q w e : PTm n) (h : Γ ⊢[PRAAx] weightedBelow X N (succ N) b Rc τ k q w)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient X N e ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits b Rc τ k q e ≐ w := by
  have he : Γ ⊢[PRAAx] lt e (succ N) :=
    .orE (lt_or_le N e) (.botE _ (.impE hx.wk (exponent_outside X N e Prf.hyp0)))
      (Order.lt_succ_of_le Prf.hyp0)
  ipra_elim h at e with [he, hx] using [weightedBelow]

/-! ## The step -/

section Step

variable (F Rw Rc κs q D T τ k d x : PTm n)

/-- At a split with two nonzero factor coefficients the degree has the weight of the longer
prefix. -/
private theorem split_weight (i : PTm n) (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] weightedBelow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d)
      (succ (fillingHorizon F (succ T) d)) (succ T) Rc τ k q (weightPrefix F κs τ k d))
    (hi : Γ ⊢[PRAAx] le i x)
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i ≐
      qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i) ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q x ≐ weightPrefix F κs τ k (succ d) := by
  have col := coloured_column_at F Rw Rc κs q D d layout hd
  have split : Γ ⊢[PRAAx] digitsSplit (succ T) k q x i (monus x i) := by
    unfold digitsSplit
    ipra_enter [ha] with [layout, heights, hd, hi, hP, hQ]
    exact split_digit_at _ _ _ _ _ _ _ _ _ (var 0) _ _ layout heights hd ha hi hP hQ
  have first := weighted_at _ _ _ _ _ _ _ _ i ih hP
  have second := minor_weight (fstT (entry F d)) (entry Rw d) T (sndT (entry F d)) Rc τ (entry κs d) k q
    (monus x i) col.andE₁ (column_height_le F D T d heights hd) col.andE₂ hQ
  exact (colour_digits_add _ _ _ _ _ _ _ _ split).eqTrans
    ((congrAdd first second).eqTrans (weight_prefix_succ F κs τ k d).eqSymm)

/-- A summand of the Cauchy sum at a degree whose multiplicity is not the weight of the longer
prefix is zero. -/
private theorem term_zero (i : PTm n) (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] weightedBelow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d)
      (succ (fillingHorizon F (succ T) d)) (succ T) Rc τ k q (weightPrefix F κs τ k d))
    (hne : Γ ⊢[PRAAx] neg (colourDigits (succ T) Rc τ k q x ≐ weightPrefix F κs τ k (succ d)))
    (hi : Γ ⊢[PRAAx] le i (fillingHorizon F (succ T) d)) :
    Γ ⊢[PRAAx] degreeTerm (fillingPolynomial F (succ T) d) (columnMinor (entry F d) (succ T))
      (fillingHorizon F (succ T) d) (columnDegree (entry F d) (succ T)) x i ≐ qzero := by
  refine .orE (lt_or_le x i) (term_after _ _ _ _ x i Prf.hyp0) ?_
  ipra_branch he with [layout, heights, hd, ih, hne, hi]
  have factor := (term_inside (fillingPolynomial F (succ T) d) (columnMinor (entry F d) (succ T))
      (fillingHorizon F (succ T) d) (columnDegree (entry F d) (succ T)) x i he).eqTrans
    (qmul_congr (exponent_inside (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i hi).eqSymm
      (.eqRefl _))
  refine .orE (eq_or_ne (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i) qzero)
    (factor.wk.eqTrans ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))) ?_
  ipra_branch hP with [layout, heights, hd, ih, hne, he, factor]
  refine .orE (eq_or_ne (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i)) qzero)
    (factor.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))) ?_
  exact .botE _ (.impE hne.wk (split_weight _ _ _ _ _ _ _ _ _ _ _ i
    layout.wk heights.wk hd.wk ih.wk he.wk hP.wk Prf.hyp0))

/-- The coefficient of the longer prefix at a degree whose multiplicity is not its weight is
zero. -/
private theorem coefficient_zero (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] weightedBelow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d)
      (succ (fillingHorizon F (succ T) d)) (succ T) Rc τ k q (weightPrefix F κs τ k d))
    (hne : Γ ⊢[PRAAx] neg (colourDigits (succ T) Rc τ k q x ≐ weightPrefix F κs τ k (succ d))) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F (succ T) (succ d)) (fillingHorizon F (succ T) (succ d))
      x ≐ qzero := by
  refine (filling_coefficient_convolution F (succ T) d x).eqTrans ?_
  ipra_qsum_zero [hi] with [layout, heights, hd, ih, hne] using [GaussianRationalDegreeConvolution.degreeConvolution]
  exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans
    (term_zero _ _ _ _ _ _ _ _ _ _ _ (var 0) layout heights hd ih hne (Order.le_of_lt_succ hi))

/-- A degree with a nonzero coefficient of the longer prefix has its weight. -/
private theorem step_at (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] weightedBelow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d)
      (succ (fillingHorizon F (succ T) d)) (succ T) Rc τ k q (weightPrefix F κs τ k d))
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) (succ d))
      (fillingHorizon F (succ T) (succ d)) x ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q x ≐ weightPrefix F κs τ k (succ d) :=
  .orE (eq_or_ne (colourDigits (succ T) Rc τ k q x) (weightPrefix F κs τ k (succ d))) Prf.hyp0
    (.botE _ (.impE hx.wk
      (coefficient_zero F Rw Rc κs q D T τ k d x layout.wk heights.wk hd.wk ih.wk Prf.hyp0)))

end Step

/-! ## The invariant -/

/-- The invariant at the prefix `d`: if `d ≤ D`, every degree with a nonzero coefficient of the
polynomial of the first `d` columns has the weight of the prefix. -/
def weightInvariant (F T Rc κs τ k q D d : PTm n) : Fm PTm n :=
  le d D ⟶
    weightedBelow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d)
      (succ (fillingHorizon F (succ T) d)) (succ T) Rc τ k q (weightPrefix F κs τ k d)

ipra_subst weightInvariant

/-- The invariant holds at every prefix of the columns. -/
theorem invariant_holds (F Rw Rc κs q D T τ k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T) :
    Γ ⊢[PRAAx] weightInvariant F T Rc κs τ k q D d := by
  ipra_binduct d
  · ipra_enter [_hd, _he, hx]
    exact (colour_digits_congr _ _ _ _ _ (empty_filling_supported_degree _ _ (var 0) hx)).eqTrans
      ((colour_digits_zero _ _ _ _ _).eqTrans (weight_prefix_zero _ _ _ _).eqSymm)
  · ipra_step [ih] with [layout, heights]
    ipra_enter [hd, _he, hx] with [layout, heights, ih]
    exact step_at _ _ _ _ _ _ _ _ _ _ (var 0) layout heights hd (Prf.impE ih (le_of_lt hd)) hx

/-! ## The statement -/

/-- Condition (W) for the polynomial of a prefix of a coloured filling, as a bounded formula. -/
theorem filling_weighted (F Rw Rc κs q D T τ k d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] weightedBelow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d)
      (succ (fillingHorizon F (succ T) d)) (succ T) Rc τ k q (weightPrefix F κs τ k d) :=
  Prf.impE (invariant_holds F Rw Rc κs q D T τ k d layout heights) hd

/-- For a coloured filling whose heights add up to at most `T`, at the radix `succ T`: at every
degree `e` with a nonzero coefficient of the polynomial of the first `d ≤ D` columns, the digits of
`e` at the labels `pairT a k` of the rows `a < q` of the colour `τ` add up to the number of the
first `d` columns of the colour `τ` whose height exceeds `k`. -/
theorem filling_weight (F Rw Rc κs q D T τ k d e : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] le d D)
    (support : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d)
      (fillingHorizon F (succ T) d) e ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q e ≐ weightPrefix F κs τ k d :=
  weighted_at _ _ _ _ _ _ _ _ e (filling_weighted F Rw Rc κs q D T τ k d layout heights hd) support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueFilling
