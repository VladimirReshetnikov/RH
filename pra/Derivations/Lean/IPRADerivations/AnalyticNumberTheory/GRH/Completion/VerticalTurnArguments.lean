import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryPhases
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxis
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-!
# The arguments of a quadrature read in a direction `v`

Notation of `VerticalWindowFamily`: a quadrature has weight and argument programs `W`, `a` of
`(node, datum)`; its chart is `ζ ↦ Σ_{i<N} W_i·E(ζ·a_i)`. A real quadrature with the arguments
`b_i` (real numbers), followed in the direction of a Gaussian rational `v`, has the arguments
`a_i = v·b_i`. This relation is stated on the node range:

  `turnedTerms a b N x v`:  for every `i < N`,  `a_i(x) ≐ v·b_i(x)`   (`qmul v (inst2 b i x)`),

`v` an arbitrary term. The program `turnedArgument u b` (`u` a program of the datum) has the
values `u(x)·b_i(x)` and satisfies `turnedTerms (turnedArgument u b) b N x (u(x))` by definition.
Stating the relation as a hypothesis keeps the argument program of the caller free (for instance
`(−ℓ_i)·m` with `m = v·m₀`, after reassociation).

The real arguments are described by

  `axisTerms b N x`:  for every `i < N`,  `axis (b_i(x))`   (zero imaginary part),

which follows from `positiveTerms b N x`; negative real arguments are allowed.

## Results

* `turned_at`, `turned_argument_terms`: the values of `turnedArgument u b` and
  `turnedTerms (turnedArgument u b) b N x (inst1 u x)`;
* `turned_term_at`, `axis_term_at`: the instances at a node `i < N`;
* `axis_terms_of_positive`: `positiveTerms b N x` gives `axisTerms b N x`;
* `turned_imaginary`: **`imaginaryTerms a N x`** from `turnedTerms a b N x v`, `imaginary v` and
  `axisTerms b N x`: the hypothesis `imagA` of `VerticalDominationCentre.centre_domination` and
  `VerticalDominationRows.sharp_weight_rows` for a vertical direction;
  `turned_imaginary_positive`: the same from `positiveTerms b N x`;
* `turned_bounded`: `|a_i(x)| ≤ U·Rb` on the node range from `|v| ≤ U`, `|b_i(x)| ≤ Rb` (the
  hypothesis `rowsA` of the same statements, with `R = U·Rb`);
* `imag_unit_imaginary`, `imag_unit_multiple`: the directions `i` (`ChartDictionaryPhases.imagUnit`)
  and `i·r`, `r` on the real axis, are purely imaginary.

Not proved here: that the direction `v` is purely imaginary is the hypothesis `imaginary v`,
derived only for `imagUnit` and its real multiples; that the arguments `b_i` are real
(`axisTerms` or `positiveTerms`) and the relation `turnedTerms` for an argument program that is
not literally `turnedArgument u b` are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalTurnArguments

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary subst_imaginary imaginary_congr
  imaginary_axis_multiple imaginary_of_code)
open GaussianPositiveRealArithmetic (positive positiveTerms subst_positiveTerms positive_term)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open RationalGaussianEmbedding (axis subst_axis)
open ChartDictionaryPhases (imagUnit)
open VerticalDominationRows (imaginaryTerms subst_imaginaryTerms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The relation `a_i = v·b_i` on the node range -/

/-- The argument program with the values `u(x)·b_i(x)`, in the variables `(node, datum)`. -/
def turnedArgument (u : PTm 1) (b : PTm 2) : PTm 2 :=
  qmul (inst1 u (var 1)) (inst2 b (var 0) (var 1))

theorem turned_at (u : PTm 1) (b : PTm 2) (i x : PTm n) :
    inst2 (turnedArgument u b) i x = qmul (inst1 u x) (inst2 b i x) := by
  change Syn.subst ![i, x] (turnedArgument u b) = _
  simp only [turnedArgument, subst_qmul, subst_inst1, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For every `i < N`: `a_i(x) ≐ v·b_i(x)`. -/
def turnedTerms (a b : PTm 2) (N x v : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    inst2 a (var 0) (Syn.shift x) ≐ qmul (Syn.shift v) (inst2 b (var 0) (Syn.shift x)))

ipra_subst turnedTerms [Syn.subst_shift, Syn.shift_subst]

theorem turned_term_at (a b : PTm 2) (N x v i : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 a i x ≐ qmul v (inst2 b i x) := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ inst2 a i x ≐ qmul v (inst2 b i x) := by
    simpa [turnedTerms] using h.allE i
  exact .impE rule hi

/-- The program `turnedArgument u b` is `b` read in the direction `u(x)`. -/
theorem turned_argument_terms (u : PTm 1) (b : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] turnedTerms (turnedArgument u b) b N x (inst1 u x) := by
  unfold turnedTerms
  ipra_enter [_hi]
  rw [turned_at]
  exact .eqRefl _

/-! ### Real arguments on the node range -/

/-- Every argument `b_i(x)`, `i < N`, is on the real axis. -/
def axisTerms (b : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ axis (inst2 b (var 0) (Syn.shift x)))

ipra_subst axisTerms [Syn.subst_shift, Syn.shift_subst]

theorem axis_term_at (b : PTm 2) (N x i : PTm n)
    (h : Γ ⊢[PRAAx] axisTerms b N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] axis (inst2 b i x) := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ axis (inst2 b i x) := by
    simpa [axisTerms] using h.allE i
  exact .impE rule hi

/-- Nonnegative real arguments are real. -/
theorem axis_terms_of_positive (b : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] positiveTerms b N x) : Γ ⊢[PRAAx] axisTerms b N x := by
  unfold axisTerms
  ipra_enter [hi] with [h] using [subst_positiveTerms]
  exact (positive_term b _ _ (var 0) h hi).andE₁

/-! ### The turned arguments of a real quadrature in a vertical direction -/

/-- **The arguments `v·b_i` are purely imaginary** for a purely imaginary direction `v` and real
`b_i`. -/
theorem turned_imaginary (a b : PTm 2) (N x v : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) (hv : Γ ⊢[PRAAx] imaginary v)
    (hb : Γ ⊢[PRAAx] axisTerms b N x) : Γ ⊢[PRAAx] imaginaryTerms a N x := by
  unfold imaginaryTerms
  ipra_enter [hi] with [h, hv, hb] using [subst_turnedTerms, subst_axisTerms, subst_imaginary]
  exact imaginary_congr (turned_term_at a b _ _ _ (var 0) h hi).eqSymm
    (imaginary_axis_multiple _ _ hv (axis_term_at b _ _ (var 0) hb hi))

/-- The same from nonnegative real arguments `b_i`. -/
theorem turned_imaginary_positive (a b : PTm 2) (N x v : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) (hv : Γ ⊢[PRAAx] imaginary v)
    (hb : Γ ⊢[PRAAx] positiveTerms b N x) : Γ ⊢[PRAAx] imaginaryTerms a N x :=
  turned_imaginary a b N x v h hv (axis_terms_of_positive b N x hb)

/-- `|a_i(x)| ≤ U·Rb` on the node range from `|v| ≤ U` and `|b_i(x)| ≤ Rb`. -/
theorem turned_bounded (a b : PTm 2) (N x v U Rb : PTm n)
    (h : Γ ⊢[PRAAx] turnedTerms a b N x v) (hv : Γ ⊢[PRAAx] bounded v U one)
    (hb : Γ ⊢[PRAAx] summandsBounded b N x Rb one) :
    Γ ⊢[PRAAx] summandsBounded a N x (U*Rb) one := by
  unfold summandsBounded
  ipra_enter [hi] with [h, hv, hb] using [subst_turnedTerms, subst_summandsBounded, subst_bounded]
  exact bound_congr (turned_term_at a b _ _ _ (var 0) h hi).eqSymm (.eqRefl _) (one_mul one)
    (bounded_product _ _ _ one _ one (le_refl one) (le_refl one) hv
      (summand_bound_at b _ _ _ _ (var 0) hb hi))

/-! ### The vertical directions `i` and `i·r` -/

/-- The imaginary unit is purely imaginary. -/
theorem imag_unit_imaginary : Γ ⊢[PRAAx] imaginary (imagUnit : PTm n) :=
  imaginary_of_code (ZT.ofNat one) one (le_refl one)

/-- `i·r` is purely imaginary for `r` on the real axis. -/
theorem imag_unit_multiple (r : PTm n) (hr : Γ ⊢[PRAAx] axis r) :
    Γ ⊢[PRAAx] imaginary (qmul imagUnit r) :=
  imaginary_axis_multiple _ r imag_unit_imaginary hr

#print axioms turned_argument_terms
#print axioms axis_terms_of_positive
#print axioms turned_imaginary
#print axioms turned_imaginary_positive
#print axioms turned_bounded
#print axioms imag_unit_imaginary
#print axioms imag_unit_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalTurnArguments
