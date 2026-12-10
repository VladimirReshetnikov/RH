import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealClusterSign
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-!
# The dominant term of a clustered root: `re (1/q) ≥ 1/(2·re q)` in a 45° cone

For `q = x − R_k` with `re q > 0` and `|im q| ≤ re q` (the root `R_k` lies in the closed 45° cone
to the left of the point `x`; a real root to the left of a real `x` is the case `im q = 0`),

    `re (1/q) = re q/(re q² + im q²) ≥ re q/(2·re q²) = 1/(2·re q)`.

So if moreover `2·G·re q ≤ 1` for a natural number `G` (that is `x − re R_k ≤ η`, `η = 1/(2G)`),
then `re (1/q) ≥ G = 1/(2η)`. In the reference proof this is the size of the residue term on real
`x > a` near `a` (`Lib/Analytic/Landau.lean`, lines 194–199); a root with a small imaginary part,
as an approximate splitting returns for a real zero, is covered.

The three conditions are cleared inequalities of natural numbers on the two rational coordinates
`re q = fstT q`, `im q = sndT q` of the code:

* `realPositive q`: `re q > 0`;
* `inCone q`: `|im q|·den(re q) ≤ num(re q)·den(im q)`, that is `|im q| ≤ re q`;
* `realWithin q G`: `(G + G)·num(re q) ≤ den(re q)`, that is `2·G·re q ≤ 1`.

Results:

* `norm_numerator_value`: for `re q ≥ 0`, the numerator of `|q|²` at the raw denominator is
  `(num(re q)·den(im q))² + (|num(im q)|·den(re q))²`.
* `cone_reciprocal_lower`: under the three conditions, `G ≤ re (1/q)`
  (`RationalArgmin.rationalLE` against the code `natCode G` of the natural number `G`).
* `cone_of_axis`: a value on the real axis is in the cone.

Hypotheses: exactly the three conditions. Nothing about root lists or sums is proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterCone

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (axis)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (reciprocal inverseNumerator normNumerator)
open GaussianRationalL1 (rawDen rawGaussian)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianPositiveRealArithmetic (sign numerator)
open RealClusterSign (numerator_value axis_imaginary)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- `re q > 0`. -/
def realPositive (q : PTm n) : Fm PTm n :=
  lt (numeratorOf (fstT q)).neg (numeratorOf (fstT q)).pos

/-- `|im q| ≤ re q`, for `re q ≥ 0`: the closed 45° cone around the positive real axis. -/
def inCone (q : PTm n) : Fm PTm n :=
  le (zabs (numeratorOf (sndT q)) * denominatorOf (fstT q))
    (numerator (fstT q) * denominatorOf (sndT q))

/-- `2·G·re q ≤ 1`, for `re q ≥ 0`. -/
def realWithin (q G : PTm n) : Fm PTm n :=
  le ((G + G) * numerator (fstT q)) (denominatorOf (fstT q))

/-- `re q > 0` gives `re q ≥ 0`. -/
theorem sign_of_positive (q : PTm n) (h : Γ ⊢[PRAAx] realPositive q) :
    Γ ⊢[PRAAx] sign (fstT q) := le_of_lt h

/-- `re q > 0` gives a numerator at least one. -/
theorem numerator_positive (q : PTm n) (h : Γ ⊢[PRAAx] realPositive q) :
    Γ ⊢[PRAAx] le one (numerator (fstT q)) := by
  have e := natEq (eq_add_of_le (sign_of_positive q h))
  show Γ ⊢[PRAAx] le one (monus (numeratorOf (fstT q)).pos (numeratorOf (fstT q)).neg)
  ipra_le sl h with e

/-- The numerator of `|q|²` at the raw denominator, for `re q ≥ 0`. -/
theorem norm_numerator_value (q : PTm n) (h : Γ ⊢[PRAAx] sign (fstT q)) :
    𝔞 (normNumerator q) = (𝔞 (numerator (fstT q)) * 𝔞 (denominatorOf (sndT q))) ^ 2 +
      (𝔞 (zabs (numeratorOf (sndT q))) * 𝔞 (denominatorOf (fstT q))) ^ 2 := by
  have s := numerator_value (fstT q) h
  have i := zabs_sq (Γ := Γ) (numeratorOf (sndT q))
  simp only [Q.mk_mul, map_mul] at i
  simp only [normNumerator, rawGaussian, ComplexLogarithmRemainder.normSq_code, ZT.toZ_mul,
    ZT.toZ_ofNat]
  rw [s]
  linear_combination -(𝔞 (denominatorOf (fstT q))) ^ 2 * i

/-- A value on the real axis is in the cone. -/
theorem cone_of_axis (q : PTm n) (h : Γ ⊢[PRAAx] axis q) : Γ ⊢[PRAAx] inCone q :=
  le_congr ((congrMul (axis_imaginary q h) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _)
    (zero_le _)

/-- The norm numerator is positive when `re q > 0`. -/
theorem norm_positive (q : PTm n) (h : Γ ⊢[PRAAx] realPositive q) :
    Γ ⊢[PRAAx] le one (normNumerator q) := by
  have nv := norm_numerator_value q (sign_of_positive q h)
  have hX : Γ ⊢[PRAAx] le one (numerator (fstT q) * denominatorOf (sndT q)) :=
    positive_product _ _ (numerator_positive q h) (RationalArgmin.denominator_positive _)
  have big : Γ ⊢[PRAAx] le ((numerator (fstT q) * denominatorOf (sndT q)) *
      (numerator (fstT q) * denominatorOf (sndT q))) (normNumerator q) := by
    ipra_le (𝔞 (zabs (numeratorOf (sndT q))) * 𝔞 (denominatorOf (fstT q))) ^ 2 with nv
  exact le_trans (positive_product _ _ hX hX) big

/-- The cleared form of `G ≤ re (1/q)`: `G·|raw|² ≤ rawDen·re(raw)`. -/
theorem cone_cleared (q G : PTm n) (hpos : Γ ⊢[PRAAx] realPositive q)
    (cone : Γ ⊢[PRAAx] inCone q) (close : Γ ⊢[PRAAx] realWithin q G) :
    Γ ⊢[PRAAx] le (G * normNumerator q)
      (denominatorOf (fstT q) * denominatorOf (sndT q) *
        (numerator (fstT q) * denominatorOf (sndT q))) := by
  have nv := norm_numerator_value q (sign_of_positive q hpos)
  ipra_le 𝔞 (denominatorOf (sndT q)) * (𝔞 (numerator (fstT q)) * 𝔞 (denominatorOf (sndT q))) *
      sl close +
    𝔞 G * sl cone * (𝔞 (numerator (fstT q)) * 𝔞 (denominatorOf (sndT q)) +
      𝔞 (zabs (numeratorOf (sndT q))) * 𝔞 (denominatorOf (fstT q))) with 𝔞 G * nv

/-- **The dominant term in the cone.** If `re q > 0`, `|im q| ≤ re q` and `2·G·re q ≤ 1`, then
`G ≤ re (1/q)`. -/
theorem cone_reciprocal_lower (q G : PTm n) (hpos : Γ ⊢[PRAAx] realPositive q)
    (cone : Γ ⊢[PRAAx] inCone q) (close : Γ ⊢[PRAAx] realWithin q G) :
    Γ ⊢[PRAAx] rationalLE (natCode G) (fstT (reciprocal q)) := by
  have s := numerator_value (fstT q) (sign_of_positive q hpos)
  have hN := norm_positive q hpos
  have e := natEq (eq_add_of_le (cone_cleared q G hpos cone close))
  refine RationalArithmetic.order_of_representations (natCode G) (fstT (reciprocal q)) (ZT.ofNat G) _
    one (normNumerator q) (natCode_represents G)
    (GaussianRationalReciprocal.reciprocal_represents q hN).andE₁ (le_refl one) hN ?_
  refine zle_of_toZ (monus (denominatorOf (fstT q) * denominatorOf (sndT q) *
    (numerator (fstT q) * denominatorOf (sndT q))) (G * normNumerator q)) ?_
  simp only [inverseNumerator, GaussianRootAlgebra.re_scale, GaussianRationalReciprocal.re_conjugate,
    rawGaussian, rawDen, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  linear_combination -e - (𝔞 (denominatorOf (fstT q)) * 𝔞 (denominatorOf (sndT q)) *
    𝔞 (denominatorOf (sndT q))) * s

#print axioms cone_reciprocal_lower
#print axioms cone_of_axis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealClusterCone
