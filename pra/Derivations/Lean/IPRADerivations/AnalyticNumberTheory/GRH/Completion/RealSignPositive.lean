import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-!
# Two positive values do not cancel: the order step of the real sign test

The reference proof excludes a pole at a real point `a` by a sign: for real `x > a` the continued
function `Ψ(x)` is the transform `F(x)` of a positive measure, so `(x − a)·Ψ(x) ≥ 0`
(`Lib/Analytic/Landau.lean`, lines 194–199: `c_nonneg`, closed by `mul_nonneg` and `mgf_nonneg`).
The finite form of that step is an order statement about two nonnegative real values of the Gaussian
rational arithmetic (`GaussianPositiveRealArithmetic.positive`: imaginary part zero, real part
nonnegative):

* `scalar_le_add`: for nonnegative rational codes `a`, `b`: `b ≤ a + b`
  (`RationalArgmin.rationalLE`, the sum computed by `RationalArithmetic.add`).
* `positive_summand_bounded`: if `X` and `Y` are nonnegative real and `|X + Y| ≤ A/B`, then
  `|Y| ≤ A/B`. A nonnegative value cannot cancel a nonnegative term.
* `bounded_lower_absurd`: `|q| ≤ A/B` and `|q| ≥ C/D` with `A·D < C·B` derive every formula
  (`FinitePolePilotBox.bound_against_witness` with arbitrary denominators).

Hypotheses: exactly those in the signatures (`1 ≤ B`, `1 ≤ D`, and `Y` a canonical code in
`positive_summand_bounded`; `X` need not be canonical). Nothing about windows, models or roots is
proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignPositive

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianRationalHorner (canonical qadd qadd_canonical positive_product)
open GaussianRationalMetric (bounded comparison_of_cleared comparison_to_cleared
  squared_tolerance_represents)
open GaussianRationalLowerBounds (lower)
open GaussianPositiveRealArithmetic (positive natural_representation positive_add)
open GaussianPositiveAxisBound (bounded_iff_scalar_le)
open RationalArgmin (rationalLE rationalLE_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For nonnegative rational codes, `b ≤ a + b`. -/
theorem scalar_le_add (a b : PTm n) (ha : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign a)
    (hb : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign b) :
    Γ ⊢[PRAAx] rationalLE b (RationalArithmetic.add a b) :=
  comparison_of_cleared b (RationalArithmetic.add a b)
    (GaussianPositiveRealArithmetic.numerator b)
    (GaussianPositiveRealArithmetic.numerator a*denominatorOf b+
      GaussianPositiveRealArithmetic.numerator b*denominatorOf a)
    (denominatorOf b) (denominatorOf a*denominatorOf b)
    (RationalArgmin.denominator_positive b)
    (positive_product _ _ (RationalArgmin.denominator_positive a) (RationalArgmin.denominator_positive b))
    (natural_representation b hb)
    (GaussianRationalHorner.scalar_congr (.eqRefl _)
      (ZT.derive (by simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul,
        map_add, map_mul]))
      (.eqRefl _)
      (RationalRepresentations.represents_add _ _ _ _ _ _
        (natural_representation a ha) (natural_representation b hb)))
    (by ipra_le (𝔞 (GaussianPositiveRealArithmetic.numerator a) * 𝔞 (denominatorOf b) ^ 2))

/-- **A nonnegative value does not cancel a nonnegative term.** If `X`, `Y` are nonnegative real
and `|X + Y| ≤ A/B`, then `|Y| ≤ A/B`. -/
theorem positive_summand_bounded (X Y A B : PTm n) (hY : Γ ⊢[PRAAx] canonical Y)
    (pX : Γ ⊢[PRAAx] positive X) (pY : Γ ⊢[PRAAx] positive Y) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (qadd X Y) A B) : Γ ⊢[PRAAx] bounded Y A B :=
  (bounded_iff_scalar_le Y A B hY pY hB).iffMpr (RationalArgmin.transitive
    (rationalLE_congr (.eqRefl _) (RationalGaussianRealPart.real_add X Y).eqSymm
      (scalar_le_add (fstT X) (fstT Y) pX.andE₂ pY.andE₂))
    ((bounded_iff_scalar_le (qadd X Y) A B (qadd_canonical X Y)
      (positive_add X Y pX pY) hB).iffMp h))

/-- An upper bound `A/B` and a lower bound `C/D` for the norm of one value are contradictory when
`A/B < C/D`. -/
theorem bounded_lower_absurd (q A B C D : PTm n) (φ : Fm PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] bounded q A B) (hl : Γ ⊢[PRAAx] lower q C D)
    (h : Γ ⊢[PRAAx] lt (A*D) (C*B)) : Γ ⊢[PRAAx] φ := by
  have squares : Γ ⊢[PRAAx] le ((C*B)*(C*B)) ((A*D)*(A*D)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (comparison_to_cleared _ _ (C*C) (A*A) (D*D) (B*B)
        (squared_tolerance_represents (Γ := Γ) C D hD) (squared_tolerance_represents A B hB)
        (RationalArgmin.transitive hl hb))
  exact le_lt_absurd φ squares
    (by ipra_le (sl h * (𝔞 (C*B) + 𝔞 (A*D) + 1) + 2 * 𝔞 (A*D)))

#print axioms scalar_le_add
#print axioms positive_summand_bounded
#print axioms bounded_lower_absurd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignPositive
