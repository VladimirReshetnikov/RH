import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleJetChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapPrefix

/-!
# The chart of the model without partial fractions at `s = 0`: the low prefix IS the chart

## The statement

Notation of `ZeroFreeModelChart`: `zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d` is the sum of the
charts `poleChart K rb c μ d`, `poleChart κ r0 c μ d` (`ZeroFreeModelPole`) and of the truncated
product of `poleChart 1 r0 c μ d` with `polarChart 0 rb 0 r0 Ru Wu Rt Wt c μ d`.
`truncatedTable P D d` keeps the coefficients of the degrees `0, …, d` of a table of the degree `D`.
For `d ≤ D`, with no other hypothesis,

  `truncatedTable (zeroFreeChart … c μ D) D d ≐ zeroFreeChart … c μ d`      (`zero_free_chart_low`).

`UniformCapPrefix.prefixChart … D d` is the left side by definition, so
`prefixChart … D d ≐ zeroFreeChart … d` (`prefix_chart_eq`).

## Results (arbitrary terms, arbitrary context)

* `pole_chart_jet`: the charts `poleChart a r c μ d` of the degrees `d` and `K ≤ d` have the same
  jet of the order `K` (`PoleJetGerm.pole_germ_jet`, scaling and dilation);
* `truncated_product_jet`: the truncated products of the degrees `d` and `K ≤ d` have the same jet
  of the order `K` if their factors have (`FootLowerJet.product_low`);
* `sum_low`: **`truncatedTable (sumTable G₁ H₁ D) D d ≐ sumTable G₂ H₂ d` for `d ≤ D` if `G₁`, `G₂`
  and `H₁`, `H₂` have the same jets of the order `d`**, as coefficient lists;
* `zero_free_chart_jet`, **`zero_free_chart_low`**, **`prefix_chart_eq`**: as stated above.

No hypothesis on the poles, the weights, the scalars, the centre or the step is used: the identity
is one of coefficient lists, including at a centre that is a pole (where the germs are the zero
tables of `PoleJetGerm`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetZeroFree

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianPolynomialLowJetProduct (jetEqual subst_jetEqual)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qadd_congr)
open ChartDictionaryGerms (sumTable subst_sumTable)
open AnchorGermTruncation (truncatedTable)
open AnchorGermProduct (truncatedProduct)
open ModelGermPole (poleGerm pole_germ_length)
open PoleSumChart (polarChart)
open ZeroFreeModelPole (poleChart)
open ZeroFreeModelChart (zeroFreeChart)
open UniformCapPrefix (prefixChart)
open FootLowerJet (jet_entry jet_of_low scaled_jet sum_jet dilated_jet product_low sum_entry)
open PoleJetGerm (pole_germ_jet)
open PoleJetChart (polar_chart_jet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The factors -/

/-- The charts of `a/(z − r)` of the degrees `d` and `K ≤ d` have the same jet of the order
`K`. -/
theorem pole_chart_jet (a r c μ d K : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (poleChart a r c μ d) d (poleChart a r c μ K) K K :=
  dilated_jet (scaled (poleGerm r c d) a) d (scaled (poleGerm r c K) a) K μ K hK (le_refl K)
    (scaled_jet _ d _ K a K (pole_germ_length r c d) (pole_germ_length r c K) hK (le_refl K)
      (pole_germ_jet r c d K hK))

/-- The truncated products of the degrees `d` and `K ≤ d` have the same jet of the order `K` if
their factors have. -/
theorem truncated_product_jet (F₁ H₁ d F₂ H₂ K : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (hF : Γ ⊢[PRAAx] jetEqual F₁ d F₂ K K) (hH : Γ ⊢[PRAAx] jetEqual H₁ d H₂ K K) :
    Γ ⊢[PRAAx] jetEqual (truncatedProduct F₁ H₁ d d d) d (truncatedProduct F₂ H₂ K K K) K K :=
  jet_of_low _ d _ K hK (product_low F₁ H₁ d F₂ H₂ K hK hF hH)

/-! ### The truncation of a coefficientwise sum -/

/-- **The coefficientwise sum of the lower degree is the low prefix of the coefficientwise sum of
the higher degree**, as coefficient lists, when the summands have the same jets of the order
`d`. -/
theorem sum_low (G₁ H₁ D G₂ H₂ d : PTm n) (hd : Γ ⊢[PRAAx] le d D)
    (hG : Γ ⊢[PRAAx] jetEqual G₁ D G₂ d d) (hH : Γ ⊢[PRAAx] jetEqual H₁ D H₂ d d) :
    Γ ⊢[PRAAx] truncatedTable (sumTable G₁ H₁ D) D d ≐ sumTable G₂ H₂ d := by
  show Γ ⊢[PRAAx] sequence GaussianPolynomialLowPrefix.body (succ d)
      (GaussianPolynomialLowPrefix.data (sumTable G₁ H₁ D) D d) ≐
    sequence (GaussianCoefficientL1.zipBody GaussianCoefficientL1.addF) (succ d) (pairT G₂ H₂)
  refine sequence_equal _ _ _ _ _ ?_; unfold agree
  ipra_enter [hi] with [hd, hG, hH] using [GaussianPolynomialLowPrefix.subst_data, subst_sumTable,
    subst_jetEqual, subst_pairT]
  have hi' := Order.le_of_lt_succ hi
  refine (GaussianPolynomialLowPrefix.body_at _ _ _ (var 0)).eqTrans
    ((sum_entry _ _ _ _).eqTrans
      ((qadd_congr
          ((jet_entry _ _ _ _ _ _ hG hd (le_refl _) (Common.monus_le_self _ (var 0))).eqTrans
            (entry_congr (.eqRefl _) (GaussianRationalMonicReconstruction.complement _ _ hi')))
          ((jet_entry _ _ _ _ _ _ hH hd (le_refl _) (Common.monus_le_self _ (var 0))).eqTrans
            (entry_congr (.eqRefl _)
              (GaussianRationalMonicReconstruction.complement _ _ hi')))).eqTrans
        ((GaussianCoefficientL1.zip_body_at GaussianCoefficientL1.addF _ _ (var 0)).eqTrans
          (GaussianCoefficientL1.add_at _ _)).eqSymm))

/-! ### The chart of the model -/

/-- The charts of the model without partial fractions at `s = 0` of the degrees `D` and `d ≤ D`
have the same jet of the order `d`, summand by summand. -/
theorem zero_free_parts_jet (K rb κ r0 Ru Wu Rt Wt c μ D d : PTm n) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx]
      jetEqual (sumTable (poleChart K rb c μ D) (poleChart κ r0 c μ D) D) D
        (sumTable (poleChart K rb c μ d) (poleChart κ r0 c μ d) d) d d ⋏
      jetEqual
        (truncatedProduct (poleChart GaussianRationalReciprocal.qone r0 c μ D)
          (polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ D) D D D) D
        (truncatedProduct (poleChart GaussianRationalReciprocal.qone r0 c μ d)
          (polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d) d d d) d d :=
  .andI
    (sum_jet _ _ D _ _ d d hd (le_refl d) (pole_chart_jet K rb c μ D d hd)
      (pole_chart_jet κ r0 c μ D d hd))
    (truncated_product_jet _ _ D _ _ d hd (pole_chart_jet _ r0 c μ D d hd)
      (polar_chart_jet qzero rb qzero r0 Ru Wu Rt Wt c μ D d hd))

/-- **The chart of the model of the degree `d ≤ D` is the low prefix of the chart of the degree
`D`**, at the same centre and step, as coefficient lists. -/
theorem zero_free_chart_low (K rb κ r0 Ru Wu Rt Wt c μ D d : PTm n) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d ≐
      zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d :=
  let parts := zero_free_parts_jet K rb κ r0 Ru Wu Rt Wt c μ D d hd
  sum_low _ _ D _ _ d hd parts.andE₁ parts.andE₂

/-- The charts of the model of the degrees `D` and `d ≤ D` have the same jet of the order `d`. -/
theorem zero_free_chart_jet (K rb κ r0 Ru Wu Rt Wt c μ D d : PTm n) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] jetEqual (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D
      (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) d d :=
  jet_of_low _ D _ d hd (zero_free_chart_low K rb κ r0 Ru Wu Rt Wt c μ D d hd)

/-- **The prefix chart of `UniformCapPrefix` is the chart of the lower degree.** -/
theorem prefix_chart_eq (K rb κ r0 Ru Wu Rt Wt c μ D d : PTm n) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d ≐
      zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d :=
  zero_free_chart_low K rb κ r0 Ru Wu Rt Wt c μ D d hd

#print axioms pole_chart_jet
#print axioms sum_low
#print axioms zero_free_chart_low
#print axioms zero_free_chart_jet
#print axioms prefix_chart_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleJetZeroFree
