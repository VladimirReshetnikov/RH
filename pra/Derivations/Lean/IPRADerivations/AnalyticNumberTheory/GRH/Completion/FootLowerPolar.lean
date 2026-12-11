import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinHalf
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootLowerJet

/-!
# The low prefix of the chart of the pole sum, reduced to the pole germs

`FootLowerJet.foot_product_low` and its consumers (`FootLowerModel`, `FootLowerStart`) take one
hypothesis `lowG`: for `Kd ≤ d`,

  `truncatedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) d Kd ≐ polarChart K rb q0 r0 Ru Wu Rt Wt c μ Kd`.

`polarChart` is the dilation by `μ` of `PoleSumChart.polarGerm`, the coefficientwise sum of the two
germs of weighted pole sums (`PoleSumGerm.poleSumGerm`) and of two scaled pole germs
(`ModelGermPole.poleGerm`). `jetEqual P N Q M H` (`Analysis.GaussianPolynomialLowJetProduct`): the
tables `P`, `Q` of the degrees `N`, `M` have the same coefficients of the exponents `0, …, H`.

## Results (arbitrary terms, arbitrary context)

* `dilated_low`: **`truncatedTable (dilated P d t) d K ≐ dilated Q K t` for `K ≤ d` if `P` (of the
  degree `d`) and `Q` (of the degree `K`) have the same jet of the order `K`**
  (`FootJoinHalf.truncated_dilated` and an entrywise comparison);
* `polar_germ_jet`: the germs `polarGerm … c d` and `polarGerm … c Kd` have the same jet of the
  order `Kd ≤ d` if the four constituents have;
* `polar_chart_low`: **`lowG` from the four jets** `jt`, `ju` (the germs of the two weighted pole
  sums in the degrees `d` and `Kd`) and `jb`, `j0` (the pole germs at `rb` and at `r0` in the
  degrees `d` and `Kd`).

## Not proved here

The four jets. `poleGerm r c d` is `GaussianModelReciprocal.reciprocalTable (poleFactor r c) 1 d u`
with `u = reciprocal (c − r)`: the table of `u·Σ_{m ≤ d} X^m`, `X = 1 − ((c − r) + w)·u`, built by
the recursion `GaussianModelGeometric.stage` (each stage adds a `powerPrefix` whose cap is `d`).
Read from these definitions only (not proved, not compiled): for `c ≠ r` the constant coefficient
`1 − (c − r)·u` of `X` is zero, so the coefficient of `w^e` in `Σ_{m ≤ d} X^m` is that of
`Σ_{m ≤ e} X^m` for every `d ≥ e`; for `c = r` the constant coefficient of the sum is `d + 1`, and
the jet survives only because `reciprocal 0` has numerator zero, so that the scaled table is zero.
A proof of `jb`, `j0` and of the row jets behind `jt`, `ju` needs an induction along
`GaussianModelGeometric.stage` and along `tableSum`, with the canonical forms of the entries, that
the tree does not have; whether `powerPrefix … d …` is itself independent of the cap `d` on the low
exponents was not examined.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerPolar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianPolynomialLowJetProduct (jetEqual subst_jetEqual)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalPolynomialDilation (dilated)
open GaussianRationalSyntheticDivision (qmul_congr)
open ChartDictionaryGerms (sumTable)
open AnchorGermTruncation (truncatedTable subst_truncatedTable)
open ModelGermPole (poleGerm pole_germ_length)
open PoleSumGerm (poleSumGerm)
open PoleSumChart (polarGerm polarChart)
open FootJoinHalf (truncated_dilated)
open FootLowerJet (jet_entry sum_jet scaled_jet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The dilated table of the lower degree is the low prefix of the dilated table of the higher
degree**, as coefficient lists, when the two tables have the same jet of the order `K`. -/
theorem dilated_low (P d Q K t : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (h : Γ ⊢[PRAAx] jetEqual P d Q K K) :
    Γ ⊢[PRAAx] truncatedTable (dilated P d t) d K ≐ dilated Q K t := by
  refine (truncated_dilated P d K t hK).eqTrans ?_
  show Γ ⊢[PRAAx] sequence GaussianRationalPolynomialDilation.body (succ K)
      (GaussianRationalPolynomialDilation.data (truncatedTable P d K) K t) ≐
    sequence GaussianRationalPolynomialDilation.body (succ K)
      (GaussianRationalPolynomialDilation.data Q K t)
  refine sequence_equal _ _ _ _ _ ?_; unfold agree
  ipra_enter [hi] with [hK, h] using [GaussianRationalPolynomialDilation.subst_data,
    subst_truncatedTable, subst_jetEqual]
  have hi' := Order.le_of_lt_succ hi
  refine (GaussianRationalPolynomialDilation.body_at _ _ _ (var 0)).eqTrans
    (.eqTrans ?_ (GaussianRationalPolynomialDilation.body_at _ _ _ (var 0)).eqSymm)
  exact qmul_congr
    ((GaussianPolynomialLowPrefix.polynomial_lookup _ _ _ (var 0) hi').eqTrans
      ((jet_entry _ _ _ _ _ _ h hK (le_refl _) (Common.monus_le_self _ (var 0))).eqTrans
        (entry_congr (.eqRefl _) (GaussianRationalMonicReconstruction.complement _ _ hi'))))
    (.eqRefl _)

/-- The germs of the pole-sum model of the degrees `d` and `Kd ≤ d` at the same centre have the
same jet of the order `Kd` if their four constituents have. -/
theorem polar_germ_jet (K rb q0 r0 Ru Wu Rt Wt c d Kd : PTm n) (hK : Γ ⊢[PRAAx] le Kd d)
    (jt : Γ ⊢[PRAAx] jetEqual (poleSumGerm Rt Wt (length Rt) c d) d
      (poleSumGerm Rt Wt (length Rt) c Kd) Kd Kd)
    (ju : Γ ⊢[PRAAx] jetEqual (poleSumGerm Ru Wu (length Ru) c d) d
      (poleSumGerm Ru Wu (length Ru) c Kd) Kd Kd)
    (jb : Γ ⊢[PRAAx] jetEqual (poleGerm rb c d) d (poleGerm rb c Kd) Kd Kd)
    (j0 : Γ ⊢[PRAAx] jetEqual (poleGerm r0 c d) d (poleGerm r0 c Kd) Kd Kd) :
    Γ ⊢[PRAAx] jetEqual (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) d
      (polarGerm K rb q0 r0 Ru Wu Rt Wt c Kd) Kd Kd :=
  sum_jet _ _ d _ _ Kd Kd hK (le_refl Kd)
    (sum_jet _ _ d _ _ Kd Kd hK (le_refl Kd)
      (sum_jet _ _ d _ _ Kd Kd hK (le_refl Kd) jt ju)
      (scaled_jet _ d _ Kd K Kd (pole_germ_length rb c d) (pole_germ_length rb c Kd) hK
        (le_refl Kd) jb))
    (scaled_jet _ d _ Kd q0 Kd (pole_germ_length r0 c d) (pole_germ_length r0 c Kd) hK
      (le_refl Kd) j0)

/-- **The hypothesis `lowG` of `FootLowerJet.foot_product_low` from the jets of the pole germs**:
the chart of the pole sum of the degree `Kd ≤ d` is the low prefix of the chart of the degree
`d`, at the same centre `c` and step `μ`. -/
theorem polar_chart_low (K rb q0 r0 Ru Wu Rt Wt c μ d Kd : PTm n) (hK : Γ ⊢[PRAAx] le Kd d)
    (jt : Γ ⊢[PRAAx] jetEqual (poleSumGerm Rt Wt (length Rt) c d) d
      (poleSumGerm Rt Wt (length Rt) c Kd) Kd Kd)
    (ju : Γ ⊢[PRAAx] jetEqual (poleSumGerm Ru Wu (length Ru) c d) d
      (poleSumGerm Ru Wu (length Ru) c Kd) Kd Kd)
    (jb : Γ ⊢[PRAAx] jetEqual (poleGerm rb c d) d (poleGerm rb c Kd) Kd Kd)
    (j0 : Γ ⊢[PRAAx] jetEqual (poleGerm r0 c d) d (poleGerm r0 c Kd) Kd Kd) :
    Γ ⊢[PRAAx] truncatedTable (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) d Kd ≐
      polarChart K rb q0 r0 Ru Wu Rt Wt c μ Kd :=
  dilated_low _ d _ Kd μ hK (polar_germ_jet K rb q0 r0 Ru Wu Rt Wt c d Kd hK jt ju jb j0)

#print axioms dilated_low
#print axioms polar_germ_jet
#print axioms polar_chart_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerPolar
