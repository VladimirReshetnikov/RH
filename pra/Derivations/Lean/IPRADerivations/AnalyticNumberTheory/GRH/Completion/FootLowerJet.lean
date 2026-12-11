import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinStart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootJoinTruncation
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialLowJetProduct

/-!
# The model at the foot in a lower degree IS the low prefix of the model in the higher degree

## The statement

Notation of `FootJoinStart`: `footProduct … d x` is the truncated product `T_d(Φ_d·H_d)` of the
headed table `Φ_d = G_d − Hp_d + Hm_d` (`G_d` the chart of the pole sum, `Hp_d`, `Hm_d` the two
halves of the head, quadrature polynomials) and of the scaled anchor germ `H_d`, all of the degree
`d`. `truncatedTable P D K` keeps the coefficients of the degrees `0, …, K` of a table of the
degree `D` (`AnchorGermTruncation`).

`jetEqual P N Q M H` (`Analysis.GaussianPolynomialLowJetProduct`) says that the tables `P` (of the
degree `N`) and `Q` (of the degree `M`) have the same coefficients of the exponents `0, …, H`.
`GaussianPolynomialLowJetProduct.product_jet` transports it through the exact product.

## Results (arbitrary terms, arbitrary context)

* `jet_entry`: the two entries read by a jet; `truncated_jet`: a truncation has the jet of its
  table; `jet_of_low`: `truncatedTable P d K ≐ Q` gives `jetEqual P d Q K K`;
* `truncated_of_jet`: **equal jets of the order `K` give equal truncations to the degree `K`**, as
  coefficient lists;
* `scaled_jet`, `sum_jet`, `headed_jet`, `dilated_jet`: a jet passes to the table scaled by a
  constant, to the coefficientwise sum, to the headed table `G − Hp + Hm` and to the dilated table;
* `buffer_jet`: the quadrature polynomials of the degrees `d` and `K ≤ d` have the same jet of the
  order `K` (`FootJoinTruncation.truncated_buffer`);
* `exp_jet`, `anchor_jet`, `anchor_scaled_jet`: the same for the exponential table, the anchor germ
  and the scaled anchor germ (the entries are `1/j!` and `κ^j/j!`, with no dependence on the
  degree);
* `product_low`: **`truncatedTable (truncatedProduct F₁ H₁ d d d) d K ≐ truncatedProduct F₂ H₂ K K K`
  for `K ≤ d` if `F₁`, `F₂` and `H₁`, `H₂` have the same jets of the order `K`**;
* `foot_product_low`: **`truncatedTable (footProduct … d x) d Kd ≐ footProduct … Kd x` for
  `Kd ≤ d`**, from the one hypothesis `lowG` below.

## What remains a hypothesis

`lowG`: the chart of the pole sum of the degree `Kd` is the low prefix of the chart of the degree
`d`, at the same centre and step,

  `truncatedTable (polarChart … c μ d) d Kd ≐ polarChart … c μ Kd`.

It is NOT proved here. `polarChart` is the dilation of `PoleSumChart.polarGerm`, a coefficientwise
sum of `PoleSumGerm.poleSumGerm` (a `tableSum` of scaled pole germs) and of scaled
`ModelGermPole.poleGerm` (a `reciprocalTable`); the tree has no statement that the entries of
`reciprocalTable … d …` of the exponents `≤ Kd` do not depend on `d`.
`FootLowerPolar.polar_chart_low` reduces `lowG` to the jets of the four pole germs. Everything else
in `foot_product_low` is proved: the only hypothesis that mentions the higher degree `d` besides
`lowG` is the lower bound `Kd ≤ d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianPolynomialLowJetProduct (jetEqual subst_jetEqual jet_at product_jet)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_lookup)
open GaussianRationalPolynomialDilation (dilated subst_dilated dilated_lookup)
open GaussianRationalPolynomialExponential (inverseFactorial)
open GaussianRationalReciprocal (powerF)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open SignedGammaWindowSelection.Grid (scalarAt)
open ChartDictionaryGerms (sumTable subst_sumTable sum_coefficient productTable)
open AnchorGermTable (expTable subst_expTable exp_coefficient anchorGerm anchor_length)
open AnchorGermTruncation (truncatedTable subst_truncatedTable)
open AnchorGermProduct (truncatedProduct)
open PoleSumChart (polarChart)
open HeadGermFactor (headedTable)
open FootJoinRestage (restage)
open FootJoinStart (footProduct)
open FootJoinTruncation (truncated_buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Jets and truncations -/

/-- The entries of the exponent `e ≤ H` of two tables with the same jet of the order `H`. -/
theorem jet_entry (P N Q M H e : PTm n) (h : Γ ⊢[PRAAx] jetEqual P N Q M H)
    (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M) (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] entry P (monus N e) ≐ entry Q (monus M e) :=
  (exponent_inside P N e (le_trans he hN)).eqSymm.eqTrans
    ((jet_at P N Q M H e h he).eqTrans (exponent_inside Q M e (le_trans he hM)))

/-- The truncation to the degree `d` has the jet of every order `H ≤ d` of its table. -/
theorem truncated_jet (P D d H : PTm n) (hH : Γ ⊢[PRAAx] le H d) (hd : Γ ⊢[PRAAx] le d D) :
    Γ ⊢[PRAAx] jetEqual (truncatedTable P D d) d P D H := by
  unfold jetEqual
  ipra_enter [he0] with [hH, hd] using [subst_truncatedTable]
  have he := le_trans (Order.le_of_lt_succ he0) hH
  exact (exponent_inside _ _ _ he).eqTrans
    ((GaussianPolynomialLowPrefix.original_reader _ _ _ _ he).eqTrans
      (exponent_inside _ _ _ (le_trans he hd)).eqSymm)

/-- A table that is the truncation of `P` to the degree `K ≤ d` has the jet of the order `K` of
`P`. -/
theorem jet_of_low (P d Q K : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (low : Γ ⊢[PRAAx] truncatedTable P d K ≐ Q) : Γ ⊢[PRAAx] jetEqual P d Q K K := by
  unfold jetEqual
  ipra_enter [he0] with [hK, low] using [subst_truncatedTable]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he hK)).eqTrans
    (((GaussianPolynomialLowPrefix.original_reader _ _ _ _ he).eqSymm.eqTrans
      (entry_congr low (.eqRefl _))).eqTrans (exponent_inside _ _ _ he).eqSymm)

/-- **Equal jets of the order `K` give equal truncations to the degree `K`**, as coefficient
lists. -/
theorem truncated_of_jet (P N Q M K : PTm n) (hN : Γ ⊢[PRAAx] le K N) (hM : Γ ⊢[PRAAx] le K M)
    (h : Γ ⊢[PRAAx] jetEqual P N Q M K) :
    Γ ⊢[PRAAx] truncatedTable P N K ≐ truncatedTable Q M K := by
  show Γ ⊢[PRAAx] sequence GaussianPolynomialLowPrefix.body (succ K)
      (GaussianPolynomialLowPrefix.data P N K) ≐
    sequence GaussianPolynomialLowPrefix.body (succ K) (GaussianPolynomialLowPrefix.data Q M K)
  refine sequence_equal _ _ _ _ _ ?_; unfold agree
  ipra_enter [_hi] with [hN, hM, h] using [GaussianPolynomialLowPrefix.subst_data, subst_jetEqual]
  exact (GaussianPolynomialLowPrefix.body_at _ _ _ (var 0)).eqTrans
    ((jet_entry _ _ _ _ _ _ h hN hM (Common.monus_le_self _ (var 0))).eqTrans
      (GaussianPolynomialLowPrefix.body_at _ _ _ (var 0)).eqSymm)

/-! ### Jets of the factors -/

/-- A jet passes to the tables scaled by the same constant. -/
theorem scaled_jet (P N Q M s H : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ M) (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (h : Γ ⊢[PRAAx] jetEqual P N Q M H) :
    Γ ⊢[PRAAx] jetEqual (scaled P s) N (scaled Q s) M H := by
  unfold jetEqual
  ipra_enter [he0] with [hP, hQ, hN, hM, h] using [subst_scaled, subst_length, subst_jetEqual]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he hN)).eqTrans
    (((scaled_lookup _ _ _
        (lt_congr (.eqRefl _) hP.eqSymm (Common.lt_succ_of_le (Common.monus_le_self _ (var 0))))).eqTrans
      ((qmul_congr (.eqRefl _) (jet_entry _ _ _ _ _ _ h hN hM he)).eqTrans
        (scaled_lookup _ _ _
          (lt_congr (.eqRefl _) hQ.eqSymm
            (Common.lt_succ_of_le (Common.monus_le_self _ (var 0))))).eqSymm)).eqTrans
      (exponent_inside _ _ _ (le_trans he hM)).eqSymm)

/-- The entry of the exponent `e` of a coefficientwise sum. -/
theorem sum_entry (G H d e : PTm n) :
    Γ ⊢[PRAAx] entry (sumTable G H d) (monus d e) ≐
      qadd (entry G (monus d e)) (entry H (monus d e)) :=
  sum_coefficient G H d e

/-- A jet passes to the coefficientwise sums. -/
theorem sum_jet (G₁ H₁ d₁ G₂ H₂ d₂ K : PTm n) (h₁ : Γ ⊢[PRAAx] le K d₁)
    (h₂ : Γ ⊢[PRAAx] le K d₂) (hG : Γ ⊢[PRAAx] jetEqual G₁ d₁ G₂ d₂ K)
    (hH : Γ ⊢[PRAAx] jetEqual H₁ d₁ H₂ d₂ K) :
    Γ ⊢[PRAAx] jetEqual (sumTable G₁ H₁ d₁) d₁ (sumTable G₂ H₂ d₂) d₂ K := by
  unfold jetEqual
  ipra_enter [he0] with [h₁, h₂, hG, hH] using [subst_sumTable, subst_jetEqual]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he h₁)).eqTrans
    (((sum_entry _ _ _ (var 0)).eqTrans
      ((qadd_congr (jet_entry _ _ _ _ _ _ hG h₁ h₂ he) (jet_entry _ _ _ _ _ _ hH h₁ h₂ he)).eqTrans
        (sum_entry _ _ _ (var 0)).eqSymm)).eqTrans
      (exponent_inside _ _ _ (le_trans he h₂)).eqSymm)

/-- **A jet passes to the headed tables `G − Hp + Hm`.** -/
theorem headed_jet (G₁ P₁ M₁ d₁ G₂ P₂ M₂ d₂ K : PTm n)
    (hP₁ : Γ ⊢[PRAAx] length P₁ ≐ succ d₁) (hP₂ : Γ ⊢[PRAAx] length P₂ ≐ succ d₂)
    (h₁ : Γ ⊢[PRAAx] le K d₁) (h₂ : Γ ⊢[PRAAx] le K d₂)
    (hG : Γ ⊢[PRAAx] jetEqual G₁ d₁ G₂ d₂ K) (hP : Γ ⊢[PRAAx] jetEqual P₁ d₁ P₂ d₂ K)
    (hM : Γ ⊢[PRAAx] jetEqual M₁ d₁ M₂ d₂ K) :
    Γ ⊢[PRAAx] jetEqual (headedTable G₁ P₁ M₁ d₁) d₁ (headedTable G₂ P₂ M₂ d₂) d₂ K :=
  sum_jet G₁ _ d₁ G₂ _ d₂ K h₁ h₂ hG
    (sum_jet M₁ _ d₁ M₂ _ d₂ K h₁ h₂ hM
      (scaled_jet P₁ d₁ P₂ d₂ (qnegative qone) K hP₁ hP₂ h₁ h₂ hP))

/-- A jet passes to the tables dilated by the same factor. -/
theorem dilated_jet (P N Q M t H : PTm n) (hN : Γ ⊢[PRAAx] le H N) (hM : Γ ⊢[PRAAx] le H M)
    (h : Γ ⊢[PRAAx] jetEqual P N Q M H) :
    Γ ⊢[PRAAx] jetEqual (dilated P N t) N (dilated Q M t) M H := by
  unfold jetEqual
  ipra_enter [he0] with [hN, hM, h] using [subst_dilated, subst_jetEqual]
  have he := Order.le_of_lt_succ he0
  have eN := le_trans he hN
  have eM := le_trans he hM
  exact (exponent_inside _ _ _ eN).eqTrans
    (((dilated_lookup _ _ _ _ (Common.monus_le_self _ (var 0))).eqTrans
      ((qmul_congr (jet_entry _ _ _ _ _ _ h hN hM he)
        ((congrAp2 powerF (GaussianRationalMonicReconstruction.complement _ _ eN) (.eqRefl _)).eqTrans
          (congrAp2 powerF (GaussianRationalMonicReconstruction.complement _ _ eM)
            (.eqRefl _)).eqSymm)).eqTrans
        (dilated_lookup _ _ _ _ (Common.monus_le_self _ (var 0))).eqSymm)).eqTrans
      (exponent_inside _ _ _ eM).eqSymm)

/-- The quadrature polynomials of the degrees `d` and `K ≤ d` have the same jet of the order
`K`. -/
theorem buffer_jet (w a : PTm 2) (d K N x : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (buffer w a d N x) d (buffer w a K N x) K K :=
  jet_of_low _ d _ K hK (truncated_buffer w a d K N x hK)

/-- The entry of the exponent `e ≤ K` of the exponential table is `1/e!`. -/
theorem exp_exponent (K e : PTm n) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] entry (expTable K) (monus K e) ≐ inverseFactorial e :=
  exp_coefficient K e he

/-- The exponential tables of the degrees `d` and `K ≤ d` have the same jet of the order `K`. -/
theorem exp_jet (d K : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (expTable d) d (expTable K) K K := by
  unfold jetEqual
  ipra_enter [he0] with [hK] using [subst_expTable]
  have he := Order.le_of_lt_succ he0
  exact (exponent_inside _ _ _ (le_trans he hK)).eqTrans
    (((exp_exponent _ _ (le_trans he hK)).eqTrans (exp_exponent _ _ he).eqSymm).eqTrans
      (exponent_inside _ _ _ he).eqSymm)

/-- The anchor germs of the degrees `d` and `K ≤ d` have the same jet of the order `K`. -/
theorem anchor_jet (κ d K : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (anchorGerm κ d) d (anchorGerm κ K) K K :=
  dilated_jet (expTable d) d (expTable K) K κ K hK (le_refl K) (exp_jet d K hK)

/-- The scaled anchor germs of the degrees `d` and `K ≤ d` have the same jet of the order `K`. -/
theorem anchor_scaled_jet (κ lam d K : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] jetEqual (scaled (anchorGerm κ d) lam) d (scaled (anchorGerm κ K) lam) K K :=
  scaled_jet _ d _ K lam K (anchor_length κ d) (anchor_length κ K) hK (le_refl K)
    (anchor_jet κ d K hK)

/-! ### The truncated product -/

/-- **The truncated product of the degree `K` is the low prefix of the truncated product of the
degree `d ≥ K`**, as coefficient lists, when the factors have the same jets of the order `K`. -/
theorem product_low (F₁ H₁ d F₂ H₂ K : PTm n) (hK : Γ ⊢[PRAAx] le K d)
    (hF : Γ ⊢[PRAAx] jetEqual F₁ d F₂ K K) (hH : Γ ⊢[PRAAx] jetEqual H₁ d H₂ K K) :
    Γ ⊢[PRAAx] truncatedTable (truncatedProduct F₁ H₁ d d d) d K ≐ truncatedProduct F₂ H₂ K K K :=
  let hdd : Γ ⊢[PRAAx] le d (d+d) := le_add_right d d
  let hKdd : Γ ⊢[PRAAx] le K (d+d) := le_trans hK hdd
  (truncated_of_jet (truncatedProduct F₁ H₁ d d d) d (productTable F₁ H₁ d d) (d+d) K hK hKdd
      (truncated_jet (productTable F₁ H₁ d d) (d+d) d K hK hdd)).eqTrans
    (truncated_of_jet (productTable F₁ H₁ d d) (d+d) (productTable F₂ H₂ K K) (K+K) K hKdd
      (le_add_right K K) (product_jet F₁ d H₁ d F₂ K H₂ K K hF hH hK hK (le_refl K) (le_refl K)))

/-! ### The model at the foot -/

/-- **The model at the foot of the degree `Kd ≤ d` is the low prefix of the model of the degree
`d`**, as coefficient lists, if the chart of the pole sum of the degree `Kd` is the low prefix of
the chart of the degree `d` (`lowG`). -/
theorem foot_product_low (K rb q0 r0 Ru Wu Rt Wt μr κr : PTm 1) (ctrr : PTm 2) (lamr : PTm 3)
    (wp bp wm bm : PTm 2) (Nh T P : PTm 1) (d Kd x : PTm n)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (lowG : Γ ⊢[PRAAx] truncatedTable
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) d) d Kd ≐
      polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctrr (scalarAt T x) x) (inst1 μr x) Kd) :
    Γ ⊢[PRAAx] truncatedTable
        (footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P d x) d Kd ≐
      footProduct K rb q0 r0 Ru Wu Rt Wt μr κr ctrr lamr wp bp wm bm Nh T P Kd x :=
  product_low _ _ d _ _ Kd hK
    (headed_jet _ _ _ d _ _ _ Kd Kd (buffer_length _ _ _ _ _) (buffer_length _ _ _ _ _) hK
      (le_refl Kd) (jet_of_low _ d _ Kd hK lowG)
      (buffer_jet (restage T wp) (restage T bp) d Kd (inst1 Nh x) x hK)
      (buffer_jet (restage T wm) (restage T bm) d Kd (inst1 Nh x) x hK))
    (anchor_scaled_jet (inst1 κr x) (inst3 lamr (scalarAt T x) (scalarAt P x) x) d Kd hK)

#print axioms truncated_of_jet
#print axioms headed_jet
#print axioms anchor_scaled_jet
#print axioms product_low
#print axioms foot_product_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootLowerJet
