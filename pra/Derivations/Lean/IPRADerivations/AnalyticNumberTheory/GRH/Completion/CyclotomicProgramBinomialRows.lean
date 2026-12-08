import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsEulerRows

/-!
# The rational rows of `X^(k+1) − 1`

Notation as in `CyclotomicRowsConstantBridge`: a row list `E` of `L` rational rows of length one
stands for `E_0·Y^(L−1) + … + E_(L−1)`, and `rowList E L` is its Gaussian coefficient list.
`GaussianRationalPowerMinusOne.polynomial (k+1)` is the Gaussian coefficient list of `X^(k+1) − 1`
(length `k+2`, descending order).

Proved, for arbitrary terms `k`:

* `binomialRows k`: the `k+2` rational rows `1, 0, …, 0, −1`; their length, shape and
  integrality (`binomial_rows_integer`);
* `binomial_rows_match`: the coefficients of `rowList (binomialRows k) (k+2)` are those of the
  Gaussian `X^(k+1) − 1`;
* `binomial_input`: the input of the rational Horner remainder of `binomialRows k` modulo a monic
  row list `F` of `f` rows.

Nothing is assumed beyond the hypotheses on `F` in `binomial_input` (`1 ≤ f`, `length F = f`, the
row shape of `F`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramBinomialRows

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianRationalHorner (qzero qadd)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical)
open GaussianRationalMetric (qsub qnegative)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMonicReduction (singleton singleton_lookup singleton_length)
open RationalGaussianEmbedding (embed scalarZero scalarOne)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (input)
open CyclotomicRowsIntegerScalars
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsConstantBridge (rowList sameEntries)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode
  subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The rows -/

/-- The rational coefficient at place `i` of `X^(k+1) − 1` (descending order): `1` at `i = 0`,
`−1` at `i = k+1`, `0` in between. -/
def binomialValue (k i : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg i) scalarOne
    (RationalArithmetic.select (Signum.sg (monus (succ k) i)) (RationalArithmetic.negative scalarOne)
      scalarZero)

ipra_subst binomialValue [Signum.sg]

def binomialBody : PTm 2 := singleton (binomialValue (var 1) (var 0))

/-- The `k+2` rational rows of `X^(k+1) − 1`. -/
def binomialRows (k : PTm n) : PTm n := sequence binomialBody (succ (succ k)) k

ipra_subst binomialRows

theorem binomial_value_congr {k i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] binomialValue k i ≐ binomialValue k j := by
  ipra_congr (binomialValue (var 0) (var 1) : PTm 2) with [Prf.eqRefl k, h]

theorem binomial_rows_length (k : PTm n) : Γ ⊢[PRAAx] length (binomialRows k) ≐ succ (succ k) :=
  sequence_length _ _ _

theorem binomial_row_lookup (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ k))) :
    Γ ⊢[PRAAx] entry (binomialRows k) i ≐ singleton (binomialValue k i) := by
  refine (sequence_decode binomialBody hi).eqTrans ?_
  simp only [binomialBody, inst2, GaussianRationalMonicReduction.subst_singleton, subst_binomialValue,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

theorem binomial_entry (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ k))) :
    Γ ⊢[PRAAx] entry (entry (binomialRows k) i) zero ≐ binomialValue k i :=
  (entry_congr (binomial_row_lookup k i hi) (.eqRefl _)).eqTrans (singleton_lookup _)

theorem binomial_rows_shape (k : PTm n) :
    Γ ⊢[PRAAx] rowShape (binomialRows k) (succ (succ k)) zero := by
  unfold rowShape
  ipra_enter [hi]
  exact (congrFst (binomial_row_lookup _ _ hi)).eqTrans (singleton_length _)

/-! ### The three values -/

theorem value_top (k i : PTm n) (hi : Γ ⊢[PRAAx] i ≐ zero) :
    Γ ⊢[PRAAx] binomialValue k i ≐ scalarOne :=
  RationalArithmetic.select_zero _ _ _ ((Common.congrSg hi).eqTrans Signum.sg_zero)

theorem sg_positive {i : PTm n} (pos : Γ ⊢[PRAAx] lt zero i) : Γ ⊢[PRAAx] Signum.sg i ≐ one :=
  (Common.congrSg (Common.pos_of_one_le' i pos)).eqTrans (Signum.sg_succ _)

theorem value_middle (k i : PTm n) (pos : Γ ⊢[PRAAx] lt zero i) (hi : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] binomialValue k i ≐ scalarZero :=
  (RationalArithmetic.select_one _ _ _ (sg_positive pos)).eqTrans
    (RationalArithmetic.select_one _ _ _ (Totatives.sg_lt hi))

theorem value_bottom (k i : PTm n) (hi : Γ ⊢[PRAAx] le (succ k) i) :
    Γ ⊢[PRAAx] binomialValue k i ≐ RationalArithmetic.negative scalarOne :=
  (RationalArithmetic.select_one _ _ _ (sg_positive (le_trans (zero_lt_succ k) hi))).eqTrans
    (RationalArithmetic.select_zero _ _ _ (Totatives.sg_le hi))

theorem value_integer (k i : PTm n) : Γ ⊢[PRAAx] denominatorOf (binomialValue k i) ≐ one := by
  refine .orE (lt_or_le zero i) ?_ ?_
  · refine .orE (lt_or_le i (succ k)) ?_ ?_
    · exact (denominator_congr (value_middle k i Prf.hyp1 Prf.hyp0)).eqTrans integer_zero
    · exact (denominator_congr (value_bottom k i Prf.hyp0)).eqTrans (integer_negative _ integer_one)
  · exact (denominator_congr (value_top k i (le_antisymm Prf.hyp0 (zero_le i)))).eqTrans integer_one

theorem binomial_rows_integer (k : PTm n) :
    Γ ⊢[PRAAx] integerRows (binomialRows k) (succ (succ k)) zero := by
  unfold integerRows integerEntries
  ipra_enter [hr, hs]
  have s0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hs) (zero_le _)
  exact (denominator_congr ((entry_congr (binomial_row_lookup _ _ hr) s0).eqTrans
    (singleton_lookup _))).eqTrans (value_integer _ _)

/-! ### The Gaussian coefficients -/

/-- The Gaussian coefficient at place `i` of the embedded rows. -/
theorem row_list_entry (P L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (rowList P L) i ≐ embed (entry (entry P i) zero) :=
  (GaussianPolynomialMonicCompanion.values_lookup _ _ _ _ hi).eqTrans
    (CyclotomicRowsEulerRows.single_row_value _ _ _ _ hi)

theorem padded_one_before (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] entry (GaussianRationalPowerMinusOne.paddedOne (succ k)) i ≐ qzero :=
  GaussianRationalPolynomialBuffers.pad_leading _ _ _ hi

theorem padded_one_last (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ k)))
    (hk : Γ ⊢[PRAAx] le (succ k) i) :
    Γ ⊢[PRAAx] entry (GaussianRationalPowerMinusOne.paddedOne (succ k)) i ≐ qone := by
  have range : Γ ⊢[PRAAx] lt i (succ k+length (singleton (qone : PTm n))) :=
    lt_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] succ (succ k) ≐ succ k+one).eqTrans
      (congrAdd (.eqRefl _) (singleton_length _).eqSymm)) hi
  have last : Γ ⊢[PRAAx] monus i (succ k) ≐ zero := (succ_monus_succ _ _).eqSymm.eqTrans hi
  exact (GaussianRationalPolynomialBuffers.pad_lookup _ _ _ range).eqTrans
    ((GaussianRationalPolynomialBuffers.pad_coefficient_after _ _ _ hk).eqTrans
      ((entry_congr (.eqRefl _) last).eqTrans (singleton_lookup _)))

theorem qsub_back {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] qsub b d ≐ qsub a c :=
  (GaussianRationalSyntheticDivision.qsub_congr h₁ h₂).eqSymm

theorem binomial_entry_match (k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ k))) :
    Γ ⊢[PRAAx] entry (rowList (binomialRows k) (succ (succ k))) i ≐ entry (binomial (succ k)) i := by
  refine (row_list_entry _ _ _ hi).eqTrans ((RationalGaussianEmbedding.embed_congr
    (binomial_entry k i hi)).eqTrans ?_)
  refine .eqTrans ?_ (GaussianCoefficientL1.sub_lookup _ _ _ _ hi).eqSymm
  refine .orE (lt_or_le zero i) ?_ ?_
  · have mono : lt zero i :: Γ ⊢[PRAAx] entry (GaussianRationalPowerMinusOne.monomial (succ k)) i ≐ qzero :=
      (GaussianRationalPowerMinusOne.coefficient_at _ _ hi.wk).eqTrans
        (RationalArithmetic.select_one _ _ _ (sg_positive Prf.hyp0))
    refine .orE (lt_or_le i (succ k)) ?_ ?_
    · exact (RationalGaussianEmbedding.embed_congr (value_middle k i Prf.hyp1 Prf.hyp0)).eqTrans
        (RationalGaussianEmbedding.embed_zero.eqTrans
          ((GaussianRationalReconstruction.qsub_zero_right _ qzero_canonical).eqSymm.eqTrans
            (qsub_back mono.wk (padded_one_before k i Prf.hyp0))))
    · have neg : le (succ k) i :: lt zero i :: Γ ⊢[PRAAx] qnegative (embed scalarOne) ≐
          qnegative GaussianRationalReciprocal.qone := by
        ipra_congr (qnegative (var 0) : PTm 1) with [RationalGaussianEmbedding.embed_one]
      exact (RationalGaussianEmbedding.embed_congr (value_bottom k i Prf.hyp0)).eqTrans
        ((RationalGaussianEmbedding.embed_negative _).eqTrans (neg.eqTrans
          ((GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalMetric.qnegative_canonical _)).eqSymm.eqTrans
            (qsub_back mono.wk (padded_one_last k i hi.wk.wk Prf.hyp0)))))
  · have i0 : le i zero :: Γ ⊢[PRAAx] i ≐ zero := le_antisymm Prf.hyp0 (zero_le i)
    have mono : le i zero :: Γ ⊢[PRAAx] entry (GaussianRationalPowerMinusOne.monomial (succ k)) i ≐ qone :=
      (GaussianRationalPowerMinusOne.coefficient_at _ _ hi.wk).eqTrans
        (RationalArithmetic.select_zero _ _ _ ((Common.congrSg i0).eqTrans Signum.sg_zero))
    have before : le i zero :: Γ ⊢[PRAAx] lt i (succ k) :=
      lt_congr i0.eqSymm (.eqRefl _) (zero_lt_succ k)
    exact (RationalGaussianEmbedding.embed_congr (value_top k i i0)).eqTrans
      (RationalGaussianEmbedding.embed_one.eqTrans
        ((GaussianRationalReconstruction.qsub_zero_right _ qone_canonical).eqSymm.eqTrans
          (qsub_back mono (padded_one_before k i before))))

/-- **The rows of `X^(k+1) − 1`.** Their Gaussian coefficients are those of
`GaussianRationalPowerMinusOne.polynomial (k+1)`. -/
theorem binomial_rows_match (k : PTm n) :
    Γ ⊢[PRAAx] sameEntries (rowList (binomialRows k) (succ (succ k))) (binomial (succ k))
      (succ (succ k)) := by
  unfold sameEntries
  ipra_enter [hi]
  exact binomial_entry_match _ _ hi

/-- The input of the rational Horner remainder of `X^(k+1) − 1` modulo `F`. -/
theorem binomial_input (F f k : PTm n) (hf : Γ ⊢[PRAAx] le one f) (len : Γ ⊢[PRAAx] length F ≐ f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) : Γ ⊢[PRAAx] input F (binomialRows k) f zero zero (succ k) :=
  .andI hf (.andI len (.andI fRows (.andI (binomial_rows_length k) (binomial_rows_shape k))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramBinomialRows
