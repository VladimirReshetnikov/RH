import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramBinomialRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramQuotientUniqueness

/-!
# The integer cofactor of a monic integer divisor of `X^(k+1) − 1`

Notation as in `CyclotomicRowsConstantBridge`: `F` is a list of `f` rational rows of length one,
standing for `Φ = Y^f + F_0·Y^(f−1) + … + F_(f−1)`, and `Φ = monicList F f` its Gaussian coefficient
list. `GaussianPowerFactorMonicQuotient.cofactor Φ f k` is the Gaussian quotient of the monic
division of `X^(k+1) − 1` by `Φ`, a list of `k+3` coefficients (one harmless leading zero).

The rational Horner remainder of the rows `binomialRows k` of `X^(k+1) − 1` modulo `F`
(`RationalPolynomialMonicHornerReductionGaussianEmbedding.stage`) keeps, after `j` steps, a
remainder `R_j` of `f` rows; its top row `R_j[0]` is the `j`-th quotient digit. This module
collects these digits into rows:

* `cofactorProgram F f k`: the `k+3` rational rows `0, R_0[0], R_1[0], …, R_(k+1)[0]`;
  `program_length`, `program_shape`;
* `program_integer`: when `F` is a list of integer rows, so is `cofactorProgram F f k` (the fold
  of integer rows modulo a monic integer row list stays integral,
  `CyclotomicRowsRemainderInteger.stage_integer`);
* `program_match`: the Gaussian coefficients of `cofactorProgram F f k` are those of
  `cofactor Φ f k`. Both quotients decompose `X^(k+1) − 1` modulo `Φ`
  (`CyclotomicRowsEulerRows.remainder_point`); the quotient coefficients of two decompositions by
  a monic polynomial agree (`CyclotomicProgramQuotientUniqueness.quotient_entry_unique`).

Hypotheses: `1 ≤ f`, `length F = f`, the row shape of `F`, and (for `program_integer`) the
integrality of the rows of `F`. No divisibility is assumed: the program is the quotient of the
division whatever the remainder.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramCofactor

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianRationalHorner (qzero qadd qmul evaluate hornerF canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr canonicalCoefficients)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMonicHornerReduction (width)
open GaussianRationalMonicReduction (singleton singleton_lookup singleton_length reducedRemainder)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length)
open GaussianRationalPolynomialBuffers (leftPad)
open RationalGaussianEmbedding (embed scalarZero)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (remainder)
open CyclotomicRowsIntegerScalars
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at)
open CyclotomicRowsRemainderInteger (stage_integer)
open CyclotomicRowsProductDecomposition (remainderQuotient remainder_quotient_length)
open CyclotomicRowsConstantBridge (monicList rowList sameEntries monic_list_length monic_list_lead
  row_list_length)
open CyclotomicProgramBinomialRows (binomialRows binomial_rows_shape binomial_rows_integer
  binomial_rows_match binomial_input row_list_entry)
open CyclotomicProgramQuotientUniqueness (quotient_entry_unique)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode
  subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The program -/

/-- The top coefficient of the `j`-th remainder of the rational Horner fold of `X^(k+1) − 1`
modulo `F`. -/
def topCoefficient (F f k j : PTm n) : PTm n :=
  entry (entry (RationalPolynomialMonicHornerReductionGaussianEmbedding.stage F (binomialRows k) f
    zero zero j) zero) zero

/-- The coefficient at place `i` of the cofactor: `0` at `i = 0`, the digit `j` at `i = j+1`. -/
def cofactorValue (F f k i : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg i) scalarZero (topCoefficient F f k (pred i))

ipra_subst topCoefficient
ipra_subst cofactorValue [Signum.sg]

def cofactorBody : PTm 2 :=
  singleton (cofactorValue (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

/-- **The rational cofactor program.** The `k+3` rows of the quotient of the monic division of
`X^(k+1) − 1` by the rows `F`. -/
def cofactorProgram (F f k : PTm n) : PTm n :=
  sequence cofactorBody (succ (succ (succ k))) (pairT F (pairT f k))

ipra_subst cofactorProgram

theorem top_congr {F f k i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] topCoefficient F f k i ≐ topCoefficient F f k j := by
  ipra_congr (topCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [Prf.eqRefl F, Prf.eqRefl f, Prf.eqRefl k, h]

theorem value_congr {F f k i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cofactorValue F f k i ≐ cofactorValue F f k j := by
  ipra_congr (cofactorValue (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [Prf.eqRefl F, Prf.eqRefl f, Prf.eqRefl k, h]

theorem value_zero (F f k : PTm n) : Γ ⊢[PRAAx] cofactorValue F f k zero ≐ scalarZero :=
  RationalArithmetic.select_zero _ _ _ Signum.sg_zero

theorem value_succ (F f k j : PTm n) :
    Γ ⊢[PRAAx] cofactorValue F f k (succ j) ≐ topCoefficient F f k j :=
  (RationalArithmetic.select_one _ _ _ (Signum.sg_succ j)).eqTrans (top_congr (pred_succ j))

theorem program_row_lookup (F f k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] entry (cofactorProgram F f k) i ≐ singleton (cofactorValue F f k i) := by
  refine (sequence_decode cofactorBody hi).eqTrans ?_
  simp only [cofactorBody, inst2, GaussianRationalMonicReduction.subst_singleton, subst_cofactorValue,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (singleton (cofactorValue (var 0) (var 1) (var 2) (var 3)) : PTm 4)
    with [fst_pair F (pairT f k), (congrFst (snd_pair F (pairT f k))).eqTrans (fst_pair f k),
      (congrSnd (snd_pair F (pairT f k))).eqTrans (snd_pair f k), Prf.eqRefl i]

theorem program_entry (F f k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] entry (entry (cofactorProgram F f k) i) zero ≐ cofactorValue F f k i :=
  (entry_congr (program_row_lookup F f k i hi) (.eqRefl _)).eqTrans (singleton_lookup _)

theorem program_length (F f k : PTm n) :
    Γ ⊢[PRAAx] length (cofactorProgram F f k) ≐ succ (succ (succ k)) :=
  sequence_length _ _ _

theorem program_shape (F f k : PTm n) :
    Γ ⊢[PRAAx] rowShape (cofactorProgram F f k) (succ (succ (succ k))) zero := by
  unfold rowShape
  ipra_enter [hi]
  exact (congrFst (program_row_lookup _ _ _ _ hi)).eqTrans (singleton_length _)

/-! ### Integrality -/

theorem top_integer (F f k j : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) (iF : Γ ⊢[PRAAx] integerRows F f zero)
    (hj : Γ ⊢[PRAAx] le j (succ (succ k))) :
    Γ ⊢[PRAAx] denominatorOf (topCoefficient F f k j) ≐ one :=
  integer_entry_at _ _ _ (integer_row_at _ _ _ _ (stage_integer F (binomialRows k) f zero zero
    (succ (succ k)) j hf fRows (binomial_rows_shape k) iF (binomial_rows_integer k) hj) hf)
    (zero_lt_succ _)

theorem value_integer (F f k i : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) (iF : Γ ⊢[PRAAx] integerRows F f zero)
    (hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] denominatorOf (cofactorValue F f k i) ≐ one := by
  refine .orE (zero_or_succ i) ?_ ?_
  · exact (denominator_congr ((value_congr Prf.hyp0).eqTrans (value_zero _ _ _))).eqTrans integer_zero
  · have below : (i ≐ succ (pred i)) :: Γ ⊢[PRAAx] le (pred i) (succ (succ k)) :=
      le_trans (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_succ_self _))
        ((succ_monus_succ _ _).eqSymm.eqTrans hi.wk)
    exact (denominator_congr ((value_congr Prf.hyp0).eqTrans (value_succ _ _ _ _))).eqTrans
      (top_integer _ _ _ _ hf.wk fRows.wk iF.wk below)

/-- **The cofactor rows of a monic integer row list are integers.** -/
theorem program_integer (F f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) (iF : Γ ⊢[PRAAx] integerRows F f zero) :
    Γ ⊢[PRAAx] integerRows (cofactorProgram F f k) (succ (succ (succ k))) zero := by
  unfold integerRows integerEntries
  ipra_enter [hr, hs] with [hf, fRows, iF]
  have s0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hs) (zero_le _)
  exact (denominator_congr ((entry_congr (.eqRefl _) s0).eqTrans (program_entry _ _ _ _ hr))).eqTrans
    (value_integer _ _ _ _ hf fRows iF hr)

/-! ### The quotient digits of the Gaussian fold -/

/-- A list of length one evaluates to its entry. -/
theorem single_value (D z : PTm n) (hD : Γ ⊢[PRAAx] length D ≐ one)
    (canon : Γ ⊢[PRAAx] canonical (entry D zero)) : Γ ⊢[PRAAx] evaluate D z ≐ entry D zero :=
  (congrAp3 hornerF hD (.eqRefl _) (.eqRefl _)).eqTrans
    ((GaussianRationalHorner.horner_succ D z zero).eqTrans
      ((qadd_congr ((qmul_congr (GaussianRationalHorner.horner_zero D z) (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_left z)) (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qzero_add _ canon)))

/-- The `j`-th entry of the Gaussian quotient of the rational fold is the embedded digit. -/
theorem quotient_entry (F f k j : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) (hj : Γ ⊢[PRAAx] lt j (succ (succ k))) :
    Γ ⊢[PRAAx] entry (remainderQuotient F (binomialRows k) f (succ k)) j ≐
      embed (topCoefficient F f k j) := by
  let D := entry (GaussianPolynomialMonicHornerReduction.stage (embedRows F f one)
    (embedRows (binomialRows k) (succ (succ k)) one) f zero zero j) zero
  have look : Γ ⊢[PRAAx] entry (remainderQuotient F (binomialRows k) f (succ k)) j ≐ evaluate D atZero :=
    CyclotomicRowsHornerQuotient.quotient_lookup _ _ _ _ _ _ _ _ hj
  have emb := RationalPolynomialMonicHornerReductionGaussianEmbedding.stage_rows_embedded F
    (binomialRows k) f zero zero (succ (succ k)) j hf fRows (binomial_rows_shape k) (le_of_lt hj)
  have at0 : Γ ⊢[PRAAx] embed (topCoefficient F f k j) ≐ entry D zero :=
    RationalPolynomialMonicCompanionGaussianEmbedding.embedded_at _ _ _ _
      (RationalPolynomialMonicCompanionGaussianEmbedding.row_embedded_at _ _ _ _ _ emb hf)
      (zero_lt_succ _)
  have w0 : Γ ⊢[PRAAx] width zero zero j ≐ zero := by unfold width; ipra_ring
  have len : Γ ⊢[PRAAx] length D ≐ one :=
    (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _
      (GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _) hf).eqTrans (congrSucc w0)
  have canon : Γ ⊢[PRAAx] canonical (entry D zero) :=
    GaussianRationalHorner.canonical_congr at0.eqSymm (RationalGaussianEmbedding.embed_canonical _)
  exact look.eqTrans ((single_value D atZero len canon).eqTrans at0.eqSymm)

theorem quotient_canonical (F E f N : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (remainderQuotient F E f N) := by
  unfold canonicalCoefficients
  ipra_enter [hi]
  exact GaussianRationalHorner.canonical_congr
    (CyclotomicRowsHornerQuotient.quotient_lookup _ _ _ _ _ _ _ _
      (lt_congr (.eqRefl _) (remainder_quotient_length _ _ _ _) hi))
    (GaussianRationalHorner.horner_canonical _ _ _)

/-- The Gaussian quotient with one leading zero has, at every place, the embedded cofactor value. -/
theorem padded_entry (F f k i : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) (hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] entry (leftPad (remainderQuotient F (binomialRows k) f (succ k)) one) i ≐
      embed (cofactorValue F f k i) := by
  let Q := remainderQuotient F (binomialRows k) f (succ k)
  refine .orE (zero_or_succ i) ?_ ?_
  · exact (entry_congr (.eqRefl _) Prf.hyp0).eqTrans
      ((GaussianRationalPolynomialBuffers.pad_leading Q one zero (zero_lt_succ zero)).eqTrans
        (RationalGaussianEmbedding.embed_zero.eqSymm.eqTrans (RationalGaussianEmbedding.embed_congr
          ((value_congr Prf.hyp0).eqTrans (value_zero _ _ _)).eqSymm)))
  · let Δ := (i ≐ succ (pred i)) :: Γ
    let j := pred i
    have hj : Δ ⊢[PRAAx] lt j (succ (succ k)) :=
      (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr Prf.hyp0 (.eqRefl _) hi.wk)
    have place : Δ ⊢[PRAAx] i ≐ one+j :=
      Prf.hyp0.eqTrans (by ipra_ring : Δ ⊢[PRAAx] succ j ≐ one+j)
    have tail : Δ ⊢[PRAAx] entry (leftPad Q one) (one+j) ≐ entry Q j :=
      GaussianRationalPolynomialBuffers.pad_tail Q one j
        (lt_congr (.eqRefl _) (remainder_quotient_length _ _ _ _).eqSymm hj)
    exact (entry_congr (.eqRefl _) place).eqTrans (tail.eqTrans
      ((quotient_entry F f k j hf.wk fRows.wk hj).eqTrans (RationalGaussianEmbedding.embed_congr
        ((value_congr Prf.hyp0).eqTrans (value_succ _ _ _ _)).eqSymm)))

/-! ### The match with the Gaussian cofactor -/

/-- At every point, `Φ·cofactor + R = Φ·Q + R'` with `Q` the padded quotient of the rational fold
and `R'` its remainder. -/
theorem decomposition_point (F f k z : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (monicList F f) z) (evaluate (cofactor (monicList F f) f k) z))
        (evaluate (reducedRemainder (monicList F f) (binomial (succ k)) f (succ k)) z) ≐
      qadd (qmul (evaluate (monicList F f) z)
          (evaluate (leftPad (remainderQuotient F (binomialRows k) f (succ k)) one) z))
        (evaluate (rowList (remainder F (binomialRows k) f zero zero (succ k)) f) z) :=
  (CyclotomicRowsEulerRows.remainder_point F (binomialRows k) (binomial (succ k)) f (succ k) z hf
    (binomial_input F f k hf len fRows) (GaussianRationalPowerMinusOne.polynomial_length _)
    (binomial_rows_match k)).eqSymm.eqTrans
    (qadd_congr (qmul_congr (.eqRefl _) (GaussianRationalPolynomialBuffers.pad_evaluation _ _ _).eqSymm)
      (.eqRefl _))

theorem cofactor_decomposition (F f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] sameDecomposition (monicList F f) (cofactor (monicList F f) f k)
      (leftPad (remainderQuotient F (binomialRows k) f (succ k)) one)
      (reducedRemainder (monicList F f) (binomial (succ k)) f (succ k))
      (rowList (remainder F (binomialRows k) f zero zero (succ k)) f) := by
  unfold sameDecomposition
  ipra_enter with [hf, len, fRows]
  exact decomposition_point (Syn.shift F) (Syn.shift f) (Syn.shift k) (var 0) hf len fRows

theorem program_entry_match (F f k i : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (hi : Γ ⊢[PRAAx] lt i (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] entry (rowList (cofactorProgram F f k) (succ (succ (succ k)))) i ≐
      entry (cofactor (monicList F f) f k) i := by
  let Q := remainderQuotient F (binomialRows k) f (succ k)
  have hP : Γ ⊢[PRAAx] length (leftPad Q one) ≐ succ (succ (succ k)) :=
    (GaussianRationalPolynomialBuffers.pad_length _ _).eqTrans
      ((congrAdd (.eqRefl _) (remainder_quotient_length _ _ _ _)).eqTrans (by ipra_ring))
  have same := quotient_entry_unique (monicList F f) (cofactor (monicList F f) f k) (leftPad Q one)
    (reducedRemainder (monicList F f) (binomial (succ k)) f (succ k))
    (rowList (remainder F (binomialRows k) f zero zero (succ k)) f) f (succ (succ k)) i
    (monic_list_length F f) (monic_list_lead F f) (cofactor_length _ _ _) hP
    (GaussianRationalMonicReduction.remainder_length _ _ _ _) (row_list_length _ _)
    (GaussianRationalMonicReduction.quotient_canonical _ _ _ _)
    (GaussianPolynomialMonicCompanion.pad_canonical _ _ (quotient_canonical _ _ _ _))
    (cofactor_decomposition F f k hf len fRows) hi
  exact (row_list_entry _ _ _ hi).eqTrans
    ((RationalGaussianEmbedding.embed_congr (program_entry F f k i hi)).eqTrans
      ((padded_entry F f k i hf fRows hi).eqSymm.eqTrans same.eqSymm))

/-- **The cofactor program computes the Gaussian cofactor.** The Gaussian coefficients of the
rows `cofactorProgram F f k` are those of `cofactor (monicList F f) f k`. -/
theorem program_match (F f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] sameEntries (rowList (cofactorProgram F f k) (succ (succ (succ k))))
      (cofactor (monicList F f) f k) (succ (succ (succ k))) := by
  unfold sameEntries
  ipra_enter [hi] with [hf, len, fRows]
  exact program_entry_match _ _ _ _ hf len fRows hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramCofactor
