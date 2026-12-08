import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsConstantBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsRemainderInteger

/-!
# The different row and the cofactor row of a monic integer divisor of `X^n − 1`

Notation as in `CyclotomicRowsConstantBridge`: `F` is a list of `f` rational rows of length one,
standing for `Φ = Y^f + F_0·Y^(f−1) + … + F_(f−1)`, and `monicList F f` is the Gaussian coefficient
list of `Φ`. A row list `E` of `L` rows stands for `E_0·Y^(L−1) + … + E_(L−1)`.

`CyclotomicRowsConstantBridge.constant_of_cyclotomic_rows` needs rows `G`, `H` whose coefficients are
those of `X·Φ'` and of the cofactor `(X^n − 1)/Φ`, both reduced modulo `Φ` (`gMatch`, `hMatch`).
This module computes such rows with the rational programs of the tree:

* `eulerRows F f`: the `f+1` rows of `X·Φ'`, the row `r` being `(f − r)·Φ_r` with `Φ_0 = 1`,
  `Φ_(r+1) = F_r`; `euler_rows_integer`, `euler_rows_match` (its coefficients are
  `GaussianRationalEulerDerivative.eulerCoefficients (monicList F f) f`);
* `remainder_match`: the rational Horner remainder modulo `F` of any row list whose coefficients
  are those of a Gaussian list `A` has the coefficients of the Gaussian reduction of `A` modulo `Φ`
  (both are remainders of the same polynomial; uniqueness of the monic remainder);
* `differentRows F f`, the rational remainder of `eulerRows F f` modulo `F`, and
  `cofactorRows F C f k`, the rational remainder of supplied rows `C` modulo `F`, with their
  shapes, integrality and the matches `different_match`, `cofactor_match`.

Hypotheses: in `cofactor_match`, the rows `C` (`k+3` rows of length one) have the coefficients of the
computed Gaussian cofactor `GaussianPowerFactorMonicQuotient.cofactor (monicList F f) f k`
(`cMatch`); in the integrality statements, the rows of `F` (and of `C`) are integers. Nothing else.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianRationalHorner (qmul qadd evaluate hornerF canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder singleton singleton_lookup
  singleton_length)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianPowerFactorMonicQuotient (cofactor cofactor_length)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_coefficient)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianEmbedding (embed scalarZero scalarOne)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (input remainder)
open CyclotomicRowsIntegerScalars
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at)
open CyclotomicRowsRemainderInteger (remainder_integer remainder_row_shape)
open CyclotomicRowsProductDecomposition (remainderQuotient remainder_quotient_length
  remainder_decomposition)
open CyclotomicRowsConstantBridge (monicList rowList sameEntries derivativeRemainder
  cofactorRemainder monic_list_length monic_list_lead row_list_length row_list_canonical
  value_of_entries entries_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode
  subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero
local notation "monicRational" => RationalBivariateGaussianEmbedding.monicValues

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Rows of length one -/

/-- The Gaussian value of an embedded row of length one is the embedding of its entry. -/
theorem single_row_value (P L r z : PTm n) (hr : Γ ⊢[PRAAx] lt r L) :
    Γ ⊢[PRAAx] evaluate (entry (embedRows P L one) r) z ≐ embed (entry (entry P r) zero) := by
  let D := entry (embedRows P L one) r
  have hD : Γ ⊢[PRAAx] length D ≐ one := RationalBivariateGaussianEmbedding.embedded_row_length P L one r hr
  have at0 : Γ ⊢[PRAAx] embed (entry (entry P r) zero) ≐ entry D zero :=
    RationalPolynomialMonicCompanionGaussianEmbedding.embedded_at _ _ _ _
      (RationalBivariateGaussianEmbedding.row_embedding P L one r hr) (zero_lt_succ zero)
  have canon : Γ ⊢[PRAAx] canonical (entry D zero) :=
    GaussianRationalHorner.canonical_congr at0.eqSymm (RationalGaussianEmbedding.embed_canonical _)
  exact (congrAp3 hornerF hD (.eqRefl _) (.eqRefl _)).eqTrans
    ((GaussianRationalHorner.horner_succ D z zero).eqTrans
      ((qadd_congr ((qmul_congr (GaussianRationalHorner.horner_zero D z) (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_left z)) (.eqRefl _)).eqTrans
        ((GaussianRationalSyntheticDivision.qzero_add _ canon).eqTrans at0.eqSymm)))

/-! ### The rows of `X·Φ'` -/

def eulerBody : PTm 2 :=
  singleton (RationalArithmetic.multiply (natCode (monus (sndT (var 1)) (var 0)))
    (entry (monicRational (fstT (var 1)) (sndT (var 1)) scalarZero) (var 0)))

/-- The `f+1` rows of `X·Φ'`: the row `r` is `(f − r)` times the coefficient of `Y^(f−r)` in `Φ`. -/
def eulerRows (F f : PTm n) : PTm n := sequence eulerBody (succ f) (pairT F f)

ipra_subst eulerRows

theorem euler_rows_length (F f : PTm n) : Γ ⊢[PRAAx] length (eulerRows F f) ≐ succ f :=
  sequence_length _ _ _

theorem euler_row_lookup (F f r : PTm n) (hr : Γ ⊢[PRAAx] lt r (succ f)) :
    Γ ⊢[PRAAx] entry (eulerRows F f) r ≐
      singleton (RationalArithmetic.multiply (natCode (monus f r)) (entry (monicRational F f scalarZero) r)) := by
  refine (sequence_decode eulerBody hr).eqTrans ?_
  simp only [eulerBody, inst2, GaussianRationalMonicReduction.subst_singleton,
    RationalArithmetic.subst_multiply, GaussianRationalSyntheticBounds.subst_natCode, PTm.subst_monus,
    subst_fstT, subst_sndT, subst_entry, RationalBivariateGaussianEmbedding.subst_monicValues,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (singleton (RationalArithmetic.multiply (natCode (monus (var 1) (var 2)))
      (entry (monicRational (var 0) (var 1) scalarZero) (var 2))) : PTm 3)
    with [fst_pair F f, snd_pair F f, Prf.eqRefl r]

theorem euler_row_entry (F f r s : PTm n) (hr : Γ ⊢[PRAAx] lt r (succ f)) (hs : Γ ⊢[PRAAx] s ≐ zero) :
    Γ ⊢[PRAAx] entry (entry (eulerRows F f) r) s ≐
      RationalArithmetic.multiply (natCode (monus f r)) (entry (monicRational F f scalarZero) r) :=
  (entry_congr (euler_row_lookup F f r hr) hs).eqTrans (singleton_lookup _)

theorem euler_rows_shape (F f : PTm n) : Γ ⊢[PRAAx] rowShape (eulerRows F f) (succ f) zero := by
  unfold rowShape
  ipra_enter [hr]
  exact (congrFst (euler_row_lookup _ _ _ hr)).eqTrans (singleton_length _)

/-- The rational coefficients of `Φ` are integers when the rows of `F` are. -/
theorem monic_rational_integer (F f r : PTm n) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) (hr : Γ ⊢[PRAAx] lt r (succ f)) :
    Γ ⊢[PRAAx] denominatorOf (entry (monicRational F f scalarZero) r) ≐ one := by
  refine .orE (zero_or_succ r) ?_ ?_
  · exact (denominator_congr ((entry_congr (.eqRefl _) Prf.hyp0).eqTrans
      (RationalBivariateGaussianEmbedding.monic_head _ _ _))).eqTrans integer_one
  · have earlier : (r ≐ succ (pred r)) :: Γ ⊢[PRAAx] lt (pred r) f :=
      (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr Prf.hyp0 (.eqRefl _) hr.wk)
    exact (denominator_congr ((entry_congr (.eqRefl _) Prf.hyp0).eqTrans
      (RationalBivariateGaussianEmbedding.monic_tail _ _ _ _ earlier))).eqTrans
      (evaluate_integer _ _ (succ zero) (row_shape_at _ _ _ _ fRows.wk earlier)
        (integer_row_at _ _ _ _ iF.wk earlier) integer_zero)

theorem euler_rows_integer (F f : PTm n) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) : Γ ⊢[PRAAx] integerRows (eulerRows F f) (succ f) zero := by
  unfold integerRows integerEntries
  ipra_enter [hr, hs] with [fRows, iF]
  have s0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hs) (zero_le _)
  exact (denominator_congr (euler_row_entry _ _ _ _ hr s0)).eqTrans
    (integer_multiply _ _ (integer_natCode _) (monic_rational_integer _ _ _ fRows iF hr))

/-- The coefficients of the rows `eulerRows F f` are those of `X·Φ'`. -/
theorem euler_rows_match (F f : PTm n) (fRows : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] sameEntries (rowList (eulerRows F f) (succ f)) (eulerCoefficients (monicList F f) f)
      (succ f) := by
  unfold sameEntries
  ipra_enter [hr] with [fRows]
  refine (GaussianPolynomialMonicCompanion.values_lookup _ _ _ _ hr).eqTrans ?_
  refine (single_row_value _ _ _ _ hr).eqTrans ?_
  refine (RationalGaussianEmbedding.embed_congr (euler_row_entry _ _ _ _ hr (.eqRefl _))).eqTrans ?_
  refine (RationalGaussianEmbedding.embed_multiply _ _).eqTrans ?_
  refine (qmul_congr (GaussianExponentialRealPartMajorant.embed_natural _)
    (RationalBivariateGaussianEmbedding.monic_value_at _ _ zero _ _ fRows hr)).eqTrans ?_
  exact (GaussianRationalNaturalScale.natScale_as_product _ _).eqSymm.eqTrans
    (euler_coefficient _ _ _ hr).eqSymm

/-! ### Remainders of matching rows -/

/-- At every point, the rational remainder of `E` and the Gaussian reduction of `A` decompose the
same polynomial. -/
theorem remainder_point (F E A f N z : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] input F E f zero zero N) (hA : Γ ⊢[PRAAx] length A ≐ succ N)
    (eMatch : Γ ⊢[PRAAx] sameEntries (rowList E (succ N)) A (succ N)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (monicList F f) z) (evaluate (remainderQuotient F E f N) z))
        (evaluate (rowList (remainder F E f zero zero N) f) z) ≐
      qadd (qmul (evaluate (monicList F f) z) (evaluate (reducedQuotient (monicList F f) A f N) z))
        (evaluate (reducedRemainder (monicList F f) A f N) z) :=
  (remainder_decomposition F E f N z h).eqSymm.eqTrans
    ((value_of_entries _ _ _ z (row_list_length _ _) hA eMatch).eqTrans
      (GaussianRationalMonicReduction.reduction_evaluation _ A f N z hf (monic_list_length F f)
        (monic_list_lead F f) hA))

/-- **Remainders of matching rows match.** -/
theorem remainder_match (F E A f N : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (h : Γ ⊢[PRAAx] input F E f zero zero N) (hA : Γ ⊢[PRAAx] length A ≐ succ N)
    (eMatch : Γ ⊢[PRAAx] sameEntries (rowList E (succ N)) A (succ N)) :
    Γ ⊢[PRAAx] sameEntries (rowList (remainder F E f zero zero N) f)
      (reducedRemainder (monicList F f) A f N) f := by
  have same : Γ ⊢[PRAAx] sameDecomposition (monicList F f) (remainderQuotient F E f N)
      (reducedQuotient (monicList F f) A f N) (rowList (remainder F E f zero zero N) f)
      (reducedRemainder (monicList F f) A f N) := by
    unfold sameDecomposition
    ipra_enter with [hf, h, hA, eMatch]
    exact remainder_point (Syn.shift F) (Syn.shift E) (Syn.shift A) (Syn.shift f) (Syn.shift N)
      (var 0) hf h hA eMatch
  exact remainder_coefficients_unique_lengths (monicList F f) (remainderQuotient F E f N)
    (reducedQuotient (monicList F f) A f N) (rowList (remainder F E f zero zero N) f)
    (reducedRemainder (monicList F f) A f N) f N (succ N) (monic_list_length F f)
    (monic_list_lead F f) (remainder_quotient_length _ _ _ _)
    (GaussianRationalMonicReduction.quotient_length _ _ _ _) (row_list_length _ _)
    (GaussianRationalMonicReduction.remainder_length _ _ _ _) (row_list_canonical _ _)
    (GaussianRationalMonicReduction.remainder_canonical _ _ _ _) same

/-! ### The different rows and the cofactor rows -/

/-- `X·Φ'` reduced modulo `F`, as rational rows. -/
def differentRows (F f : PTm n) : PTm n := remainder F (eulerRows F f) f zero zero f
/-- The rows `C` reduced modulo `F`. -/
def cofactorRows (F C f k : PTm n) : PTm n := remainder F C f zero zero (succ (succ k))

ipra_subst differentRows
ipra_subst cofactorRows

theorem different_input (F f : PTm n) (hf : Γ ⊢[PRAAx] le one f) (len : Γ ⊢[PRAAx] length F ≐ f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) : Γ ⊢[PRAAx] input F (eulerRows F f) f zero zero f :=
  .andI hf (.andI len (.andI fRows (.andI (euler_rows_length F f) (euler_rows_shape F f))))

theorem different_shape (F f : PTm n) : Γ ⊢[PRAAx] rowShape (differentRows F f) f zero :=
  remainder_row_shape _ _ _ _

theorem cofactor_shape (F C f k : PTm n) : Γ ⊢[PRAAx] rowShape (cofactorRows F C f k) f zero :=
  remainder_row_shape _ _ _ _

theorem different_integer (F f : PTm n) (hf : Γ ⊢[PRAAx] le one f) (len : Γ ⊢[PRAAx] length F ≐ f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) (iF : Γ ⊢[PRAAx] integerRows F f zero) :
    Γ ⊢[PRAAx] integerRows (differentRows F f) f zero :=
  remainder_integer _ _ _ _ (different_input F f hf len fRows) iF (euler_rows_integer F f fRows iF)

theorem cofactor_integer (F C f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (cLen : Γ ⊢[PRAAx] length C ≐ succ (succ (succ k)))
    (cRows : Γ ⊢[PRAAx] rowShape C (succ (succ (succ k))) zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) (iC : Γ ⊢[PRAAx] integerRows C (succ (succ (succ k))) zero) :
    Γ ⊢[PRAAx] integerRows (cofactorRows F C f k) f zero :=
  remainder_integer _ _ _ _ (.andI hf (.andI len (.andI fRows (.andI cLen cRows)))) iF iC

/-- The different rows have the coefficients of `X·Φ'` reduced modulo `Φ`. -/
theorem different_match (F f : PTm n) (hf : Γ ⊢[PRAAx] le one f) (len : Γ ⊢[PRAAx] length F ≐ f)
    (fRows : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] sameEntries (rowList (differentRows F f) f) (derivativeRemainder F f) f :=
  remainder_match F (eulerRows F f) (eulerCoefficients (monicList F f) f) f f hf
    (different_input F f hf len fRows) (euler_length _ _) (euler_rows_match F f fRows)

/-- Rows with the coefficients of the computed cofactor, reduced modulo `F`, have the coefficients
of the cofactor reduced modulo `Φ`. -/
theorem cofactor_match (F C f k : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (fRows : Γ ⊢[PRAAx] rowShape F f zero)
    (cLen : Γ ⊢[PRAAx] length C ≐ succ (succ (succ k)))
    (cRows : Γ ⊢[PRAAx] rowShape C (succ (succ (succ k))) zero)
    (cMatch : Γ ⊢[PRAAx] sameEntries (rowList C (succ (succ (succ k))))
      (cofactor (monicList F f) f k) (succ (succ (succ k)))) :
    Γ ⊢[PRAAx] sameEntries (rowList (cofactorRows F C f k) f) (cofactorRemainder F f k) f :=
  remainder_match F C (cofactor (monicList F f) f k) f (succ (succ k)) hf
    (.andI hf (.andI len (.andI fRows (.andI cLen cRows)))) (cofactor_length _ _ _) cMatch

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows
